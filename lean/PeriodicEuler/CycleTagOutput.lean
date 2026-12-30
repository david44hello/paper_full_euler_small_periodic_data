-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CyclePhysical
public import PeriodicEuler.BornTags

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace FirstStep.Pair

open PrefixLink.CrossingGeometry Family LocalGeneration
open Finiteness (Roster)
open UnitInteractions (Event front)
set_option autoImplicit false

variable {G : Gas} {b : State} {m : GasSolver G b} {D : FirstStep.Box m} {ε : ℝ}

/-- Recover spatial order from the two generation slots. A left contact
puts the right front in the primary slot for either solver choice. -/
theorem tag_input (a : Pair D ε) (θ : ℝ) (t : Tags) :
    t.incoming (a.choose θ) =
      {((if a.first.1 = contact then t.other else t.first), a.first.2)} +
      ({((if a.first.1 = contact then t.first else t.other), a.next.2)} : Roster) := by
  have h := a.initial.labels.tagged
    (if a.first.1 = contact then t.other else t.first)
    (if a.first.1 = contact then t.first else t.other) t.base
  have eq : MeetingRule.tags a.first
      (if a.first.1 = contact then t.other else t.first)
      (if a.first.1 = contact then t.first else t.other) t.base = t := by
    by_cases h : a.first.1 = contact <;> simp [MeetingRule.tags, h]
  rw [eq] at h
  rw [BinaryChoice.Meeting.choose]
  split <;> exact h

private def read (fam : ℕ → Family) (k : Family) (r : Roster) : Multiset ℝ :=
  Roster.values (r.filter fun z => fam z.1 = k)

private theorem read_add (fam : ℕ → Family) (k : Family) (r s : Roster) :
    read fam k (r + s) = read fam k r + read fam k s := by
  rw [read, Multiset.filter_add, values_add]
  rfl

private theorem read_one (fam : ℕ → Family) (k : Family) (i : ℕ) (x : ℝ) :
    read fam k (Roster.one i x) = if fam i = k then front x else 0 := by
  by_cases h : fam i = k <;> by_cases hx : x = 0 <;>
    simp [read, Roster.one, Roster.values, Multiset.filter_singleton, front, h, hx]

/-- A block uses the occurrence indices of the signed list, even when
several pieces of a rarefaction have the same strength. -/
private def block (n : ℕ) (xs : List ℝ) : Roster :=
  ↑((xs.zipIdx n).map fun z => (z.2, z.1))

private theorem block_bounds {n i : ℕ} {xs : List ℝ} (hi : i ∈ Roster.ids (block n xs)) :
    n ≤ i ∧ i < n + xs.length := by
  simp only [Roster.ids, block, Multiset.map_coe, List.map_map, Multiset.mem_toFinset,
    Multiset.mem_coe] at hi
  change i ∈ (xs.zipIdx n).map Prod.snd at hi
  rw [List.zipIdx_map_snd, List.mem_range'] at hi
  omega

private theorem read_block {fam : ℕ → Family} {f : Family} {n : ℕ} {xs : List ℝ}
    (h : ∀ i, n ≤ i → i < n + xs.length → fam i = f) (k : Family) :
    read fam k (block n xs) = if f = k then ↑xs else 0 := by
  have label (z : ℕ × ℝ) (hz : z ∈ block n xs) : fam z.1 = f :=
    (block_bounds (Roster.mem_ids hz)).elim (h z.1)
  unfold read
  split
  · rename_i eq
    rw [Multiset.filter_eq_self.mpr (fun z hz => (label z hz).trans eq),
      Roster.values, block, Multiset.map_coe, List.map_map]
    exact congrArg (fun l : List ℝ => (l : Multiset ℝ)) (List.zipIdx_map_fst ..)
  · rename_i ne
    rw [Multiset.filter_eq_nil.mpr (fun z hz he => ne ((label z hz).symm.trans he))]
    simp [Roster.values]

/-- Extend the family assignment on exactly the two successive birth intervals. -/
private theorem label_blocks (fam : ℕ → Family) (s : Family) (n : ℕ) (xs ys : List ℝ) :
    ∃ fam' : ℕ → Family, (∀ i < n, fam' i = fam i) ∧
      ∀ k, read fam' k (block n (xs ++ ys)) =
        (if s = k then ↑xs else 0) + (if contact = k then ↑ys else 0) := by
  let fam' (i : ℕ) := if i < n then fam i else if i < n + xs.length then s
    else if i < n + xs.length + ys.length then contact else fam i
  have sound (i : ℕ) (lo : n ≤ i) (hi : i < n + xs.length) : fam' i = s := by
    simp [fam', lo.not_gt, hi]
  have jump (i : ℕ) (lo : n + xs.length ≤ i) (hi : i < n + xs.length + ys.length) :
      fam' i = contact := by
    simp [fam', show ¬i < n by omega, lo.not_gt, hi]
  refine ⟨fam', fun i hi => ite_eq_left hi, fun k => ?_⟩
  have eq : block n (xs ++ ys) = block n xs + block (n + xs.length) ys := by
    rw [block, List.zipIdx_append, List.map_append, ← Multiset.coe_add]
    rfl
  rw [eq, read_add, read_block sound, read_block jump]

private theorem output_bound (t : Tags) (g : ℕ → ℕ) (ε : ℝ) (e : Event)
    (hf : t.first < t.base) (ho : t.other < t.base) :
    ∀ i ∈ Roster.ids (t.outgoing g ε e), i < t.base + (births ε e).length := by
  intro i hi
  rw [Tags.outgoing, Roster.ids_add, Finset.mem_union] at hi
  rcases hi with old | born
  · suffices i < t.base by omega
    rw [Tags.kept] at old
    split at old
    · have eq := Finset.mem_singleton.mp (Roster.ids_one_sub _ _ old)
      rw [eq, Tags.pair]
      split <;> assumption
    · rw [Roster.ids_add, Finset.mem_union] at old
      rcases old with h | h
      · rwa [Finset.mem_singleton.mp (Roster.ids_one_sub _ _ h)]
      · rwa [Finset.mem_singleton.mp (Roster.ids_one_sub _ _ h)]
  · exact (block_bounds (n := t.base) (xs := births ε e) born).2

/-- The partner is another primary sound, a secondary sound, or a contact. -/
private def Incident (p s f o : Family) (e : Event) : Prop :=
  f = p ∧ ((o = p ∧ e.y ≠ 0 ∧ e.z = 0 ∧ e.k = 0) ∨
    (o = s ∧ e.y = 0 ∧ e.z ≠ 0 ∧ e.k = 0) ∨
    (o = contact ∧ e.y = 0 ∧ e.z = 0 ∧ e.k ≠ 0))

private theorem incident (a : Pair D ε) (θ : ℝ) :
    Incident (MeetingRule.primary a.first) (MeetingRule.secondary a.first)
      (if a.first.1 = contact then a.next.1 else a.first.1)
      (if a.first.1 = contact then a.first.1 else a.next.1) (a.choose θ) := by
  have h : Incident (MeetingRule.primary a.first) (MeetingRule.secondary a.first)
      (if a.first.1 = contact then a.next.1 else a.first.1)
      (if a.first.1 = contact then a.first.1 else a.next.1) a.accurate := by
    have ok := a.allowed
    have h₁ := LaunchSpeeds.strength_ne a.one
    have h₂ := LaunchSpeeds.strength_ne a.two
    cases h : a.first.1 <;> cases j : a.next.1 <;>
      simp [MeetingRule.Allowed, LaunchSpeeds.rank, h, j] at ok
    all_goals
      simp [Incident, BinaryChoice.Meeting.accurate, MeetingRule.event, MeetingRule.primary,
        MeetingRule.secondary, MeetingRule.primaryFast, ContactInteraction.wEvent,
        ContactInteraction.zEvent, TwoSounds.solverEvent, TwoSounds.event, h, j, h₁, h₂]
  by_cases hθ : θ ≤ a.product <;> simp only [BinaryChoice.Meeting.choose, hθ, ↓reduceIte] <;>
    exact h

private theorem read_output {p s : Family} {t : Tags} {fam : ℕ → Family} {e : Event}
    (g : ℕ → ℕ) (h : Incident p s (fam t.first) (fam t.other) e)
    (born : ∀ k, read fam k (t.spawn ε e) =
      (if s = k then ↑(if e.z = 0 then InitialFans.split ε e.v else []) else 0) +
      (if contact = k then ↑(if e.k = 0 then InitialFans.single e.l else []) else 0))
    (k : Family) :
    read fam k (t.outgoing g ε e) =
      (if p = k then front e.u else 0) +
      (if s = k then ↑(pieces ε |e.z| e.v) else 0) +
      (if contact = k then front e.l else 0) := by
  rw [Tags.outgoing, read_add, born]
  rcases h with ⟨hf, ⟨ho, hy, hz, hk⟩ | ⟨ho, hy, hz, hk⟩ | ⟨ho, hy, hz, hk⟩⟩
  · have lo : fam (t.pair g e).lo = p := by
      unfold Tags.pair
      split <;> assumption
    simp [Tags.kept, merge, read_one, lo, pieces, hy, hz, hk, add_assoc]
  · simp [Tags.kept, merge, otherOut, read_add, read_one, hf, ho, pieces, hy, hz, hk]
  · simp [Tags.kept, merge, otherOut, read_add, read_one, hf, ho, pieces, hy, hz, hk,
      add_assoc, add_comm]

/-- Keeping all old families, assign the fresh labels in birth order.
Each family then reads back its actual signed packet with multiplicities. -/
theorem tag_output (a : Pair D ε) (θ : ℝ) (t : Tags) (g : ℕ → ℕ) (fam : ℕ → Family)
    (hf : t.first < t.base) (ho : t.other < t.base)
    (first : fam t.first = if a.first.1 = contact then a.next.1 else a.first.1)
    (other : fam t.other = if a.first.1 = contact then a.first.1 else a.next.1) :
    ∃ fam' : ℕ → Family, (∀ i < t.base, fam' i = fam i) ∧
      (∀ i ∈ Roster.ids (t.outgoing g ε (a.choose θ)),
        i < t.base + (births ε (a.choose θ)).length) ∧
      ∀ k, Roster.values ((t.outgoing g ε (a.choose θ)).filter fun z => fam' z.1 = k) =
        ↑(a.packet θ k) := by
  obtain ⟨fam', old, born⟩ := label_blocks fam (MeetingRule.secondary a.first) t.base
    (if (a.choose θ).z = 0 then InitialFans.split ε (a.choose θ).v else [])
    (if (a.choose θ).k = 0 then InitialFans.single (a.choose θ).l else [])
  refine ⟨fam', old, output_bound t g ε _ hf ho, fun k => ?_⟩
  have h := incident a θ
  rw [← first, ← other, ← old _ hf, ← old _ ho] at h
  change read fam' k (t.outgoing g ε (a.choose θ)) = _
  rw [read_output g h born, ← InitialFans.single_coe, ← a.primary, ← a.secondary,
    ← InitialFans.single_coe, ← a.stationary]
  unfold MeetingRule.primary MeetingRule.secondary
  split <;> cases k <;> simp

end FirstStep.Pair
end PeriodicEuler
end
end
