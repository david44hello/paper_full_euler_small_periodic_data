-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Cycle

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace Cycle
namespace Physical

open Metric FreeFlight PrefixLink.CrossingGeometry Family FirstStep
set_option autoImplicit false

variable {G : Gas} {b l r : State} {m : GasSolver G b} {D : FirstStep.Box m}
  {ε η θ x c : ℝ} {a : Pair D ε} {F : Scene ℕ} {f g : Data} {p : ℕ × ℕ}
  {new : List ℕ} {n : ℕ}

/-! A physical meeting can occur anywhere in the cyclic word. Number the
outgoing occurrences in spatial order, including repeated equal pieces. -/

/-- One possible start of the new block, even for a sparse scene. -/
def offset (F : Scene ℕ) : ℕ := F.labels.sup id + 1

theorem lt_offset {i : ℕ} (hi : i ∈ F.labels) : i < offset F :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)

def names (n : ℕ) (s : List Entry) : List ℕ := List.range' n s.length

def data (n : ℕ) (s : List Entry) : Data :=
  fun i => s[i-n]?.getD ⟨0,0,none⟩

theorem read (n : ℕ) (s : List Entry) : (names n s).map (data n s) = s := by
  apply List.ext_getElem
  · simp [names]
  intro i _ hi
  simp [names,data,List.getElem?_eq_getElem hi]

theorem fresh (hn : ∀ i ∈ F.labels, i < n) (s : List Entry) :
    ∀ i ∈ names n s, i ∉ F.labels := by
  intro i hi old
  rw [names,List.mem_range'] at hi
  have lt := hn i old
  omega

def front (u : LaunchSpeeds.Front) : Entry := ⟨u.left,u.right,some u.wave⟩

/-- A coincident pair of traces consumes no label. -/
def residual (l r : State) : List Entry :=
  if l = r then [] else [⟨l,r,none⟩]

def entries (h : a.After θ x) : List Entry :=
  h.row.map front ++ residual (a.point θ) a.right

private theorem path_chain {s : List LaunchSpeeds.Front} {Ω : Set State}
    (path : LaunchSpeeds.Path G b Ω η l s r) {t : State}
    (eq : new.map g = s.map front ++ residual r t) :
    Chain g l new t := by
  induction path generalizing new with
  | @nil l _ =>
    by_cases ht : l = t
    · subst t
      simp [residual] at eq
      subst new
      exact .nil _
    · simp only [List.map_nil,List.nil_append,residual,ite_eq_right ht] at eq
      cases new with
      | nil => contradiction
      | cons i is =>
        simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at eq
        obtain ⟨e,rfl⟩ := eq
        have h : Chain g (g i).left [i] (g i).right := .cons (.nil _)
        rw [e] at h
        exact h
  | @cons u s r _ _ _ ih =>
    cases new with
    | nil => contradiction
    | cons i is =>
      simp only [List.map_cons,List.cons_append,List.cons.injEq] at eq
      have tail := ih eq.2
      have left : (g i).left = u.left := congrArg Entry.left eq.1
      have right : (g i).right = u.right := congrArg Entry.right eq.1
      rw [← left]
      exact .cons (right.symm ▸ tail)

private theorem legal (h : a.After θ x) (le : a.bound θ ≤ 2 * η) :
    ∀ e ∈ entries h, e.Legal G b η := by
  intro e he
  rcases List.mem_append.mp he with phys | extra
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp phys
    exact widen_edge (h.path.member hu).2.2 le
  · unfold residual at extra
    split at extra
    · contradiction
    · rename_i ne
      obtain rfl := List.mem_singleton.mp extra
      exact ne

private theorem ordered (h : a.After θ x) (hc : m.J ≤ c) :
    (entries h).Pairwise (fun i j => i.nominal G c < j.nominal G c) := by
  rw [entries,List.pairwise_append,List.pairwise_map]
  refine ⟨h.ordered,?_,?_⟩
  · unfold residual
    split <;> simp
  · intro i hi j hj
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    unfold residual at hj
    split at hj
    · contradiction
    · obtain rfl := List.mem_singleton.mp hj
      exact h.faster hc u hu

/-- A packet for any numbering that reads back the constructed list. -/
theorem packet_of_read (h : a.After θ x) (hc : m.J ≤ c) (le : a.bound θ ≤ 2 * η)
    (one : f p.1 = ⟨a.left,a.middle,some a.first⟩)
    (two : f p.2 = ⟨a.middle,a.right,some a.next⟩)
    (eq : new.map g = entries h) (fr : ∀ i ∈ new, i ∉ F.labels) (nd : new.Nodup) :
    Packet G b c η F f p g new := by
  refine ⟨fr,nd,?_,?_,?_⟩
  · rw [one,two]
    exact path_chain h.path eq
  · intro i hi
    apply legal h le
    rw [← eq]
    exact List.mem_map_of_mem hi
  · have ord := ordered h hc
    rw [← eq,List.pairwise_map] at ord
    exact ord

/-- Physical waves in spatial order, preserving family, sign and multiplicity. -/
def waves (g : Data) (new : List ℕ) : List (Family × ℝ) :=
  (new.map g).filterMap Entry.kind

def family (g : Data) (new : List ℕ) (k : Family) : List ℝ :=
  (waves g new).filterMap fun w => if w.1 = k then some w.2 else none

def extras (g : Data) (new : List ℕ) : List Entry :=
  (new.map g).filter fun e => e.kind.isNone

def extraStrength (g : Data) (new : List ℕ) : ℝ :=
  ((extras g new).map Entry.strength).sum

/-- Readouts on the actual names, independent of the chosen starting number. -/
structure Roster (a : Pair D ε) (θ : ℝ) (g : Data) (new : List ℕ) : Prop where
  physical : waves g new = a.waves θ
  extra : extras g new = residual (a.point θ) a.right

theorem roster_of_read (h : a.After θ x) (eq : new.map g = entries h) :
    Roster a θ g new := by
  constructor
  · rw [waves,eq,entries,List.filterMap_append,← h.labels]
    unfold residual
    split <;> simp [List.filterMap_map,Function.comp_def,front]
  · rw [extras,eq,entries,List.filter_append]
    unfold residual
    split <;> simp [List.filter_map,front]

namespace Roster

variable (out : Roster a θ g new)
include out

theorem family_eq (k : Family) : family g new k = a.packet θ k := by
  rw [family,out.physical,Pair.waves]
  cases k <;> simp [List.filterMap_map]

theorem accurate_output (high : θ ≤ a.product) (k : Family) :
    (↑(family g new k) : Multiset ℝ) =
      MeetingRule.output m.F a.left a.right a.first a.next ε k := by
  rw [out.family_eq]
  exact a.accurate_output high k

theorem signed (one : f p.1 = ⟨a.left,a.middle,some a.first⟩)
    (two : f p.2 = ⟨a.middle,a.right,some a.next⟩) (rest : Multiset ℝ) :
    BornTags.History.SignedStep ε (a.choose θ)
      ({(f p.1).strength} + {(f p.2).strength} + rest)
      (↑((waves g new).map Prod.snd) + rest) := by
  rw [one,two,out.physical]
  exact a.signed θ rest

theorem extra_eq : extraStrength g new = dist (a.point θ) a.right := by
  rw [extraStrength,out.extra,residual]
  split
  · rename_i e
    simp [e]
  · simp [Entry.strength]

theorem no_extra : extras g new = [] ↔ a.point θ = a.right := by
  rw [out.extra,residual]
  split <;> simp_all

theorem extra_le : extraStrength g new ≤
    if θ ≤ a.product then 0 else D.u.K * a.product := by
  rw [out.extra_eq]
  exact a.residual θ

theorem accurate (high : θ ≤ a.product) :
    extras g new = [] ∧ extraStrength g new = 0 := by
  have eq := (a.accurate_end high 0 0).1
  exact ⟨out.no_extra.mpr eq,by rw [out.extra_eq,eq,dist_self]⟩

end Roster

/-- Only continuing, positive sound waves require a mesh check.
A newly born rarefaction is already split at ε. -/
def Mesh (a : Pair D ε) (θ : ℝ) : Prop :=
  ∀ k : Family, k ≠ contact → (a.first.1 = k ∨ a.next.1 = k) →
    0 < a.strength θ k → a.strength θ k ≤ 2 * ε

theorem mesh_iff (he : 0 < ε) : Mesh a θ ↔ a.bound θ ≤ 2 * ε := by
  have le : ε ≤ 2 * ε := by linarith
  have leg (k : Family) :
      FirstStep.limit ε (a.inputMass k) (a.strength θ k) ≤ 2 * ε ↔
        (a.first.1 = k ∨ a.next.1 = k) → 0 < a.strength θ k →
          a.strength θ k ≤ 2 * ε := by
    simp only [FirstStep.limit,a.absent]
    split
    · rename_i absent
      exact iff_of_true le (fun h => False.elim (h.elim absent.1 absent.2))
    · rename_i live
      have mem : a.first.1 = k ∨ a.next.1 = k := by tauto
      rw [max_le_iff]
      refine ⟨fun h _ _ => h.2,fun h => ⟨le,?_⟩⟩
      rcases le_or_gt (a.strength θ k) 0 with neg | pos
      · exact neg.trans (he.le.trans le)
      · exact h mem pos
  rw [Pair.bound,max_le_iff,leg,leg]
  refine ⟨fun h => ⟨h slow (by simp),h fast (by simp)⟩,?_⟩
  rintro ⟨s,t⟩ k hk
  cases k with
  | slow => exact s
  | contact => contradiction
  | fast => exact t

private theorem slots (w : Family × ℝ) (k : Family) :
    k = MeetingRule.primary w ∨ k = MeetingRule.secondary w ∨ k = contact := by
  unfold MeetingRule.primary MeetingRule.secondary
  split <;> cases k <;> simp

/-- Below threshold every signed family sum is preserved, including
cancellation and the entropy jump of a contact. -/
theorem superposed_strength (he : 0 < ε) (low : a.product < θ) (k : Family) :
    a.strength θ k = (MeetingRule.input a.first a.next k).sum := by
  have sum (v : ℝ) : (UnitInteractions.front v).sum = v := by
    by_cases hv : v = 0 <;> simp [UnitInteractions.front,hv]
  obtain ⟨u,v,w⟩ := a.simplified_output low
  have lab := a.initial.labels
  rw [← a.sum he]
  rcases slots a.first k with rfl | rfl | rfl
  · rw [u,InitialFans.single_sum,lab.xy,Multiset.sum_add,sum,sum,
      BinaryChoice.Meeting.choose,ite_eq_right low.not_ge]
    rfl
  · rw [v,InitialFans.single_sum,lab.z,sum,BinaryChoice.Meeting.choose,ite_eq_right low.not_ge]
    rfl
  · rw [w,InitialFans.single_sum,lab.k,sum,BinaryChoice.Meeting.choose,ite_eq_right low.not_ge]
    rfl

theorem Roster.superposed_output (out : Roster a θ g new) (he : 0 < ε)
    (low : a.product < θ) (k : Family) :
    family g new k = InitialFans.single (MeetingRule.input a.first a.next k).sum := by
  rw [out.family_eq,← superposed_strength he low,← a.sum he]
  obtain ⟨u,v,w⟩ := a.simplified_output low
  rcases slots a.first k with rfl | rfl | rfl <;> simp only [u,v,w,InitialFans.single_sum]

private theorem sound_le (he : 0 < ε) {u : Family × ℝ}
    (edge : InitialFans.Edge G b (2 * ε) l u r) (hk : u.1 ≠ contact) : u.2 ≤ 2 * ε := by
  cases edge with
  | shock drop => exact drop.le.trans (by positivity)
  | rare _ size => exact size
  | stationary => exact (hk rfl).elim

/-- Two sound waves of the same family can meet only if at least one
is negative. Hence superposition cannot increase the rarefaction cap. -/
theorem mesh_superposed (he : 0 < ε) (low : a.product < θ) : Mesh a θ := by
  intro k hk live _
  rw [superposed_strength he low,MeetingRule.input,Multiset.sum_add]
  by_cases h : a.first.1 = k
  · have fst := sound_le he a.one (h ▸ hk)
    by_cases e : a.next.1 = k
    · simp only [h,e,ite_true,Multiset.sum_singleton]
      have snd := sound_le he a.two (e ▸ hk)
      rcases a.allowed with lt | ⟨_,_,neg | neg⟩
      · rw [h,e] at lt
        exact (lt_irrefl _ lt).elim
      · linarith
      · linarith
    · simpa [h,e] using fst
  · have e := live.resolve_left h
    simpa [h,e] using sound_le he a.two (e ▸ hk)

/-- Smallest tolerance at least ε whose doubled value covers the path. -/
def tolerance (a : Pair D ε) (θ : ℝ) := max ε (a.bound θ / 2)

theorem le_tolerance (a : Pair D ε) (θ : ℝ) : ε ≤ tolerance a θ := le_max_left _ _

theorem tolerance_eq (he : 0 < ε) : tolerance a θ = ε ↔ Mesh a θ := by
  rw [mesh_iff he,tolerance,max_eq_left_iff,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]

/-- Data accompanying the packet for the next flight. The signed update
keeps the original birth mesh ε even when legality uses a larger η. -/
structure Replacement (a : Pair D ε) (θ c η : ℝ) (F : Scene ℕ) (f : Data)
    (p : ℕ × ℕ) (g : Data) (new : List ℕ) : Prop where
  packet : Packet G b c η F f p g new
  roster : Roster a θ g new
  fits : ∀ i ∈ new, (g i).Fits G c (nominal G c g i)
  inside : ∀ i ∈ new, (g i).left ∈ closedBall b D.d ∧ (g i).right ∈ closedBall b D.d
  signed : ∀ rest : Multiset ℝ, BornTags.History.SignedStep ε (a.choose θ)
    ({(f p.1).strength} + {(f p.2).strength} + rest)
    (↑((waves g new).map Prod.snd) + rest)

private theorem sum_extra (g : Data) (nd : new.Nodup) :
    (∑ i ∈ new.toFinset, if (g i).kind = none then (g i).strength else 0) =
      extraStrength g new := by
  induction new with
  | nil => simp [extraStrength,extras]
  | cons i is ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using ne),ih nd]
    cases h : (g i).kind <;> simp [extraStrength,extras,h]

/-- The total nonphysical strength on the fresh labels of the result
scene is the actual discrepancy of the solver's terminal state. -/
theorem Replacement.result_extra (out : Replacement a θ c η F f p g new) :
    (∑ i ∈ new.toFinset, if (g i).kind = none then (result G c F p g new).σ i else 0) =
      dist (a.point θ) a.right := by
  rw [← out.roster.extra_eq,← sum_extra g out.packet.unique]
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp [result,replace,List.mem_toFinset.mp hi]

private theorem traces (h : a.After θ x) (c : ℝ) {e : Entry} (he : e ∈ entries h) :
    e.Fits G c (e.nominal G c) ∧ e.left ∈ closedBall b D.d ∧ e.right ∈ closedBall b D.d := by
  rcases List.mem_append.mp he with phys | extra
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp phys
    obtain ⟨hl,hr,_⟩ := h.path.member hu
    exact ⟨h.path.fits (f := u) D.bounds hu,hl,hr⟩
  · unfold residual at extra
    split at extra
    · contradiction
    · obtain rfl := List.mem_singleton.mp extra
      exact ⟨rfl,h.path.project.right,(D.cut _ a.initial.left _ a.initial.right 1 one_pos).right⟩

section
variable (pair : Pair D ε) (threshold : ℝ) (scene : Scene ℕ) (old : Data) (hit : ℕ × ℕ)
  (he : 0 < ε) (hc : m.J ≤ c)
  (one : old hit.1 = ⟨pair.left,pair.middle,some pair.first⟩)
  (two : old hit.2 = ⟨pair.middle,pair.right,some pair.next⟩)
include he hc one two

/-- Allocate consecutive labels at any sufficient offset. The identified
incoming entries determine the endpoints, including across the cyclic cut. -/
theorem packet_at (start : ℕ) (hn : ∀ i ∈ scene.labels, i < start)
    (le : pair.bound threshold ≤ 2 * η) :
    ∃ h : pair.After threshold (scene.x hit.1), Replacement pair threshold c η scene old hit
      (data start (entries h)) (names start (entries h)) := by
  obtain ⟨h⟩ := pair.after he threshold (scene.x hit.1)
  have eq := read start (entries h)
  have roster := roster_of_read h eq
  have mem (i : ℕ) (hi : i ∈ names start (entries h)) :
      data start (entries h) i ∈ entries h := by
    have hm := List.mem_map_of_mem (f := data start (entries h)) hi
    rw [eq] at hm
    exact hm
  exact ⟨h,
    packet_of_read h hc le one two eq (fresh hn _) List.nodup_range',
    roster,fun i hi => (traces h c (mem i hi)).1,
    fun i hi => (traces h c (mem i hi)).2,roster.signed one two⟩

/-- Both solver branches produce an ordered legal packet unconditionally
at the enlarged tolerance. -/
theorem packet :
    ∃ g new, Replacement pair threshold c (tolerance pair threshold) scene old hit g new := by
  have le : pair.bound threshold ≤ 2 * tolerance pair threshold := by
    have h : pair.bound threshold / 2 ≤ tolerance pair threshold := le_max_right _ _
    linarith
  obtain ⟨_,out⟩ := packet_at pair threshold scene old hit he hc one two (offset scene)
    (fun _ hi => lt_offset hi) le
  exact ⟨_,_,out⟩

/-- Use the original tolerance when the continuing rarefactions fit. -/
theorem packet_mesh (mesh : Mesh pair threshold) :
    ∃ g new, Replacement pair threshold c ε scene old hit g new := by
  have out := packet pair threshold scene old hit he hc one two
  rw [(tolerance_eq he).mpr mesh] at out
  exact out

theorem packet_superposed (low : pair.product < threshold) :
    ∃ g new, Replacement pair threshold c ε scene old hit g new :=
  packet_mesh pair threshold scene old hit he hc one two (mesh_superposed he low)

end

end Physical
end Cycle
end PeriodicEuler
end
end
