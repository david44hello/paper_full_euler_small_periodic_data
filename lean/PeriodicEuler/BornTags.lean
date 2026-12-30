-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TurnCount

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace BornTags

open Finiteness UnitInteractions LocalGeneration PrefixLink.CrossingGeometry
open TransverseGeneration TurnCount

set_option autoImplicit false

/-! Lemma 2.5. Keep the signs on each physical row. At event i the choice
of continuing label uses only the first i assignments. Even labels that
have died are reserved permanently. -/

structure History where
  d : Diagram
  ε : ℝ
  row : ℕ → Roster
  tags : ℕ → Tags

/-- The remaining records are carried through unchanged by physical tagging. -/
structure Extras where
  m : ℕ
  mixed : ℕ → ℕ × ℕ
  error : ℕ → Finiteness.Path
  rare : Finset ℕ
  fan : ℕ → Finiteness.Path

namespace History

variable {h : History} {i j k n f : ℕ} {C B Δ θ : ℝ}

/-- Table just before event i, starting with generation one. The entries
at unallocated indices have no significance. -/
def gen (h : History) : ℕ → ℕ → ℕ
  | 0 => fun _ => 1
  | i+1 => (h.tags i).assign (h.gen i) h.ε (h.d.event i)

/-- Each event is recorded as it occurs. Only the generation table is
read at the end of the prefix. -/
def book (h : History) (n : ℕ) (x : Extras) : Book where
  n := n
  m := x.m
  event i := (h.tags i).pair (h.gen i) (h.d.event i)
  gen := h.gen n
  live i := magnitudes (h.row i)
  spawn i := magnitudes ((h.tags i).spawn h.ε (h.d.event i))
  mixed := x.mixed
  error := x.error
  rare := x.rare
  fan := x.fan

/-- The allocator may leave gaps. No bound on the incident tags is assumed. -/
structure Allocated (h : History) (n : ℕ) : Prop where
  initial : ∀ f ∈ Roster.ids (h.row 0), f < (h.tags 0).base
  next : ∀ i < n, (h.tags i).base + (births h.ε (h.d.event i)).length ≤ (h.tags (i+1)).base

/-- Start just past the initial labels (at zero for an empty row).
Advance by the actual number of pieces, including repeated strengths. -/
def pointer (d : Diagram) (ε : ℝ) (s : Roster) : ℕ → ℕ
  | 0 => (Roster.ids s).sup Nat.succ
  | i+1 => pointer d ε s i + (births ε (d.event i)).length

def sequential (d : Diagram) (ε : ℝ) (row : ℕ → Roster) (parents : ℕ → ℕ × ℕ) : History :=
  ⟨d, ε, row, fun i => ⟨(parents i).1, (parents i).2, pointer d ε (row 0) i⟩⟩

theorem sequential_allocated (d : Diagram) (ε : ℝ) (row : ℕ → Roster)
    (parents : ℕ → ℕ × ℕ) (n : ℕ) : (sequential d ε row parents).Allocated n := by
  constructor
  · intro f hf
    exact Finset.le_sup (f := Nat.succ) hf
  · intro i _
    exact le_rfl

namespace Allocated

theorem mono (a : h.Allocated n) (hij : i ≤ j) (hj : j ≤ n) :
    (h.tags i).base ≤ (h.tags j).base := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans ((Nat.le_add_right _ _).trans (a.next j hj))

theorem interval (a : h.Allocated n) (hi : i < n)
    (hf : f ∈ Roster.ids ((h.tags i).spawn h.ε (h.d.event i))) :
    (h.tags i).base ≤ f ∧ f < (h.tags (i+1)).base := by
  simp only [Roster.ids, Tags.spawn, Multiset.map_coe, List.map_map,
    Multiset.mem_toFinset, Multiset.mem_coe] at hf
  change f ∈ ((births h.ε (h.d.event i)).zipIdx (h.tags i).base).map Prod.snd at hf
  rw [List.zipIdx_map_snd, List.mem_range'] at hf
  have := a.next i hi
  omega

/-- A prefix and any longer prefix agree below the earlier pointer. -/
theorem stable (a : h.Allocated n) (hij : i ≤ j) (hj : j ≤ n) (hf : f < (h.tags i).base) :
    h.gen j f = h.gen i f := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j ij ih =>
    have le : j ≤ n := by omega
    rw [gen, Tags.old (hf.trans_le (a.mono ij le)), ih le]

theorem genOne (a : h.Allocated n) (x : Extras) :
    ∀ f ∈ (h.book n x).initial, (h.book n x).gen f = 1 := by
  intro f hf
  rw [Book.initial, book, ids_magnitudes] at hf
  exact a.stable (Nat.zero_le n) le_rfl (a.initial f hf)

/-- Replaying a past assignment in the final table changes no entry.
This includes all entries reserved for subsequent births. -/
theorem assigned (a : h.Allocated n) (hi : i < n) (v : (h.tags i).Valid) :
    h.gen n = (h.tags i).assign (h.gen n) h.ε (h.d.event i) := by
  funext f
  by_cases hf : f ∈ Roster.ids (magnitudes ((h.tags i).spawn h.ε (h.d.event i)))
  · have mem : f ∈ Roster.ids ((h.tags i).spawn h.ε (h.d.event i)) := by
      rwa [ids_magnitudes] at hf
    have hu := (a.interval hi mem).2
    calc
      h.gen n f = h.gen (i+1) f := a.stable hi le_rfl hu
      _ = _ := by
        rw [gen, Tags.assign, Tags.assign, ite_eq_left hf, ite_eq_left hf,
          a.stable hi.le le_rfl v.first, a.stable hi.le le_rfl v.other]
  · rw [Tags.assign, ite_eq_right hf]

theorem pair (a : h.Allocated n) (hi : i < n) (v : (h.tags i).Valid) :
    (h.tags i).pair (h.gen i) (h.d.event i) = (h.tags i).pair (h.gen n) (h.d.event i) := by
  simp only [Tags.pair, a.stable hi.le le_rfl v.first, a.stable hi.le le_rfl v.other]

end Allocated

/-- Both sides are signed multisets. The bystanders are identical and
the two parents must actually be present, with multiplicity. -/
def Step (h : History) (i : ℕ) : Prop :=
  ∃ r : Roster, h.row i = (h.tags i).incoming (h.d.event i) + r ∧
    h.row (i+1) = (h.tags i).outgoing (h.gen i) h.ε (h.d.event i) + r

/-- The raw observations on a prefix. There is no assumption of fresh
births, valid incident tags or uniqueness of later rows. -/
structure Updates (h : History) (n : ℕ) (C : ℝ) : Prop extends h.Allocated n where
  init : ((h.row 0).map Prod.fst).Nodup
  binary : ∀ i < n, Binary (h.d.event i)
  solver : ∀ i < n, Event.Solver C (h.d.event i)
  step : ∀ i < n, h.Step i

private theorem inputs (t : Tags) {e : Event} (he : Live e) :
    (t.incoming e).map Prod.fst = {t.first} + {t.other} := by
  simp [Tags.incoming, Roster.one, he.first, he.other]

/-- Each continuing slot consumes at most one copy of its parent. -/
private theorem kept_le (t : Tags) (g : ℕ → ℕ) {e : Event} (he : Live e) :
    (t.kept g e).map Prod.fst ≤ (t.incoming e).map Prod.fst := by
  have one (f : ℕ) (x : ℝ) : (Roster.one f x).map Prod.fst ≤ {f} := by
    by_cases hz : x = 0 <;> simp [Roster.one, hz]
  rw [inputs t he, Tags.kept]
  split
  · apply (one _ _).trans
    unfold Tags.pair
    split
    · exact le_add_of_nonneg_right zero_le
    · exact le_add_of_nonneg_left zero_le
  · rw [Multiset.map_add]
    exact add_le_add (one _ _) (one _ _)

namespace Updates

variable (u : h.Updates n C)
include u

theorem live (hi : i < n) : Live (h.d.event i) := (u.binary i hi).live (u.solver i hi)

private theorem survivors (hi : i < n) :
    (h.row (i+1)).map Prod.fst ≤
      (h.row i).map Prod.fst + ((h.tags i).spawn h.ε (h.d.event i)).map Prod.fst := by
  obtain ⟨r, pre, post⟩ := u.step i hi
  rw [post, pre, Tags.outgoing, add_right_comm _ _ r]
  simp only [Multiset.map_add]
  exact add_le_add_left (add_le_add_left (kept_le _ _ (u.live hi)) _) _

/-- The invariant uses the pointer at the start of the indicated row. -/
theorem below (hi : i ≤ n) (hf : f ∈ Roster.ids (h.row i)) : f < (h.tags i).base := by
  induction i with
  | zero => exact u.initial f hf
  | succ i ih =>
    have mem := Multiset.mem_of_le (u.survivors hi) (Multiset.mem_toFinset.mp hf)
    rcases Multiset.mem_add.mp mem with old | born
    · have le : i ≤ n := by omega
      exact (ih le (Multiset.mem_toFinset.mpr old)).trans_le
        (u.toAllocated.mono (Nat.le_succ i) hi)
    · exact (u.toAllocated.interval hi (Multiset.mem_toFinset.mpr born)).2

theorem fresh (hi : i < n) (hk : k ≤ i) :
    Disjoint (Roster.ids ((h.tags i).spawn h.ε (h.d.event i))) (Roster.ids (h.row k)) := by
  refine Finset.disjoint_left.mpr fun f hf hg => ?_
  have old := u.below (hk.trans hi.le) hg
  exact (old.trans_le (u.toAllocated.mono hk hi.le)).not_ge (u.toAllocated.interval hi hf).1

theorem nodup (hi : i ≤ n) : ((h.row i).map Prod.fst).Nodup := by
  induction i with
  | zero => exact u.init
  | succ i ih =>
    apply Multiset.nodup_of_le (u.survivors hi)
    refine Multiset.nodup_add.mpr ⟨ih (by omega), Tags.spawn_nodup _ _ _, ?_⟩
    exact Multiset.disjoint_left.mpr fun {_} hf hg =>
      Finset.disjoint_left.mp (u.fresh hi le_rfl)
        (Multiset.mem_toFinset.mpr hg) (Multiset.mem_toFinset.mpr hf)

theorem incident (hi : i < n) {r : Roster}
    (pre : h.row i = (h.tags i).incoming (h.d.event i) + r) :
    (h.tags i).Valid ∧ (h.tags i).first ∉ Roster.ids r ∧ (h.tags i).other ∉ Roster.ids r := by
  have nd := u.nodup hi.le
  rw [pre, Multiset.map_add, inputs _ (u.live hi)] at nd
  have bounds (f : ℕ) (hf : f ∈ ({(h.tags i).first} + {(h.tags i).other} : Multiset ℕ)) :
      f < (h.tags i).base := by
    apply u.below hi.le
    rw [pre, Roster.ids, Multiset.map_add, inputs _ (u.live hi)]
    exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inl hf))
  obtain ⟨pair, _, rest⟩ := Multiset.nodup_add.mp nd
  have away (f : ℕ) (hf : f ∈ ({(h.tags i).first} + {(h.tags i).other} : Multiset ℕ)) :
      f ∉ Roster.ids r :=
    fun hm => Multiset.disjoint_left.mp rest hf (Multiset.mem_toFinset.mp hm)
  exact ⟨⟨by simpa using pair, bounds _ (by simp), bounds _ (by simp)⟩,
    away _ (by simp), away _ (by simp)⟩

theorem valid (hi : i < n) : (h.tags i).Valid := by
  obtain ⟨_, pre, _⟩ := u.step i hi
  exact (u.incident hi pre).1

theorem pair (hi : i < n) :
    (h.tags i).pair (h.gen i) (h.d.event i) = (h.tags i).pair (h.gen n) (h.d.event i) :=
  u.toAllocated.pair hi (u.valid hi)

/-- The birth rule holds in the final table, even for a front that
disappears before the prefix ends. -/
theorem born (hi : i < n) (hf : f ∈ Roster.ids ((h.tags i).spawn h.ε (h.d.event i))) :
    h.gen n f = max (h.gen n (h.tags i).first) (h.gen n (h.tags i).other) + 1 := by
  have eq := congrFun (u.toAllocated.assigned hi (u.valid hi)) f
  rwa [Tags.assign, ids_magnitudes, ite_eq_left hf] at eq

theorem product (x : Extras) (hi : i < n) :
    ((h.book n x).event i).product =
      (h.d.event i).X₁ + (h.d.event i).X₂ + (h.d.event i).X₃ :=
  Tags.product _ _ ((u.live hi).pattern (u.solver i hi))

/-- Identify the book with the three product sums of the physical events. -/
theorem products (x : Extras) :
    (h.book n x).products = (totals h.d.event n).X₁ + (totals h.d.event n).X₂ +
      (totals h.d.event n).X₃ := by
  simp only [Book.products, totals, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => u.product x (Finset.mem_range.mp hi)

theorem tagged (x : Extras)
    (simple : ∀ i < n, (h.d.event i).X₁ + (h.d.event i).X₂ + (h.d.event i).X₃ < θ →
      (h.d.event i).v = (h.d.event i).z ∧ (h.d.event i).l = (h.d.event i).k) :
    Tagged h.d (h.book n x) h.tags h.ε θ := by
  refine ⟨?_, u.next, fun _ hi => u.pair hi, fun _ _ => rfl, ?_⟩
  · rw [Book.initial, book, ids_magnitudes]
    exact u.initial
  · intro i hi lt
    rw [u.product x hi] at lt
    exact simple i hi lt

/-- Lift the actual signed edit to the final book. Stability lets us use
the final table as the input to the one-event replacement theorem. -/
theorem replacement (x : Extras) (hi : i < n) (he : 0 < h.ε) (hc : 0 ≤ C) (hb : 2 * C ≤ B)
    (cap : mass (Roster.values ((h.book n x).live i)) ≤ Δ) (hd : Δ ≤ 1) :
    ((h.book n x).event i).Local (h.book n x).gen B Δ ∧ (h.book n x).Update i := by
  obtain ⟨r, pre, post⟩ := u.step i hi
  obtain ⟨v, away⟩ := u.incident hi pre
  refine v.replacement (r := magnitudes r) he (u.binary i hi) (u.solver i hi) hc hb cap hd
    (u.toAllocated.assigned hi v) (u.pair hi) rfl ?_ ?_ ?_
  · rwa [ids_magnitudes]
  · simp only [book, pre, magnitudes_add]
  · simp only [book, post, magnitudes_add, Tags.outgoing, Tags.kept, u.pair hi]

theorem edits (x : Extras) (he : 0 < h.ε) (hc : 0 ≤ C) (hb : 2 * C ≤ B) (hd : Δ ≤ 1)
    (cap : ∀ i ≤ n, mass (Roster.values (h.row i)) ≤ Δ) : Edits (h.book n x) B Δ := by
  have total (i : ℕ) (hi : i ≤ n) : mass (Roster.values ((h.book n x).live i)) ≤ Δ := by
    simpa [book, mass, Roster.values, magnitudes] using cap i hi
  have step (i : ℕ) (hi : i < n) := u.replacement x hi he hc hb (total i hi.le) hd
  exact ⟨fun i hi => (step i hi).1, total, fun i hi => (step i hi).2⟩

/-- Physical book data for the two counting and accounting certificates.
Neither the generation function nor any of its equations are inputs. -/
theorem bookData (x : Extras) (he : 0 < h.ε) (hc : 0 ≤ C) (hb : 2 * C ≤ B) (hd : Δ ≤ 1)
    (cap : ∀ i ≤ n, mass (Roster.values (h.row i)) ≤ Δ)
    (simple : ∀ i < n, (h.d.event i).X₁ + (h.d.event i).X₂ + (h.d.event i).X₃ < θ →
      (h.d.event i).v = (h.d.event i).z ∧ (h.d.event i).l = (h.d.event i).k) :
    let b := h.book n x
    Tagged h.d b h.tags h.ε θ ∧ Edits b B Δ ∧
    ((b.live 0).map Prod.fst).Nodup ∧ ∀ f ∈ b.initial, b.gen f = 1 := by
  refine ⟨u.tagged x simple, u.edits x he hc hb hd cap, ?_, u.toAllocated.genOne x⟩
  simpa only [book, magnitudes, Multiset.map_map, Function.comp_def] using u.init

end Updates

/-- The projection to signed strengths, forgetting the labels. A packet
from the secondary family is split exactly in the birth case. -/
def SignedStep (ε : ℝ) (e : Event) (s t : Multiset ℝ) : Prop :=
  ∃ w : Multiset ℝ,
    s = front e.x + front e.y + front e.z + front e.k + w ∧
    t = front e.u + InitialFans.outgoing ε |e.z| e.v + front e.l + w

private theorem take_one {s : Roster} {x : ℝ} {w : Multiset ℝ} (hx : x ≠ 0)
    (eq : Roster.values s = front x + w) :
    ∃ f : ℕ, ∃ r : Roster, s = Roster.one f x + r ∧ Roster.values r = w := by
  rw [front, ite_eq_right hx, Multiset.singleton_add] at eq
  obtain ⟨⟨f,y⟩, mem, e, rest⟩ := (Multiset.map_eq_cons Prod.snd s w x).mpr eq
  change y = x at e
  subst y
  refine ⟨f, s.erase (f,x), ?_, rest⟩
  rw [Roster.one, ite_eq_right hx, Multiset.singleton_add, Multiset.cons_erase mem]

/-- Select the parents one at a time so equal strengths still use two
different occurrences. -/
private theorem take_pair {s : Roster} {e : Event} {w : Multiset ℝ} (p : Live e)
    (sol : Event.Solver C e)
    (eq : Roster.values s = front e.x + front e.y + front e.z + front e.k + w) :
    ∃ f g : ℕ, ∃ r : Roster,
      s = Roster.one f e.x + Roster.one g (partner e) + r ∧ Roster.values r = w := by
  rw [← Tags.signed_in ⟨0,0,0⟩ (p.pattern sol), Tags.incoming, values_add, values_one,
    values_one, add_assoc] at eq
  obtain ⟨f, a, rfl, ea⟩ := take_one p.first eq
  obtain ⟨g, r, rfl, er⟩ := take_one p.other ea
  exact ⟨f, g, r, (add_assoc _ _ _).symm, er⟩

/-- Lift any finite history of signed replacements to sequentially
labelled rows, starting with a given enumeration. This concerns the
strength multisets only. Spatial incidences are separate observations. -/
theorem label {d : Diagram} {ε : ℝ} {w : ℕ → Multiset ℝ} {s : Roster}
    (init : (s.map Prod.fst).Nodup) (start : Roster.values s = w 0)
    (binary : ∀ i < n, Binary (d.event i)) (solver : ∀ i < n, Event.Solver C (d.event i))
    (steps : ∀ i < n, SignedStep ε (d.event i) (w i) (w (i+1))) :
    ∃ row parents, row 0 = s ∧ (∀ i ≤ n, Roster.values (row i) = w i) ∧
      (sequential d ε row parents).Updates n C := by
  induction n with
  | zero =>
    refine ⟨fun _ => s, fun _ => (0,0), rfl, ?_, sequential_allocated _ _ _ _ _, init,
      binary, solver, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    intro i hi
    rwa [Nat.eq_zero_of_le_zero hi]
  | succ n ih =>
    obtain ⟨row, parents, first, read, run⟩ := ih
      (fun i hi => binary i (Nat.lt_succ_of_lt hi))
      (fun i hi => solver i (Nat.lt_succ_of_lt hi))
      (fun i hi => steps i (Nat.lt_succ_of_lt hi))
    have lastIndex := Nat.lt_succ_self n
    have live := (binary n lastIndex).live (solver n lastIndex)
    obtain ⟨w', pre, post⟩ := steps n lastIndex
    obtain ⟨f, g, r, hin, hr⟩ := take_pair live (solver n lastIndex) ((read n le_rfl).trans pre)
    let old := sequential d ε row parents
    let t : Tags := ⟨f,g,pointer d ε s n⟩
    let out := t.outgoing (old.gen n) ε (d.event n) + r
    let row' := Function.update row (n+1) out
    let parents' := Function.update parents n (f,g)
    let new := sequential d ε row' parents'
    have keep (i : ℕ) (hi : i ≤ n) : row' i = row i :=
      Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hi)) _ _
    have base := keep 0 (Nat.zero_le _)
    have last : new.tags n = t := by
      simp only [new, sequential, parents', Function.update_self, base, first, t]
    have prev (i : ℕ) (hi : i < n) : new.tags i = old.tags i := by
      simp only [new, old, sequential, parents', Function.update_of_ne hi.ne, base]
    have agree (i : ℕ) (hi : i ≤ n) : new.gen i = old.gen i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [gen, gen, prev i hi, ih (by omega)]
        rfl
    refine ⟨row', parents', base.trans first, ?_, sequential_allocated _ _ _ _ _, ?_,
      binary, solver, ?_⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · rw [show row' (n+1) = out from Function.update_self .., values_add, hr,
          t.signed_out _ _ (live.pattern (solver n lastIndex))]
        exact post.symm
      · rw [keep i (Nat.le_of_lt_succ lt), read i (Nat.le_of_lt_succ lt)]
    · change (row' 0 |>.map Prod.fst).Nodup
      rwa [base, first]
    · intro i hi
      change new.Step i
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
      · refine ⟨r, ?_, ?_⟩
        · rw [last, show new.row i = row i from keep i le_rfl]
          exact hin
        · rw [last, agree i le_rfl]
          exact Function.update_self ..
      · obtain ⟨z, a, b⟩ := run.step i lt
        refine ⟨z, ?_, ?_⟩
        · rw [prev i lt, show new.row i = row i from keep i lt.le]
          exact a
        · rw [prev i lt, agree i lt.le, show new.row (i+1) = row (i+1) from keep _ lt]
          exact b

/-- Number the three initial families together, before taking absolute values. -/
def firstRow (d : Diagram) : Roster :=
  ↑((d.stage 0 .fast ++ d.stage 0 .slow ++ d.stage 0 .contact).zipIdx.map
    fun z => (z.2, z.1.σ))

theorem firstRow_nodup (d : Diagram) : ((firstRow d).map Prod.fst).Nodup := by
  rw [firstRow, Multiset.map_coe, List.map_map, Multiset.coe_nodup]
  exact List.nodup_zipIdx_map_snd _

theorem firstRow_values (d : Diagram) :
    Roster.values (firstRow d) = d.history.sounds 0 + d.history.contacts 0 := by
  rw [Roster.values, firstRow, Multiset.map_coe, List.map_map]
  change ((List.map (Crossings.Front.σ ∘ Prod.fst)
    (d.stage 0 .fast ++ d.stage 0 .slow ++ d.stage 0 .contact).zipIdx) : Multiset ℝ) = _
  rw [← List.map_map, List.zipIdx_map_fst]
  simp only [Diagram.history, roster, List.map_append, Multiset.coe_add]

theorem firstRow_plan {F : RiemannSolver} {u : Profile} (p : Sampling.Plan F u)
    {d : Diagram} {ε : ℝ} (start : d.stage 0 = p.initialStage k ε) :
    magnitudes (firstRow d) = p.initialRoster k ε := by
  rw [magnitudes, firstRow, start, Multiset.map_coe, List.map_map]
  rfl

/-- The ordinary diagram labels determine the continuing slots. Only
a newly emitted secondary packet needs the actual mesh splitting rule. -/
theorem SignedStep.of_layout {d : Diagram} {ε : ℝ} (lay : d.Layout n) (hi : i < n)
    (lab : d.Labels i) (live : Live (d.event i))
    (split : (d.event i).z = 0 →
      d.output i (d.secondary i) = ↑(InitialFans.split ε (d.event i).v)) :
    SignedStep ε (d.event i) (d.history.sounds i + d.history.contacts i)
      (d.history.sounds (i+1) + d.history.contacts (i+1)) := by
  have hu := lab.u.continuing (ne_of_gt
    (add_pos_of_pos_of_nonneg (abs_pos.mpr live.first) (abs_nonneg _)))
  have hv : d.output i (d.secondary i) =
      InitialFans.outgoing ε |(d.event i).z| (d.event i).v := by
    unfold InitialFans.outgoing
    split
    · exact split (abs_eq_zero.mp (by assumption))
    · exact lab.v.continuing (by assumption)
  obtain ⟨a, b⟩ := lay.rosters hi (d.primary i)
  obtain ⟨c, e⟩ := lay.rosters hi (d.secondary i)
  obtain ⟨k, l⟩ := lay.rosters hi .contact
  change SignedStep _ _ (d.history.sounds i + roster (d.stage i .contact))
    (d.history.sounds (i+1) + roster (d.stage (i+1) .contact))
  rw [d.sound_order i i, d.sound_order i (i+1), a, b, c, e, k, l,
    lab.xy, lab.z, lab.k, hu, hv, lab.l]
  refine ⟨roster (d.change i (d.primary i)).rest + roster (d.change i (d.secondary i)).rest +
    roster (d.change i .contact).rest, ?_, ?_⟩ <;> ac_rfl

/-- Existence at the level of signed rosters for the physical diagram.
The same rows and tags work at all cutoffs. -/
theorem labelDiagram {d : Diagram} {ε : ℝ} (lay : d.Layout n)
    (lab : ∀ i < n, d.Labels i) (binary : ∀ i < n, Binary (d.event i))
    (solver : ∀ i < n, Event.Solver C (d.event i))
    (split : ∀ i < n, (d.event i).z = 0 →
      d.output i (d.secondary i) = ↑(InitialFans.split ε (d.event i).v)) :
    ∃ row parents, row 0 = firstRow d ∧
      (∀ i ≤ n, Roster.values (row i) = d.history.sounds i + d.history.contacts i) ∧
      (sequential d ε row parents).Updates n C :=
  label (w := fun i => d.history.sounds i + d.history.contacts i)
    (firstRow_nodup d) (firstRow_values d) binary solver fun i hi =>
      SignedStep.of_layout lay hi (lab i hi) ((binary i hi).live (solver i hi)) (split i hi)

/-! For an already marked diagram one can retain the actual occurrences
at each site instead of choosing parents from the strength multiset. -/

open Crossings (Track)

def signedRow (l : List (ℕ × Track)) : Roster :=
  ↑(l.map fun z => (z.1, z.2.σ))

def packetAt (x T : ℝ) (l : List (ℕ × Track)) : Roster :=
  signedRow (l.filter fun z => atSite x (Marks.frame T z))

private theorem splitRow (x T : ℝ) (l : List (ℕ × Track)) :
    signedRow l = packetAt x T l + signedRow (Marks.bystanders x T l) := by
  rw [packetAt, Marks.bystanders, signedRow, signedRow, signedRow, Multiset.coe_add,
    ← List.map_append]
  exact Multiset.coe_eq_coe.mpr
    ((List.filter_append_perm (fun z => atSite x (Marks.frame T z)) l).map _).symm

private theorem bystanders_eq {l r : List (ℕ × Track)} {T : ℝ} (a : Marks.Aligned T l r) :
    signedRow l = signedRow r := by
  obtain ⟨b, c, rfl, a⟩ := a
  apply Multiset.coe_eq_coe.mpr
  apply ((List.perm_append_comm (l₁ := b) (l₂ := c)).map _).trans
  generalize c ++ b = l at a ⊢
  induction a with
  | nil => exact .nil
  | @cons z w _ _ eq _ ih =>
    have e : (z.1, z.2.σ) = (w.1, w.2.σ) :=
      Prod.ext eq.1 (congrArg Crossings.Front.σ eq.2)
    rw [List.map_cons, List.map_cons, e]
    exact .cons _ ih

/-- Only the two packets at the site and the alignment of the
bystanders are checked. The output uses the current generation table. -/
structure Sites (h : History) (row : ℕ → List (ℕ × Track)) (n : ℕ) : Prop where
  read : ∀ i ≤ n, h.row i = signedRow (row i)
  aligned : ∀ i < n, Marks.Aligned (h.d.dt i)
    (Marks.bystanders (h.d.site i) (h.d.dt i) (row i))
    (Marks.bystanders (h.d.site i) 0 (row (i+1)))
  incoming : ∀ i < n, packetAt (h.d.site i) (h.d.dt i) (row i) =
    (h.tags i).incoming (h.d.event i)
  outgoing : ∀ i < n, packetAt (h.d.site i) 0 (row (i+1)) =
    (h.tags i).outgoing (h.gen i) h.ε (h.d.event i)

namespace Sites

open scoped Classical

variable {row : ℕ → List (ℕ × Track)} (s : h.Sites row n)
include s

theorem step (hi : i < n) : h.Step i := by
  refine ⟨signedRow (Marks.bystanders (h.d.site i) 0 (row (i+1))), ?_, ?_⟩
  · rw [s.read i hi.le, splitRow (h.d.site i) (h.d.dt i), s.incoming i hi,
      bystanders_eq (s.aligned i hi)]
  · rw [s.read (i+1) hi, splitRow (h.d.site i) 0, s.outgoing i hi]

theorem updates (a : h.Allocated n) (init : ((row 0).map Prod.fst).Nodup)
    (binary : ∀ i < n, Binary (h.d.event i)) (solver : ∀ i < n, Event.Solver C (h.d.event i)) :
    h.Updates n C := by
  refine ⟨a, ?_, binary, solver, fun _ hi => s.step hi⟩
  rw [s.read 0 (Nat.zero_le _), signedRow, Multiset.map_coe, List.map_map, Multiset.coe_nodup]
  exact init

private theorem arrives (hi : i < n) {y : ℝ}
    (mem : (f,y) ∈ (h.tags i).incoming (h.d.event i)) :
    ∃ z : Track, (f,z) ∈ row i ∧ Int.fract (z.x (h.d.dt i)) = Int.fract (h.d.site i) ∧
      |z.σ| = |y| := by
  rw [← s.incoming i hi, packetAt, signedRow, Multiset.mem_coe] at mem
  obtain ⟨⟨g,z⟩, mz, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨mem, atSite'⟩ := List.mem_filter.mp mz
  exact ⟨z, mem, of_decide_eq_true atSite', rfl⟩

/-- Supply the two arriving tracks in generation order. The remaining
geometric observations use the original labels and no cutoff. -/
theorem labels (u : h.Updates n C) (x : Extras) (family : ℕ → Family)
    (paths : ∀ i < n, ∀ p, ((row i).filter (fun z => decide (family z.1 = p))).map
      Prod.snd = h.d.paths i p)
    (same : ∀ i < n, merge (h.d.event i) = true ↔
      family (h.tags i).first = family (h.tags i).other) :
    ∃ t : Marks, t.row = row ∧ t.family = family ∧ t.Labels h.d (h.book n x) := by
  let b := h.book n x
  let hit (i f : ℕ) (z : Track) (y : ℝ) :=
    (f,z) ∈ row i ∧ Int.fract (z.x (h.d.dt i)) = Int.fract (h.d.site i) ∧ |z.σ| = y
  have tracks (i : ℕ) : ∃ z w : Track, i < n →
      hit i (b.event i).hi z (b.event i).a ∧ hit i (b.event i).lo w (b.event i).b := by
    by_cases hi : i < n
    · have live := u.live hi
      obtain ⟨z, hz⟩ := s.arrives (f := (h.tags i).first) (y := (h.d.event i).x) hi
        (by simp [Tags.incoming, Roster.one, live.first])
      obtain ⟨w, hw⟩ := s.arrives (f := (h.tags i).other) (y := partner (h.d.event i)) hi
        (by simp [Tags.incoming, Roster.one, live.other])
      simp only [b, book, Tags.pair]
      split
      · exact ⟨w,z,fun _ => ⟨hw,hz⟩⟩
      · exact ⟨z,w,fun _ => ⟨hz,hw⟩⟩
    · exact ⟨⟨fun _ => 0, 0⟩, ⟨fun _ => 0, 0⟩, fun h => (hi h).elim⟩
  choose high low both using tracks
  refine ⟨⟨family,row,high,low⟩, rfl, rfl, ?_, ?_, s.aligned, ?_,
    fun i hi => (both i hi).1, fun i hi => (both i hi).2⟩
  · intro i hi p
    unfold Marks.keep
    simpa using paths i hi p
  · intro i hi
    simp only [book, s.read i hi, signedRow, magnitudes, Multiset.map_coe, List.map_map]
    rfl
  · intro i hi
    simp only [book, Tags.pair]
    split
    · exact (same i hi).trans eq_comm
    · exact same i hi

end Sites

end History
end BornTags
end PeriodicEuler
end
end
