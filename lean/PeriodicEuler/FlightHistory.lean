-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.AffineRows
public import PeriodicEuler.Drift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace PeriodicEuler
namespace FlightHistory
open RunInput FrontConvergence

set_option autoImplicit false

/-! Between events and seam passages, use one interior row for both the
time continuity estimate and the entropy balance. Its left and right
states stay fixed. At a cut the two lists of incident fronts need only
give the same profile almost everywhere in space. -/

variable {r : OneStep.Run} {rows : ℝ → Row} {p q : Row} {U : Profile} {c : State}
  {a b s t u τ C h : ℝ}

/-- Spatial jump formula at one time, with a fixed reference state on
the left. Fronts reaching 0 are counted immediately to its right. Fronts
at 1 contribute only at 1. Tied increments are added together. -/
def Trace (U : Profile) (c : State) (p : Row) (h : ℝ) : Prop :=
  ∀ g : State → ℝ, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
    g (U x) = g c + ∑ i, if Drift.position (p.front i) h ≤ x then
      g (p.front i).right - g (p.front i).left else 0

/-- A concrete way to supply the spatial trace. Order the fronts by
`order` and list the consecutive states. Almost every x lies in a state
after precisely the first k fronts. Several coincident fronts can be
passed at once, with no points required in the intervening states. -/
theorem Trace.ofStates (order : Equiv.Perm (Fin p.m)) (w : Fin (p.m+1) → State)
    (left : ∀ i, (p.front (order i)).left = w i.castSucc)
    (right : ∀ i, (p.front (order i)).right = w i.succ)
    (cells : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), ∃ k : Fin (p.m+1),
      U x = w k ∧ ∀ i, Drift.position (p.front (order i)) h ≤ x ↔ i.castSucc < k) :
    Trace U (w 0) p h := by
  intro g
  filter_upwards [cells] with x hx
  obtain ⟨k,hx,hk⟩ := hx
  let F := fun j => g (w (min j k))
  have tel : F (Fin.last p.m) = F 0 + ∑ i : Fin p.m, (F i.succ - F i.castSucc) := by
    rw [Finset.sum_sub_distrib]
    linarith only [Fin.sum_univ_succ F, Fin.sum_univ_castSucc F]
  have h₀ : F 0 = g (w 0) := by simp [F]
  have h₁ : F (Fin.last p.m) = g (w k) := by simp [F, min_eq_right (Fin.le_last k)]
  rw [hx, ← h₁, tel, h₀, ← Equiv.sum_comp order (fun i =>
    if Drift.position (p.front i) h ≤ x then g (p.front i).right - g (p.front i).left else 0)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [left, right, hk]
  split
  · rename_i hlt
    have hle : i.succ ≤ k := hlt
    simp only [F, min_eq_left hle, min_eq_left hlt.le]
  · rename_i hge
    have hle : k ≤ i.succ := (le_of_not_gt hge).trans Fin.castSucc_lt_succ.le
    simp only [F, min_eq_right hle, min_eq_right (le_of_not_gt hge), sub_self]

/-- At zero offset this is the ordinary trace of a run row. -/
theorem Trace.of_represents {start ε : ℝ} (hp : p.Represents r t start C ε) :
    Trace (r.profile t) (r.profile t 0) p 0 := by
  intro g
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa only [EntropyStep.Jump.trace, Row.jumps, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, Drift.position, zero_mul, add_zero] using
    hp.trace g x (Ioc_subset_Icc_self hx)

private theorem Trace.component (ht : Trace U c p h) (g : State →ₗ[ℝ] ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), g (U x) =
      g (c + ∑ i, if Drift.position (p.front i) h ≤ x then
        (p.front i).right - (p.front i).left else 0) := by
  filter_upwards [ht g] with x hx
  simpa only [map_add, map_sum, apply_ite g, map_sub, map_zero] using hx

theorem Trace.state (ht : Trace U c p h) :
    U =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun x =>
      c + ∑ i, if Drift.position (p.front i) h ≤ x then
        (p.front i).right - (p.front i).left else 0 := by
  let rest := LinearMap.snd ℝ ℝ (ℝ × ℝ)
  filter_upwards [ht.component (LinearMap.fst ℝ ℝ (ℝ × ℝ)),
    ht.component ((LinearMap.fst ℝ ℝ ℝ).comp rest),
    ht.component ((LinearMap.snd ℝ ℝ ℝ).comp rest)] with x hv hp he
  exact Prod.ext hv (Prod.ext hp he)

/-- Away from the finite set of front positions, the right-continuous
step and the open-left interval used by the entropy integral agree. -/
theorem Trace.tails (ht : Trace U c p h) (g : State → ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      g (U x) = g c + ∑ i, Drift.tail (p.front i) h g x := by
  let y := fun i => Drift.position (p.front i) h
  filter_upwards [ht g, ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae ((countable_range y).ae_notMem volume)] with x hx hx' hn
  rw [hx]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have ne : Drift.position (p.front i) h ≠ x := fun he => hn ⟨i,he⟩
  simp only [Drift.tail, Set.indicator, mem_Ioc, hx'.2, and_true, le_iff_lt_or_eq, ne,
    or_false]

/-- The same moving fronts in a second interior row, up to relabelling
and a change of the lifts on the comparison line. -/
structure Match (p q : Row) (h : ℝ) where
  index : Fin p.m ≃ Fin q.m
  pos : ∀ i, periodLift ((q.front (index i)).x : Circle) = Drift.position (p.front i) h
  speed : ∀ i, (q.front (index i)).speed = (p.front i).speed
  left : ∀ i, (q.front (index i)).left = (p.front i).left
  right : ∀ i, (q.front (index i)).right = (p.front i).right

def Match.refl (p : Row) : Match p p (τ-τ) where
  index := Equiv.refl _
  pos i := by simp [Drift.position]
  speed _ := rfl
  left _ := rfl
  right _ := rfl

theorem Match.position (d : Match p q (u-τ)) (t : ℝ) (i : Fin p.m) :
    Drift.position (q.front (d.index i)) (t-u) = Drift.position (p.front i) (t-τ) := by
  unfold Drift.position
  rw [d.pos, d.speed]
  unfold Drift.position
  ring

theorem Match.trace_iff (d : Match p q (u-τ)) :
    Trace U c p (t-τ) ↔ Trace U c q (t-u) := by
  have eq (g : State → ℝ) (x : ℝ) :
      (∑ j, if Drift.position (q.front j) (t-u) ≤ x then
        g (q.front j).right - g (q.front j).left else 0) =
      ∑ i, if Drift.position (p.front i) (t-τ) ≤ x then
        g (p.front i).right - g (p.front i).left else 0 := by
    rw [← Equiv.sum_comp d.index]
    simp only [d.position, d.left, d.right]
  simp only [Trace, eq]

/-- A closed subflight between successive cuts. To stop at or before τ
we only need matching rows arbitrarily near the left end. No matching
condition is imposed on the actual event rows at a or b. -/
structure Leg (r : OneStep.Run) (rows : ℝ → Row) (C a b : ℝ) where
  τ : ℝ
  mid : τ ∈ Ioo a b
  c : State
  speed : ∀ i, |((rows τ).front i).speed| ≤ C
  inside : ∀ t ∈ Icc a b, ∀ i, Drift.position ((rows τ).front i) (t-τ) ∈ Icc (0 : ℝ) 1
  trace : ∀ t ∈ Icc a b, Trace (r.profile t) c (rows τ) (t-τ)
  early : ∀ t ∈ Ioc a τ, ∃ u ∈ Ioo a t, Nonempty (Match (rows τ) (rows u) (u-τ))

namespace Leg

theorem position_mem {f : Front} (ht : t ∈ Icc a b)
    (ha : Drift.position f (a-τ) ∈ Icc (0 : ℝ) 1)
    (hb : Drift.position f (b-τ) ∈ Icc (0 : ℝ) 1) :
    Drift.position f (t-τ) ∈ Icc (0 : ℝ) 1 := by
  unfold Drift.position at *
  rcases le_total 0 f.speed with hv | hv
  · exact ⟨ha.1.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.1 τ) hv) _),
      (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 τ) hv) _).trans hb.2⟩
  · exact ⟨hb.1.trans (add_le_add_right
      (mul_le_mul_of_nonpos_right (sub_le_sub_right ht.2 τ) hv) _),
      (add_le_add_right (mul_le_mul_of_nonpos_right (sub_le_sub_right ht.1 τ) hv) _).trans ha.2⟩

/-- When every interior row represents the run, only the two endpoint
traces require separate verification. The seam value is constant on the
open flight, and the endpoint bounds suffice for the whole flight. -/
def ofRows {start ε : ℝ} (mid : τ ∈ Ioo a b)
    (speed : ∀ i, |((rows τ).front i).speed| ≤ C)
    (first : ∀ i, Drift.position ((rows τ).front i) (a-τ) ∈ Icc (0 : ℝ) 1)
    (last : ∀ i, Drift.position ((rows τ).front i) (b-τ) ∈ Icc (0 : ℝ) 1)
    (rep : ∀ u ∈ Ioo a b, (rows u).Represents r u start C ε)
    (fixed : ∀ u ∈ Ioo a b, r.profile u 0 = r.profile τ 0)
    (same : ∀ u ∈ Ioo a b, Nonempty (Match (rows τ) (rows u) (u-τ)))
    (ha : Trace (r.profile a) (r.profile τ 0) (rows τ) (a-τ))
    (hb : Trace (r.profile b) (r.profile τ 0) (rows τ) (b-τ)) :
    Leg r rows C a b where
  τ := τ
  mid := mid
  c := r.profile τ 0
  speed := speed
  inside _ ht i := position_mem ht (first i) (last i)
  trace t ht := by
    rcases ht.1.eq_or_lt with h | h
    · exact h ▸ ha
    rcases ht.2.eq_or_lt with h' | h'
    · exact h' ▸ hb
    obtain ⟨e⟩ := same t ⟨h,h'⟩
    apply e.trace_iff.mpr
    rw [sub_self, ← fixed t ⟨h,h'⟩]
    exact Trace.of_represents (rep t ⟨h,h'⟩)
  early t ht := by
    obtain ⟨u,h₁,h₂⟩ := exists_between ht.1
    exact ⟨u,⟨h₁,h₂⟩,same u ⟨h₁,h₂.trans (ht.2.trans_lt mid.2)⟩⟩

variable (d : Leg r rows C a b)

include d in
theorem lt : a < b := d.mid.1.trans d.mid.2

/-- Use the lift in (0,1] at the interior time, even when the front was
recorded on a different period of the line. -/
def affine : AffineRows.Flight r.profile a b :=
  AffineRows.Flight.affine d.lt.le d.τ d.c
    (fun i : Fin (rows d.τ).m =>
      { (rows d.τ).front i with x := periodLift (((rows d.τ).front i).x : Circle) })
    fun t ht => (d.trace t ht).state.trans (AffineRows.row_eq_steps d.c
      (fun i => ((rows d.τ).front i).right - ((rows d.τ).front i).left)
      (d.inside t ht)).symm

theorem motion (ht : t ∈ Ioc a b) (e : Match (rows d.τ) (rows u) (u-d.τ)) :
    Drift.Motion r (rows u) a t u C := by
  have inside (v : ℝ) (hv : v ∈ Icc a b) (j : Fin (rows u).m) :
      Drift.position ((rows u).front j) (v-u) ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨i,rfl⟩ := e.index.surjective j
    rw [e.position]
    exact d.inside v hv i
  have ha : a ∈ Icc a b := ⟨le_rfl,d.lt.le⟩
  have ht' := Ioc_subset_Icc_self ht
  refine ⟨?_, inside a ha, inside t ht', ?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := e.index.surjective j
    rw [e.speed]
    exact d.speed i
  · intro g
    filter_upwards [((e.trace_iff).mp (d.trace t ht')).tails g,
      ((e.trace_iff).mp (d.trace a ha)).tails g] with x h₁ h₀
    rw [h₁, h₀, add_sub_add_left_eq_sub, Finset.sum_sub_distrib]

include d in
theorem extend (prev : Drift.Flights r rows s C a) (ht : t ∈ Ioc a b) (stop : t ≤ s+1) :
    Drift.Flights r rows s C t := by
  rcases lt_or_ge d.τ t with h | h
  · exact .snoc prev ⟨d.mid.1,h⟩ stop (d.motion ht (Match.refl _))
  · obtain ⟨u,hu,⟨e⟩⟩ := d.early t ⟨ht.1,h⟩
    exact .snoc prev hu stop (d.motion ht e)

end Leg

/-- A nonempty finite list of contiguous subflights, indexed by its
start and end times. The list may include seam cuts and event cuts. -/
inductive History (r : OneStep.Run) (rows : ℝ → Row) (C s : ℝ) : ℝ → Type where
  | single {b : ℝ} (f : Leg r rows C s b) : History r rows C s b
  | snoc {a b : ℝ} (prev : History r rows C s a) (f : Leg r rows C a b) :
      History r rows C s b

namespace History

def affine : {b : ℝ} → History r rows C s b → AffineRows.Flights r.profile s b
  | _, .single f => .single f.affine
  | _, .snoc prev f => .snoc prev.affine f.affine

variable (fs : History r rows C s b)

include fs in
theorem lt : s < b := by
  induction fs with
  | single f => exact f.lt
  | snoc _ f ih => exact ih.trans f.lt

include fs in
theorem driftPrefix (ht : t ∈ Icc s b) (stop : t ≤ s+1) : Drift.Flights r rows s C t := by
  induction fs generalizing t with
  | single f =>
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]
      exact .nil
    · exact f.extend .nil ⟨h, ht.2⟩ stop
  | @snoc a b prev f ih =>
    rcases le_or_gt t a with h | h
    · exact ih ⟨ht.1,h⟩ stop
    · exact f.extend (ih ⟨prev.lt.le,le_rfl⟩ (h.le.trans stop)) ⟨h,ht.2⟩ stop

theorem drift (d : History r rows C s (s+1)) (ht : t ∈ Icc s (s+1)) :
    Drift.Flights r rows s C t := d.driftPrefix ht ht.2

/-- The full time-continuity data and every truncated entropy history
come from the same physical rows. Use `d.affine` for the actual data. -/
theorem both (d : History r rows C s (s+1)) :
    Nonempty (AffineRows.Flights r.profile s (s+1)) ∧
      ∀ t ∈ Icc s (s+1), Drift.Flights r rows s C t :=
  ⟨⟨d.affine⟩, fun _ ht => d.drift ht⟩

def append (left : History r rows C s a) :
    {b : ℝ} → History r rows C a b → History r rows C s b
  | _, .single f => .snoc left f
  | _, .snoc prev f => .snoc (left.append prev) f

/-- Subdivide at a finite set of times. Cuts outside the open interval
are harmless. This can also concatenate histories from separate events. -/
theorem ofCuts {cuts : Set ℝ} (fin : cuts.Finite) (hab : a < b)
    (piece : ∀ l v, a ≤ l → l < v → v ≤ b → (∀ t ∈ Ioo l v, t ∉ cuts) →
      Nonempty (History r rows C l v)) : Nonempty (History r rows C a b) := by
  induction cuts, fin using Set.Finite.induction_on generalizing a b with
  | empty => exact piece a b le_rfl hab le_rfl fun _ _ => notMem_empty _
  | @insert x cuts _ _ ih =>
    have sub : ∀ l v, a ≤ l → l < v → v ≤ b → x ∉ Ioo l v →
        Nonempty (History r rows C l v) := by
      intro l v hl hlv hv hx
      apply ih hlv
      intro i j hi hij hj clear
      refine piece i j (hl.trans hi) hij (hj.trans hv) ?_
      intro t ht hit
      rcases mem_insert_iff.mp hit with rfl | h
      · exact hx (Ioo_subset_Ioo hi hj ht)
      · exact clear t ht h
    by_cases h : x ∈ Ioo a b
    · obtain ⟨f⟩ := sub a x le_rfl h.1 h.2.le (by simp)
      obtain ⟨g⟩ := sub x b h.1.le h.2 le_rfl (by simp)
      exact ⟨f.append g⟩
    · exact sub a b le_rfl hab le_rfl h

end History

/-! Splitting a longer affine flight at seam passages. An integer offset
records the change from the original lift to each interior row. -/

/-- Only moving fronts require cuts. In particular a stationary contact
on the seam introduces no cut. -/
def seams (p : Row) (τ a b : ℝ) : Set ℝ :=
  {t ∈ Icc a b | ∃ i, (p.front i).speed ≠ 0 ∧
    ∃ k : ℤ, Drift.position (p.front i) (t-τ) = k}

theorem seams_finite (p : Row) (τ a b : ℝ) : (seams p τ a b).Finite := by
  let times (i : Fin p.m) := {t ∈ Icc a b | (p.front i).speed ≠ 0 ∧
    ∃ k : ℤ, Drift.position (p.front i) (t-τ) = k}
  have fin (i : Fin p.m) : (times i).Finite := by
    let y := fun t => Drift.position (p.front i) (t-τ)
    have hc : Continuous y := by unfold y Drift.position; fun_prop
    have h := isCompact_Icc.image (s := Icc a b) hc
    obtain ⟨l,hl⟩ := h.bddBelow
    obtain ⟨v,hv⟩ := h.bddAbove
    apply ((Set.finite_Icc ⌈l⌉ ⌊v⌋).image (fun k : ℤ =>
      ((k : ℝ) - periodLift ((p.front i).x : Circle)) / (p.front i).speed + τ)).subset
    rintro t ⟨ht,ne,k,hk⟩
    refine ⟨k,⟨Int.ceil_le.mpr ?_,Int.le_floor.mpr ?_⟩,?_⟩
    · rw [← hk]
      exact hl (mem_image_of_mem y ht)
    · rw [← hk]
      exact hv (mem_image_of_mem y ht)
    · dsimp only
      rw [← hk, Drift.position, add_sub_cancel_left, mul_div_cancel_right₀ _ ne,
        sub_add_cancel]
  refine (Set.finite_iUnion fin).subset ?_
  rintro t ⟨ht,i,hi⟩
  exact mem_iUnion.mpr ⟨i,ht,hi⟩

/-- Matching the interior row after any number of turns around the circle. -/
structure Translate (p q : Row) (h : ℝ) where
  index : Fin p.m ≃ Fin q.m
  offset : Fin p.m → ℤ
  pos : ∀ i, periodLift ((q.front (index i)).x : Circle) =
    Drift.position (p.front i) h + offset i
  speed : ∀ i, (q.front (index i)).speed = (p.front i).speed
  left : ∀ i, (q.front (index i)).left = (p.front i).left
  right : ∀ i, (q.front (index i)).right = (p.front i).right

namespace Translate
variable {l v : ℝ} (e : Translate p q (u-τ))

theorem position (t : ℝ) (i : Fin p.m) :
    Drift.position (q.front (e.index i)) (t-u) =
      Drift.position (p.front i) (t-τ) + e.offset i := by
  unfold Drift.position
  rw [e.pos, e.speed]
  unfold Drift.position
  ring

include e in
theorem interior (hu : u ∈ Ioo l v) (hl : a ≤ l) (hv : v ≤ b)
    (clear : ∀ t ∈ Ioo l v, t ∉ seams p τ a b)
    (t : ℝ) (ht : t ∈ Ioo l v) (j : Fin q.m) :
    Drift.position (q.front j) (t-u) ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨i,rfl⟩ := e.index.surjective j
  let y := fun z => Drift.position (q.front (e.index i)) (z-u)
  have hc : Continuous y := by unfold y Drift.position; fun_prop
  have hy : y u ∈ Ioc (0 : ℝ) 1 := by
    simpa [y, Drift.position] using periodLift_mem ((q.front (e.index i)).x : Circle)
  by_cases h : (p.front i).speed = 0
  · simpa [y, Drift.position, e.speed, h] using hy
  have avoid (k : ℤ) : (k : ℝ) ∉ y '' Ioo l v := by
    rintro ⟨z,hz,he⟩
    apply clear z hz
    refine ⟨⟨hl.trans hz.1.le,hz.2.le.trans hv⟩,i,h,k - e.offset i,?_⟩
    rw [Int.cast_sub, ← he]
    exact (eq_sub_iff_add_eq.mpr (e.position z i).symm)
  change y t ∈ Ioc (0 : ℝ) 1
  constructor
  · by_contra! hle
    exact avoid 0 (isPreconnected_Ioo.intermediate_value ht hu hc.continuousOn
      (by rw [Int.cast_zero]; exact ⟨hle,hy.1.le⟩))
  · by_contra! hlt
    exact avoid 1 (isPreconnected_Ioo.intermediate_value hu ht hc.continuousOn
      (by rw [Int.cast_one]; exact ⟨hy.2,hlt.le⟩))

include e in
theorem inside (hu : u ∈ Ioo l v) (hl : a ≤ l) (hv : v ≤ b)
    (clear : ∀ t ∈ Ioo l v, t ∉ seams p τ a b)
    (t : ℝ) (ht : t ∈ Icc l v) (j : Fin q.m) :
    Drift.position (q.front j) (t-u) ∈ Icc (0 : ℝ) 1 := by
  have hm : MapsTo (fun z => Drift.position (q.front j) (z-u)) (Ioo l v) (Icc (0 : ℝ) 1) :=
    fun z hz => Ioc_subset_Icc_self (e.interior hu hl hv clear z hz j)
  apply hm.closure_left (by unfold Drift.position; fun_prop) isClosed_Icc
  rwa [closure_Ioo (hu.1.trans hu.2).ne]

/-- Two representatives of the same flight give a genuine match when
the extrapolated positions are already in the fundamental period. -/
def matchOfMem {q' : Row} (f : Translate p q' (t-τ))
    (mem : ∀ j, Drift.position (q.front j) (t-u) ∈ Ioc (0 : ℝ) 1) :
    Match q q' (t-u) where
  index := e.index.symm.trans f.index
  pos j := by
    obtain ⟨i,rfl⟩ := e.index.surjective j
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [← Crossings.saw_on_unit (periodLift_mem ((q'.front (f.index i)).x : Circle)),
      ← Crossings.saw_on_unit (mem (e.index i)), f.pos, e.position,
      Crossings.saw_add_int, Crossings.saw_add_int]
  speed j := by
    obtain ⟨i,rfl⟩ := e.index.surjective j
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, f.speed, e.speed]
  left j := by
    obtain ⟨i,rfl⟩ := e.index.surjective j
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, f.left, e.left]
  right j := by
    obtain ⟨i,rfl⟩ := e.index.surjective j
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, f.right, e.right]

end Translate

/-- The spatial trace on an uncut flight. The level counts all translates
of each jump relative to the lift at the original representative time. -/
def LiftTrace (U : Profile) (c : State) (p : Row) (h : ℝ) : Prop :=
  ∀ g : State → ℝ, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
    g (U x) = g c + ∑ i, AffineRows.level (Drift.position (p.front i) h) x *
      (g (p.front i).right - g (p.front i).left)

namespace Translate
variable (e : Translate p q (u-τ))

/-- An integer change of lift contributes a spatially constant term.
The same term works at every time of this subflight. -/
private theorem shift (hU : LiftTrace U c p (t-τ))
    (inside : ∀ j, Drift.position (q.front j) (t-u) ∈ Icc (0 : ℝ) 1) (g : State → ℝ) :
    ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), g (U x) =
      (g c + ∑ i, (e.offset i : ℝ) * (g (p.front i).right - g (p.front i).left)) +
      ∑ j, if Drift.position (q.front j) (t-u) ≤ x then
        g (q.front j).right - g (q.front j).left else 0 := by
  have h := hU g
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h ⊢
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with x hx hx'
  rw [hx, add_assoc, ← Equiv.sum_comp e.index (fun j =>
    if Drift.position (q.front j) (t-u) ≤ x then
      g (q.front j).right - g (q.front j).left else 0), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have level : AffineRows.level (Drift.position (p.front i) (t-τ)) x =
      (e.offset i : ℝ) + AffineRows.level (Drift.position (q.front (e.index i)) (t-u)) x := by
    have eq : x - Drift.position (p.front i) (t-τ) =
        x - Drift.position (q.front (e.index i)) (t-u) + e.offset i := by
      rw [e.position]
      ring
    rw [AffineRows.level, eq, Int.floor_add_intCast, Int.cast_add, AffineRows.level]
    ring
  rw [level, AffineRows.level_eq_step (inside _) hx', e.left, e.right, add_mul]
  split <;> simp

include e in
/-- Read the new constant from the physical row at u. This avoids any
convention for the state at the seam at either endpoint of the leg. -/
theorem trace {V : Profile} {d : State} (atMid : LiftTrace V c p (u-τ))
    (regular : Trace V d q 0) (hU : LiftTrace U c p (t-τ))
    (inside : ∀ j, Drift.position (q.front j) (t-u) ∈ Icc (0 : ℝ) 1) :
    Trace U d q (t-u) := by
  intro g
  have mid := e.shift atMid (fun j => by
    simpa [Drift.position] using Ioc_subset_Icc_self (periodLift_mem ((q.front j).x : Circle))) g
  rw [sub_self] at mid
  obtain ⟨_,_,he,hr⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simp : volume (Ioc (0 : ℝ) 1) ≠ 0) (mid.and (regular g))
  rw [← add_right_cancel (he.symm.trans hr)]
  exact e.shift hU inside g

end Translate

/-- Cut a whole affine flight at all moving seam passages. The input
consists of one lifted spatial trace, matching of interior rows up to
integer translation and their ordinary zero-offset traces (available
from `Trace.of_represents`). No trace of an event row is extrapolated. -/
theorem History.splitSeams (mid : τ ∈ Ioo a b)
    (speed : ∀ i, |((rows τ).front i).speed| ≤ C)
    (travel : ∀ t ∈ Icc a b, LiftTrace (r.profile t) c (rows τ) (t-τ))
    (same : ∀ u ∈ Ioo a b, Nonempty (Translate (rows τ) (rows u) (u-τ)))
    (regular : ∀ u ∈ Ioo a b, Trace (r.profile u) (r.profile u 0) (rows u) 0) :
    Nonempty (History r rows C a b) := by
  apply History.ofCuts (seams_finite (rows τ) τ a b) (mid.1.trans mid.2)
  intro l v hl hlv hv clear
  obtain ⟨u,h₁,h₂⟩ := exists_between hlv
  have hu : u ∈ Ioo l v := ⟨h₁,h₂⟩
  have hu' := Ioo_subset_Ioo hl hv hu
  obtain ⟨e⟩ := same u hu'
  refine ⟨.single ⟨u,hu,r.profile u 0,?_,e.inside hu hl hv clear,?_,?_⟩⟩
  · intro j
    obtain ⟨i,rfl⟩ := e.index.surjective j
    rw [e.speed]
    exact speed i
  · intro t ht
    exact e.trace (travel u (Ioo_subset_Icc_self hu')) (regular u hu')
      (travel t (Icc_subset_Icc hl hv ht)) (e.inside hu hl hv clear t ht)
  · intro t ht
    obtain ⟨w,hw,hw'⟩ := exists_between ht.1
    have hwv : w ∈ Ioo l v := ⟨hw,hw'.trans (ht.2.trans_lt h₂)⟩
    obtain ⟨f⟩ := same w (Ioo_subset_Ioo hl hv hwv)
    exact ⟨w,⟨hw,hw'⟩,⟨e.matchOfMem f (e.interior hu hl hv clear w hwv)⟩⟩

end FlightHistory
end PeriodicEuler
end
end
