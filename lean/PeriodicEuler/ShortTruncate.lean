-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LiveTransit

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
open PrefixLink.CrossingGeometry Family Crossings
open PassageCap (span)
set_option autoImplicit false

/-! A prefix of physical replacements for a short strip. Only the path row
at the new terminal stage needs extra time. Keep the original flight through
its closed arrival cut, then continue each sound at the signed speed cap. -/

namespace PrefixLink.CrossingGeometry.Diagram

/-- Continue a track from its position at time T, retaining its signed strength. -/
def extendTrack (T w : ℝ) (f : Track) : Track where
  x t := f.x (min t T) + w * (t - min t T)
  σ := f.σ

variable {T w t lo hi a b : ℝ} {f : Track}

@[simp] theorem extendTrack_σ : (extendTrack T w f).σ = f.σ := rfl

theorem extendTrack_before (ht : t ≤ T) : (extendTrack T w f).x t = f.x t := by
  simp [extendTrack, min_eq_left ht]

theorem extendTrack_after (ht : T ≤ t) :
    (extendTrack T w f).x t = f.x T + w * (t - T) := by
  simp only [extendTrack, min_eq_right ht]

/-- Split a secant into its part in the old flight and its part in the
affine continuation. The old speed interval may be widened. -/
theorem Moves.extend_affine {S : ℝ} (h : Moves lo hi T f) (hT : 0 ≤ T)
    (ha : a ≤ lo) (hb : hi ≤ b) (hw : w ∈ Icc a b) :
    Moves a b S (extendTrack T w f) := by
  have clip : Continuous (fun r : ℝ => min r T) := continuous_id.min continuous_const
  constructor
  · have hc : ContinuousOn (fun r => f.x (min r T)) (Icc 0 S) :=
      h.continuous.comp clip.continuousOn (fun _ hr => ⟨le_min hr.1 hT, min_le_right _ _⟩)
    have hw' : Continuous (fun r : ℝ => w * (r - min r T)) :=
      continuous_const.mul (continuous_id.sub clip)
    exact hc.add hw'.continuousOn
  intro s t hs hst _
  have hm : min s T ≤ min t T := min_le_min hst.le le_rfl
  have old : lo * (min t T - min s T) ≤ f.x (min t T) - f.x (min s T) ∧
      f.x (min t T) - f.x (min s T) ≤ hi * (min t T - min s T) := by
    rcases hm.eq_or_lt with eq | lt
    · simp [eq]
    exact h.speed _ _ (le_min hs hT) lt (min_le_right _ _)
  have rest : 0 ≤ (t - min t T) - (s - min s T) := by
    rcases le_total s T with h | h
    · rw [min_eq_left h, sub_self, sub_zero]
      exact sub_nonneg.mpr (min_le_left _ _)
    rw [min_eq_right h, min_eq_right (h.trans hst.le)]
    exact sub_nonneg.mpr (sub_le_sub hst.le le_rfl)
  have split : t - s = (min t T - min s T) + ((t - min t T) - (s - min s T)) := by ring
  simp only [extendTrack]
  rw [add_sub_add_comm, ← mul_sub, split, mul_add a, mul_add b]
  exact ⟨add_le_add ((mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hm)).trans old.1)
      (mul_le_mul_of_nonneg_right hw.1 rest),
    add_le_add (old.2.trans (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hm)))
      (mul_le_mul_of_nonneg_right hw.2 rest)⟩

def tailSpeed (C : ℝ) : Family → ℝ
  | fast => C
  | contact => 0
  | slow => -C

/-- Keep j of the n replacements. The original terminal row is untouched
when j = n. The time, site, stages and all solver data are unchanged. -/
def truncate (d : Diagram) (n j : ℕ) (C : ℝ) : Diagram :=
  { d with paths := fun i p =>
      if i = j ∧ j < n then (d.paths i p).map (extendTrack (d.dt i) (tailSpeed C p))
      else d.paths i p }

variable {d : Diagram} {n j i : ℕ} {C : ℝ}

@[simp] theorem truncate_self (d : Diagram) (n : ℕ) (C : ℝ) :
    d.truncate n n C = d := by simp [truncate]

@[simp] theorem truncate_time : (d.truncate n j C).time = d.time := rfl
@[simp] theorem truncate_dt : (d.truncate n j C).dt = d.dt := rfl
@[simp] theorem truncate_site : (d.truncate n j C).site = d.site := rfl
@[simp] theorem truncate_stage : (d.truncate n j C).stage = d.stage := rfl
@[simp] theorem truncate_event : (d.truncate n j C).event = d.event := rfl
@[simp] theorem truncate_primaryFast : (d.truncate n j C).primaryFast = d.primaryFast := rfl
@[simp] theorem truncate_primary : (d.truncate n j C).primary = d.primary := rfl
@[simp] theorem truncate_secondary : (d.truncate n j C).secondary = d.secondary := rfl
@[simp] theorem truncate_history : (d.truncate n j C).history = d.history := rfl

theorem truncate_paths (hi : i ≠ j) : (d.truncate n j C).paths i = d.paths i := by
  funext p
  simp [truncate, hi]

theorem truncate_terminal (hj : j < n) (p : Family) :
    (d.truncate n j C).paths j p =
      (d.paths j p).map (extendTrack (d.dt j) (tailSpeed C p)) := by
  simp [truncate, hj]

theorem truncate_σ (i : ℕ) (p : Family) :
    ((d.truncate n j C).paths i p).map Track.σ = (d.paths i p).map Track.σ := by
  simp only [truncate]
  split
  · simp only [List.map_map, Function.comp_def, extendTrack_σ]
  rfl

/-- Exact list equality on the original closed flight, including lifts,
order, multiplicities, and all three families. -/
theorem truncate_snapshot_dt (p : Family) (ht : t ≤ d.dt i) :
    ((d.truncate n j C).paths i p).map (snapshot t) = (d.paths i p).map (snapshot t) := by
  simp only [truncate]
  split
  · rw [List.map_map]
    apply List.map_congr_left
    intro g _
    simp only [Function.comp_apply, snapshot, extendTrack_before ht, extendTrack_σ]
  rfl

theorem truncate_snapshot (p : Family) (ht : t ≤ span d n i) :
    ((d.truncate n j C).paths i p).map (snapshot t) = (d.paths i p).map (snapshot t) := by
  by_cases hi : i = n
  · subst i
    simp [truncate, show ¬ (n = j ∧ j < n) from fun h => h.2.ne h.1.symm]
  rw [PassageCap.span, ite_eq_right hi] at ht
  exact truncate_snapshot_dt p ht

/-- In global coordinates every observation up to the next original event
is unchanged. No bound on the observation time is needed if j = n. -/
theorem truncate_snapshot_time {s r : ℝ} (p : Family)
    (hr : j < n → r ≤ s + d.time (j+1)) :
    ((d.truncate n j C).paths i p).map (snapshot (r - (s + d.time i))) =
      (d.paths i p).map (snapshot (r - (s + d.time i))) := by
  by_cases h : i = j ∧ j < n
  · obtain ⟨heq, hj⟩ := h
    subst i
    apply truncate_snapshot_dt
    rw [dt]
    linarith only [hr hj]
  simp [truncate, h]

/-- The upper time bound for a physical observation still fits the
shortened diagram, including the new terminal row. -/
theorem truncate_span_le (layout : d.Layout n) (hi : i ≤ j) (hj : j ≤ n) :
    span d n i ≤ span (d.truncate n j C) j i := by
  rcases hi.eq_or_lt with rfl | hi
  · conv_rhs => rw [PassageCap.span, ite_eq_left rfl, truncate_time]
    exact le_sub_iff_add_le'.mpr (PassageCap.clock layout hj).2.2
  simp only [PassageCap.span, ite_eq_right (hi.trans_le hj).ne, ite_eq_right hi.ne, truncate_dt,
    le_refl]

theorem truncate_start (layout : d.Layout n) (i : ℕ) (p : Family) :
    (d.truncate n j C).start i p = d.start i p := by
  by_cases hi : i ≤ n
  · exact truncate_snapshot p (PassageCap.clock layout hi).2.1
  simp [start, truncate, show ¬ (i = j ∧ j < n) from fun h => hi (h.1.le.trans h.2.le)]

@[simp] theorem truncate_finish (i : ℕ) (p : Family) :
    (d.truncate n j C).finish i p = d.finish i p :=
  truncate_snapshot_dt p le_rfl

@[simp] theorem truncate_change (i : ℕ) (p : Family) :
    (d.truncate n j C).change i p = d.change i p := by
  simp only [change, truncate_site, truncate_finish, truncate_stage]

@[simp] theorem truncate_input (i : ℕ) (p : Family) :
    (d.truncate n j C).input i p = d.input i p := by
  rw [input, truncate_change, input]

@[simp] theorem truncate_output (i : ℕ) (p : Family) :
    (d.truncate n j C).output i p = d.output i p := rfl

theorem Layout.truncate (layout : d.Layout n) (hj : j ≤ n) (C : ℝ) :
    (d.truncate n j C).Layout j where
  zero := layout.zero
  forward i hi := layout.forward i (hi.trans_le hj)
  later h := layout.later (h.trans_le hj)
  horizon := (layout.time_le hj le_rfl).trans layout.horizon
  distinct i hi k hk := layout.distinct i (hi.trans_le hj) k (hk.trans_le hj)
  launch i hi p := by
    rw [truncate_start layout]
    exact layout.launch i (hi.trans_le hj) p
  unchanged i hi p := by
    rw [truncate_finish]
    exact layout.unchanged i (hi.trans_le hj) p

theorem Labels.truncate (lab : d.Labels i) (n j : ℕ) (C : ℝ) :
    (d.truncate n j C).Labels i where
  xy := by rw [truncate_input]; exact lab.xy
  z := by rw [truncate_input]; exact lab.z
  k := by rw [truncate_input]; exact lab.k
  u := lab.u
  v := lab.v
  l := lab.l

theorem Motion.truncate {v : ℝ} (move : d.Motion v C i) (hi : i < j) (n : ℕ) :
    (d.truncate n j C).Motion v C i where
  right := by rw [truncate_paths hi.ne]; exact move.right
  left := by rw [truncate_paths hi.ne]; exact move.left
  both := by rw [truncate_paths hi.ne]; exact move.both

/-- A contact stays at its arrival position on the added interval. By
the original endpoint condition this is also its departure position. -/
theorem truncate_contact (fixed : ContactRoster.Fixed d n) (hj : j < n)
    (hf : f ∈ (d.truncate n j C).paths j contact) (ht : d.dt j ≤ t) :
    f.x t = f.x 0 := by
  rw [truncate_terminal hj] at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  rw [extendTrack_after ht, tailSpeed, zero_mul, add_zero]
  rcases le_total 0 (d.dt j) with h | h
  · rw [extendTrack_before h, fixed j hj g hg]
  rw [extendTrack_after h, zero_mul, add_zero]

end PrefixLink.CrossingGeometry.Diagram

variable {d : Diagram} {n j i : ℕ} {A K v C : ℝ}

theorem StripProduct.Control.truncate (c : StripProduct.Control d n A K v C) (hj : j ≤ n) :
    StripProduct.Control (d.truncate n j C) j A K v C where
  layout := c.layout.truncate hj C
  labels i hi := (c.labels i (hi.trans_le hj)).truncate n j C
  motion i hi := (c.motion i (hi.trans_le hj)).truncate hi n
  caps i hi := c.caps i (hi.trans hj)
  solver i hi := c.solver i (hi.trans_le hj)
  positive := c.positive
  speed := c.speed
  one := c.one
  small := c.small

theorem ContactRoster.Fixed.truncate (fixed : ContactRoster.Fixed d n) (hj : j ≤ n) (C : ℝ) :
    ContactRoster.Fixed (d.truncate n j C) j := by
  intro i hi
  rw [Diagram.truncate_paths hi.ne]
  exact fixed i (hi.trans_le hj)

namespace PassageCap
open Diagram

/-- A simultaneous replacement has a singleton flight, so every speed
interval works there. This avoids a strict time gap at the cut. -/
private theorem Travel.speedsAt (tr : Travel d n C) (layout : d.Layout n) (hi : i < n) :
    ∃ u, 0 < u ∧ (∀ f ∈ d.paths i fast, Moves u C (d.dt i) f) ∧
      (∀ f ∈ d.paths i slow, Moves (-C) (-u) (d.dt i) f) := by
  rcases (sub_nonneg.mpr (layout.forward i hi) : 0 ≤ d.dt i).eq_or_lt with h | h
  · have vacuous (a b : ℝ) (f : Track) : Moves a b (d.dt i) f := by
      rw [dt, ← h]
      refine ⟨by rw [Icc_self]; apply continuousOn_singleton, ?_⟩
      intro s t hs hst ht
      exact ((hs.trans_lt hst).not_ge ht).elim
    exact ⟨1, zero_lt_one, fun f _ => vacuous _ _ f, fun f _ => vacuous _ _ f⟩
  have speed := tr.speed i hi.le
  rw [span, ite_eq_right hi.ne] at speed
  exact speed h

/-- The positive floor is clipped to C even when the original row was
empty. The full final span is covered by the constant-speed continuation. -/
theorem Travel.truncate (tr : Travel d n C) (layout : d.Layout n) (hC : 0 < C)
    (hj : j ≤ n) : Travel (d.truncate n j C) j C := by
  rcases hj.eq_or_lt with rfl | hj
  · rw [truncate_self]
    exact tr
  constructor
  · intro _ p _
    rw [truncate_start layout]
    exact (layout.launch j hj p).same
  intro i hi _
  rcases hi.eq_or_lt with rfl | hi
  · obtain ⟨u, hu, right, left⟩ := tr.speedsAt layout hj
    have hT : 0 ≤ d.dt i := sub_nonneg.mpr (layout.forward i hj)
    refine ⟨min u C, lt_min hu hC, ?_, ?_⟩
    · rw [truncate_terminal hj]
      intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact (right g hg).extend_affine hT (min_le_left _ _) le_rfl ⟨min_le_right _ _, le_rfl⟩
    rw [truncate_terminal hj]
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact (left g hg).extend_affine hT le_rfl (neg_le_neg (min_le_left _ _))
      ⟨le_rfl, neg_le_neg (min_le_right _ _)⟩
  rw [span, ite_eq_right hi.ne, truncate_dt, truncate_paths hi.ne]
  exact tr.speedsAt layout (hi.trans hj)

end PassageCap

/-- Package the three restricted certificates for the period field of a
strip frame. The flight bounds and all constants are inherited verbatim. -/
def Width.LiveTransit.Period.truncate {a : Width.FlightBounds}
    (q : Width.LiveTransit.Period a) (hj : j ≤ q.n) : Width.LiveTransit.Period a where
  diagram := q.diagram.truncate q.n j q.C
  n := j
  K := q.K
  u := q.u
  C := q.C
  control := q.control.truncate hj
  travel := q.travel.truncate q.control.layout (zero_lt_one.trans_le q.control.one) hj
  fixed := q.fixed.truncate hj q.C

end PeriodicEuler
end
end
