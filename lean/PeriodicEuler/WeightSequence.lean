-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortActual
public import PeriodicEuler.ShiftLaunch
public import PeriodicEuler.SoundChoice

@[expose] public section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PeriodicEuler
open Localize JointChoice
open Sound.SliceLink (project)
open RunInput (view)
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k r y : ℝ}

namespace SoundChoice

/-- Choose the common upper bound on the line radius before choosing the
line solver. The square-root chart in `choose` depends only on the gas. -/
def weightRadius (m : GasSolver G base) : ℝ :=
  min m.frozenBox.radius
    (m.estimates.regular base (mem_closedBall_self m.positive.le)).exists_sqrtChart.some.δ

theorem weightRadius_pos (m : GasSolver G base) : 0 < weightRadius m :=
  lt_min m.frozenBox.positive
    (m.estimates.regular base (mem_closedBall_self m.positive.le)).exists_sqrtChart.some.small_pos

theorem choose_weightRadius (m : GasSolver G base) (line : LineTheory G base)
    (hr : 0 < r) (le : r ≤ weightRadius m) :
    r ≤ min m.frozenBox.radius (choose m (line.fans r hr)).boost.chart.δ := le

variable {D : LineSolver G base} {models : LineModels D} (q : SoundChoice m models)

/-- Both orientations, every mesh and the exact solution use this one ball. -/
def weightRegion : Set State := closedBall base (min m.frozenBox.radius q.chart.δ)

def weightH : ℝ := q.chart.cMax * m.frozenBox.K

theorem weightH_nonneg : 0 ≤ q.weightH :=
  mul_nonneg q.chart.max_pos.le m.frozenBox.hK

theorem weightRegion_lip : ∀ x ∈ q.weightRegion, ∀ z ∈ q.weightRegion,
    |q.weight x - q.weight z| ≤ q.weightH * dist x z :=
  q.weight_lip (min_le_left _ _) (min_le_right _ _)

theorem scale_le_weightRadius : q.scale.R ≤ min m.frozenBox.radius q.chart.δ :=
  le_min ((q.region.trans (min_le_left _ _)).trans (min_le_right _ _))
    ((q.region.trans (min_le_right _ _)).trans (q.chart.subflightBox m).inside)

theorem scale_weightRegion : closedBall base q.scale.R ⊆ q.weightRegion :=
  closedBall_subset_closedBall q.scale_le_weightRadius

end SoundChoice

namespace UnitRuns.Full

variable (a : Full s U t b k)

/-- Retain the chosen drivers when passing to the signed subsequence.
In particular the run and row projections of the input reduce to `a.run`
and `a.rows` at every original index. -/
def asShiftLaunch (ready : ShiftReady s U t r) (formula : Sound.Formula L.toLineSolver) :
    ShiftLaunch s U t b k r :=
  ⟨ready, formula, a.mesh, a.coeff, fun n => (a.fine n).mesh, a.unit⟩

theorem profile_mem_scale (n : ℕ) (hy : y ∈ Icc t (t+1)) (x : ℝ) :
    (a.run n).profile y x ∈ closedBall base s.scale.R := by
  obtain ⟨p, _, _, region, _⟩ := a.path n
  have mem := (p.data y hy).inside (p.periodic y hy) (p.anchor y hy) x
  rwa [region] at mem

theorem weight_mem (n : ℕ) (hy : y ∈ Icc t (t+1)) (x : ℝ) :
    (a.run n).profile y x ∈ s.weightRegion :=
  s.scale_weightRegion (a.profile_mem_scale n hy x)

private theorem endpoint_mem (hy : y ∈ Icc t (t+1)) {v : ℝ} (hv : v ∈ ({t,y} : Set ℝ)) :
    v ∈ Icc t (t+1) := by
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · exact left_mem_Icc.mpr (lt_add_one _).le
  · exact hy

theorem weight_inBox (hy : y ∈ Icc t (t+1)) (hr : r ≤ min m.frozenBox.radius s.chart.δ)
    (states : ∀ v ∈ Icc t (t+1), ∀ x, U v x ∈ closedBall base r) :
    ∀ v ∈ ({t,y} : Set ℝ), ∀ x, U v x ∈ s.weightRegion :=
  fun v hv x => closedBall_subset_closedBall hr (states v (endpoint_mem hy hv) x)

theorem weight_approx (hy : y ∈ Icc t (t+1)) :
    ∀ v ∈ ({t,y} : Set ℝ), ∀ᶠ n in atTop, ∀ x, (a.run n).profile v x ∈ s.weightRegion :=
  fun _ hv => Eventually.of_forall fun n => a.weight_mem n (endpoint_mem hy hv)

/-- The physical weight of an unmodified run on the covering line. -/
def runWeight (w : Bool) (n : ℕ) (v : ℝ) := view s.weight w ((a.run n).profile v)

theorem runWeight_bounds (w : Bool) (n : ℕ) (hy : y ∈ Icc t (t+1)) (x : ℝ) :
    1 ≤ a.runWeight w n y x ∧ a.runWeight w n y x ≤ s.coeff.W :=
  s.weight_bounds (closedBall_subset_closedBall (min_le_right _ _)
    (a.weight_mem n hy (if w then x else -x)))

variable {F : RiemannSolver} {A K : ℝ → ℝ} {c : ℝ}
    {d : RunInput L.toLineSolver F U A K t b k c}

include a in
/-- Even when the original line radius exceeds the width chart, the
exact trace lies in the closed run ball. Convergence in measure gives
this almost everywhere, then right continuity gives it at every cut. -/
theorem exact_mem_scale (d : RunInput L.toLineSolver F U A K t b k c)
    (hy : y ∈ Icc t (t+1)) (x : ℝ) : U y x ∈ closedBall base s.scale.R := by
  have bv := (d.exactSlice y hy).profile.bv
  obtain ⟨σ, _, conv⟩ := (a.seq.convergence d.formula d.nonneg d.small d.patch hy).exists_seq_tendsto_ae
  have line := ae_tendsto_of_periodic_Icc (F := fun n => a.seq.V (σ n) y)
    (Eventually.of_forall fun n => a.seq.periodic hy (σ n)) bv.1 conv
  have inside : ∀ᵐ u : ℝ, U y u ∈ closedBall base s.scale.R := by
    filter_upwards [line] with u hu
    exact isClosed_closedBall.mem_of_tendsto hu
      (Eventually.of_forall fun n => a.profile_mem_scale (σ n) hy u)
  apply mem_closedBall.mpr
  apply le_of_tendsto_of_frequently
    (((bv.2.1 x).mono Ioi_subset_Ici_self).tendsto.dist tendsto_const_nhds)
  rw [(nhdsGT_basis x).frequently_iff]
  intro z hz
  obtain ⟨u, hu, mem⟩ := exists_good_time hz inside
  exact ⟨u, hu, mem_closedBall.mp mem⟩

/-! Index the very same frames by distinct positive real tolerances. -/

private theorem error_bdd (n : ℕ) : BddAbove (error m a.mesh '' Ici n) := by
  refine ⟨b^2/2, ?_⟩
  rintro _ ⟨j, _, rfl⟩
  exact (a.fine j).accuracy

private theorem error_le_tail (n : ℕ) :
    error m a.mesh n ≤ sSup (error m a.mesh '' Ici n) :=
  le_csSup (a.error_bdd n) (mem_image_of_mem _ self_mem_Ici)

/-- A tail supremum handles arbitrary fluctuations of the mesh. The
strictly decreasing summand separates equal errors without thinning. -/
def tolerance (n : ℕ) : ℝ :=
  sSup (error m a.mesh '' Ici n) + FiniteStrips.accuracyAt n

theorem error_lt_tolerance (n : ℕ) : error m a.mesh n < a.tolerance n :=
  (a.error_le_tail n).trans_lt (lt_add_of_pos_right _
    (FiniteStrips.accuracy_filter.1 _ (mem_range_self n)))

theorem mesh_lt_tolerance (n : ℕ) : a.mesh.η n < a.tolerance n :=
  (envelope a.mesh n).2.1.trans_lt (a.error_lt_tolerance n)

theorem tolerance_pos (n : ℕ) : 0 < a.tolerance n :=
  (a.mesh.grid n).grid.positive.trans (a.mesh_lt_tolerance n)

theorem tolerance_anti : StrictAnti a.tolerance := by
  intro i j hij
  have le : sSup (error m a.mesh '' Ici j) ≤ sSup (error m a.mesh '' Ici i) := by
    refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨n, hn, rfl⟩
    exact le_csSup (a.error_bdd i) (mem_image_of_mem _ (hij.le.trans hn))
  apply add_lt_add_of_le_of_lt le
  exact one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_left (Nat.cast_lt.mpr hij) _)

theorem tolerance_vanish : Tendsto a.tolerance atTop (𝓝 0) := by
  have tail : Tendsto (fun n => sSup (error m a.mesh '' Ici n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    obtain ⟨N, small⟩ := eventually_atTop.1
      ((vanish a.mesh).eventually_lt_const (half_pos hδ))
    filter_upwards [eventually_ge_atTop N] with n hn
    have pos := (a.mesh.grid n).grid.positive.le.trans
      ((envelope a.mesh n).2.1.trans (a.error_le_tail n))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg pos]
    apply lt_of_le_of_lt _ (half_lt_self hδ)
    refine csSup_le (nonempty_Ici.image _) ?_
    rintro _ ⟨j, hj, rfl⟩
    exact (small j (hn.trans hj)).le
  have step : Tendsto FiniteStrips.accuracyAt atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have lim := tail.add step
  rw [add_zero] at lim
  exact lim

/-- This can be applied to the signed selection itself or to its
composition with any further strictly increasing choice. -/
theorem tolerances {σ : ℕ → ℕ} (inc : StrictMono σ) :
    Tendsto σ atTop atTop ∧ Function.Injective (a.tolerance ∘ σ) ∧
    (∀ n, 0 < (a.tolerance ∘ σ) n) ∧ Tendsto (a.tolerance ∘ σ) atTop (𝓝 0) ∧
    ∀ n, a.mesh.η (σ n) < (a.tolerance ∘ σ) n :=
  ⟨inc.tendsto_atTop, a.tolerance_anti.injective.comp inc.injective,
    fun n => a.tolerance_pos (σ n), a.tolerance_vanish.comp inc.tendsto_atTop,
    fun n => a.mesh_lt_tolerance (σ n)⟩

/-- Relabelling a run by the inverse on the mesh also preserves the
cofinal filter as the real tolerance goes to zero. -/
theorem tolerance_cofinal {σ : ℕ → ℕ} (inc : StrictMono σ) :
    Tendsto (Function.invFun (a.tolerance ∘ σ)) (𝓝[range (a.tolerance ∘ σ)] 0) atTop := by
  obtain ⟨_, inj, pos, _, _⟩ := a.tolerances inc
  refine tendsto_atTop.2 fun N => ArcTransfer.eventually_mesh
    (P := fun e => N ≤ Function.invFun (a.tolerance ∘ σ) e) (Subset.refl _) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact pos n
  filter_upwards [eventually_ge_atTop N] with n hn
  rwa [Function.leftInverse_invFun inj n]

/-! Terminal cuts for the two families and the entire countable drawing. -/

/-- Circle inequality at a row site excludes every integer lift, also
for the reflected family and for a front on the seam. -/
def offFronts (y : ℝ) (w : Bool) (x : ℝ) : Prop :=
  ∀ n, ∀ i : Fin (a.rows n y).m, project w x ≠ ((a.rows n y).front i).x

theorem offFronts_iff (y : ℝ) (w : Bool) (x : ℝ) :
    a.offFronts y w x ↔ ∀ n, ∀ i : Fin (a.rows n y).m, ∀ j : ℤ,
      x ≠ Width.Subflight.oriented w ((a.rows n y).front i).x + j := by
  constructor
  · intro h n i j eq
    exact h n i ((InitialBoundary.project_iff w _ x).mpr ⟨j, eq.symm⟩)
  intro h n i eq
  obtain ⟨j, hj⟩ := (InitialBoundary.project_iff w _ x).mp eq
  exact h n i j hj.symm

theorem offFronts_ae (y : ℝ) (w : Bool) : ∀ᵐ x : ℝ, a.offFronts y w x := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro i
  let z := ((a.rows n y).front i).x
  filter_upwards [(countable_range (fun j : ℤ => InitialBoundary.orient w z + j)).ae_notMem
    volume] with x hx
  exact fun eq => hx ((InitialBoundary.project_iff w z x).mp eq)

variable {hy : y ∈ Icc t (t+1)} (z : d.Selected y hy)

/-- One predicate for both families. Avoid all original rows before
asking for the selected indices, so further extractions preserve it. -/
def goodAt (x : ℝ) : Prop := ∀ w, z.goodAt w x ∧ a.offFronts y w x

theorem goodAt_ae : ∀ᵐ x : ℝ, a.goodAt z x :=
  ae_all_iff.mpr fun w => (z.all w).and (a.offFronts_ae y w)

theorem goodAt_lifts : ∀ᵐ x : ℝ, ∀ j : ℤ, a.goodAt z (x - j) :=
  ae_all_iff.mpr fun j =>
    (measurePreserving_sub_right volume (j : ℝ)).quasiMeasurePreserving.ae (a.goodAt_ae z)

/-- Tolerances for the actual selected rows. Use `id` for the second
index when all selected rows are retained. -/
def selectedTolerance (index : ℕ → ℕ) : ℕ → ℝ :=
  a.tolerance ∘ z.index ∘ index

theorem recover_index {index : ℕ → ℕ} (inc : StrictMono index) (n : ℕ) :
    Function.invFun (a.selectedTolerance z index) (a.selectedTolerance z index n) = n :=
  Function.leftInverse_invFun
    (a.tolerance_anti.injective.comp (z.increasing.comp inc).injective) n

/-- The actual selected profiles converge in the weighted interval
tests simultaneously over all short pieces. The second index need
only be cofinal for this estimate. -/
theorem selected_weight_close (runs : d.R = a.run) (w : Bool)
    {index : ℕ → ℕ} (cofinal : Tendsto index atTop atTop)
    {v : ℝ} (hv : v ∈ Icc t (t+1)) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ I : Decay.Piece, FiniteStrips.Short I →
      FiniteStrips.Close (a.runWeight w (z.index (index n)) v) (view s.weight w (U v)) I δ := by
  have bound : OneStep.Bounded d.R b k := by
    rw [runs]
    exact Eventually.of_forall fun n => (a.stages n).1
  have inside : ∀ x, U v x ∈ s.weightRegion := fun x =>
    s.scale_weightRegion (a.exact_mem_scale d hv x)
  have approx : ∀ᶠ n in atTop, ∀ x, (d.R n).profile v x ∈ s.weightRegion := by
    rw [runs]
    exact Eventually.of_forall fun n => a.weight_mem n hv
  have h := d.weights bound hv s.weightH_nonneg s.weightRegion_lip inside approx w δ hd
  rw [runs] at h
  exact (z.increasing.tendsto_atTop.comp cofinal).eventually h

/-- Assemble the sequence once the global tracking functions agree
with the physical readings on this pair. For `asShiftLaunch` the first
three identifications are all `rfl`. Passing the frame and its sampling
witness through unchanged keeps their plan and sample index available
to the window construction. -/
def weightSequence (runs : d.R = a.run) (rows : d.row = a.rows) (cost : d.C = s.scale.C)
    (w : Bool) (T : Sound.Tracking)
    (index : ℕ → ℕ) (cofinal : Tendsto index atTop atTop)
    (covers : T.mesh t y = range (a.selectedTolerance z index))
    (frame : ∀ n, Sound.Frame s.coeff b k (T.pair s.coeff b k t y) 0
      (a.selectedTolerance z index n) (T.run t y (a.selectedTolerance z index n)))
    (sample : ∀ n, Sound.Frame.Start F (U t) w (T.pair s.coeff b k t y) 0
      (a.selectedTolerance z index n) (T.run t y (a.selectedTolerance z index n)))
    (initial : ∀ᵐ x : ℝ, T.initial t x)
    {accepted : ℝ → Prop} (ends : T.good t y = accepted)
    (full : ∀ᵐ x : ℝ, accepted x) (sub : ∀ x, accepted x → a.goodAt z x)
    (exact : ∀ I, T.exact y I =
      ArcTransfer.exactWaves (d.exactSlice y hy) w I)
    (read : ∀ I, FiniteStrips.Short I → FiniteStrips.Ends accepted I → ∀ᶠ n in atTop,
      (T.run t y (a.selectedTolerance z index n)).waves I y =
        ArcTransfer.rowWaves (a.rows (z.index (index n)) y) w I)
    (solution : ∀ v ∈ Icc t y, ∀ x, T.weight v x = Real.sqrt
      (s.chart.cMax / G.soundSpeed (U v (Width.Subflight.oriented w x))))
    (physical : ∀ n, ∀ v ∈ Icc t y, ∀ x,
      (T.run t y (a.selectedTolerance z index n)).weight v x = Real.sqrt
        (s.chart.cMax / G.soundSpeed
          ((a.run (z.index (index n))).profile v (Width.Subflight.oriented w x)))) :
    Sound.Sequence s.coeff T w z := by
  have atEnd (v : ℝ) (hv : v ∈ ({t,y} : Set ℝ)) : v ∈ Icc t y := by
    rcases hv with (rfl | hv)
    · exact left_mem_Icc.mpr hy.1
    rw [mem_singleton_iff.mp hv]
    exact right_mem_Icc.mpr hy.1
  exact {
    ε := a.selectedTolerance z index
    index := index
    cofinal := cofinal
    covers := covers
    pos := fun n => a.tolerance_pos (z.index (index n))
    vanish := a.tolerance_vanish.comp (z.increasing.tendsto_atTop.comp cofinal)
    frame := frame
    sample := sample
    initial := initial
    full := by rw [ends]; exact full
    ends := by rw [ends]; exact fun x hx => (sub x hx w).1
    exact := exact
    read := by rw [ends, rows]; exact read
    coeff := by rw [cost]; exact s.terminal
    region := s.weightRegion
    ω := s.weight
    H := s.weightH
    nonneg := s.weightH_nonneg
    lip := s.weightRegion_lip
    inBox := weight_inBox hy s.scale_le_weightRadius
      (fun _ hv => a.exact_mem_scale d hv)
    approx := by rw [runs]; exact a.weight_approx hy
    weight := fun v hv => funext (solution v (atEnd v hv))
    value := by
      rw [runs]
      exact fun v hv => Eventually.of_forall fun n => funext (physical n v (atEnd v hv))
  }

end UnitRuns.Full
end PeriodicEuler
end
end
