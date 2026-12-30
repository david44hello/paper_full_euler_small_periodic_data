-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PhysicalPath
public import PeriodicEuler.SpatialRun
public import PeriodicEuler.Ordinary

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
open Localize FrontConvergence

namespace FrontConvergence

variable {u v w : Profile} {G : Gas} {base : State} {L : LineSolver G base}
  {V : ℕ → Flow} {U : Flow} {s t θ : ℝ}

theorem gap_comm (u v : Profile) : gap 0 1 u v = gap 0 1 v u := by
  simp only [gap, dist_comm]

theorem gap_triangle (hu : PeriodBV u) (hv : PeriodBV v) (hw : PeriodBV w) :
    gap 0 1 u w ≤ gap 0 1 u v + gap 0 1 v w := by
  unfold gap
  have hl := dist_integrable hu hv 0 1
  have hr := dist_integrable hv hw 0 1
  rw [← intervalIntegral.integral_add hl hr]
  exact intervalIntegral.integral_mono_on zero_le_one (dist_integrable hu hw 0 1)
    (hl.add hr) fun _ _ => dist_triangle _ _ _

/-- A single path controls the two exact profiles up to its errors at
the endpoints. Its Lipschitz constant need not be uniform in the mesh. -/
theorem compare_times {W : Flow} {H a b : ℝ}
    (hu : PeriodBV u) (hv : PeriodBV v)
    (hs : PeriodBV (W s)) (ht : PeriodBV (W t)) (ha : a ≤ 0) (hb : 1 ≤ b)
    (lip : gap a b (W s) (W t) ≤ H) :
    gap 0 1 u v ≤ gap 0 1 (W s) u + H + gap 0 1 (W t) v := by
  have hh : gap 0 1 (W s) (W t) ≤ H :=
    (intervalIntegral.integral_mono_interval ha zero_le_one hb
      (ae_of_all _ fun _ => dist_nonneg) (dist_integrable hs ht a b)).trans lip
  exact (gap_triangle hu ht hv).trans (add_le_add_left
    ((gap_triangle hu hs ht).trans (add_le_add (gap_comm u _).le hh)) _)

/-- Uniform approximation by Lipschitz paths gives one-sided continuity
on the closed slab. Time is measured from s in the comparison paths. -/
theorem left_of_uniform {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b)
    (hu : ∀ r ∈ Icc (0:ℝ) 1, PeriodBV (U (s+r)))
    (paths : ∀ᶠ n in atTop, TimeLip (V n) a b ∧
      ∀ r ∈ Icc (0:ℝ) 1, PeriodBV (V n r))
    (conv : TendstoUniformlyOn (fun n r => gap 0 1 (V n r) (U (s+r))) (fun _ => 0)
      atTop (Icc (0:ℝ) 1)) (ht : t ∈ Ioc s (s+1)) :
    Tendsto (fun z => gap 0 1 (U z) (U t)) (𝓝[<] t) (𝓝 0) := by
  have hr : t-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.1.le, by linarith [ht.2]⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨n,⟨⟨H,_,hl⟩,hv⟩,err⟩ :=
    (paths.and (Metric.tendstoUniformlyOn_iff.mp conv (ε/3) he)).exists
  have approx (r : ℝ) (h : r ∈ Icc (0:ℝ) 1) : gap 0 1 (V n r) (U (s+r)) < ε/3 := by
    have hh := err r h
    rwa [dist_zero_left,Real.norm_of_nonneg (gap_nonneg zero_le_one _ _)] at hh
  have hlim : Tendsto (fun z => H * |z-s-(t-s)|) (𝓝[<] t) (𝓝 0) := by
    have hc : Continuous (fun z => H * |z-s-(t-s)|) := by fun_prop
    simpa using (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))
  filter_upwards [Ioo_mem_nhdsLT ht.1,hlim.eventually_lt_const he] with z hz hdist
  have hz' : z-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hz.1.le, by linarith [ht.2,hz.2]⟩
  rw [dist_zero_right,Real.norm_of_nonneg (gap_nonneg zero_le_one _ _)]
  have h := compare_times (hu _ hz') (hu _ hr) (hv _ hz') (hv _ hr) ha hb (hl _ hz' _ hr)
  have small := h.trans_lt (add_lt_add (add_lt_add (approx _ hz') hdist) (approx _ hr))
  rw [add_sub_cancel,add_sub_cancel] at small
  linarith

theorem entropy_left {z : ℝ} (hs : z < t)
    (h : ∀ r ∈ Icc z t, PeriodBV (U r))
    (lim : Tendsto (fun a => gap 0 1 (U a) (U t)) (𝓝[<] t) (𝓝 0)) :
    Tendsto (fun a => eLpNorm (field U entropy a - field U entropy t) 1
      (volume.restrict (Icc (0:ℝ) 1))) (𝓝[<] t) (𝓝 0) := by
  have tr := ENNReal.tendsto_ofReal lim
  rw [ENNReal.ofReal_zero] at tr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tr
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsLT hs] with r hr
  rw [← eLpNorm_eq_gap (h r (Ioo_subset_Icc_self hr)) (h t (right_mem_Icc.mpr hs.le))]
  have meas (y : ℝ) (hy : y ∈ Icc z t) :
      AEStronglyMeasurable (field U entropy y) (volume.restrict (Icc (0:ℝ) 1)) := by
    have hi : IntervalIntegrable (field U entropy y) volume 0 1 :=
      (h y hy).entropy_profile.2.2.intervalIntegrable
      (by rw [uIcc_of_le zero_le_one])
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hi).aestronglyMeasurable
  apply eLpNorm_mono ((meas _ (Ioo_subset_Icc_self hr)).sub (meas _ (right_mem_Icc.mpr hs.le)))
  intro x
  simp only [field, Pi.sub_apply, Prod.norm_def, Prod.snd_sub, entropy]
  exact (le_max_right _ _).trans (le_max_right _ _)

end FrontConvergence

/-- Physical runs used to read the short entropy histories. The strip
mesh can be finer than the error envelope for the spatial comparison. -/
structure ShortSequence {G : Gas} {base : State} (L : LineSolver G base)
    (models : LineModels L) (F : RiemannSolver) (U : Flow) (s : ℝ) where
  R : ℕ → OneStep.Run
  row : ℕ → ℝ → RunInput.Row
  err : ℕ → ℝ
  Ω : Set State
  δ : ℝ
  chart : ℝ
  C : ℝ
  c : ℝ
  b : ℝ
  l : ℝ
  ha : soundMass (F.W U) s ≤ b
  hk : F.K U s ≤ l
  drawing : Drawings G base F U s R err b l c Ω δ chart C
  paths : OneStep.Bounded R b l → ∀ n, Nonempty (PhysicalPath models (R n) (row n) s C (err n))

namespace ShortSequence

variable {G : Gas} {base : State} {L : LineSolver G base}
  {F : RiemannSolver} {U : Flow} {s t θ K : ℝ} {models : LineModels L} (d : ShortSequence L models F U s)

def runs := d.drawing.runs

def V (n : ℕ) : Flow := (d.R n).profile

theorem paths_all : ∀ n, RunInput.Path L (d.R n) (d.row n) s d.C (d.err n) :=
  fun n => (d.paths (d.runs.labels.bounded d.ha d.hk) n).some.path

theorem periodic (ht : t ∈ Icc s (s+1)) (n : ℕ) : Function.Periodic (d.V n t) 1 := by
  have he : t-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  simpa only [V, add_sub_cancel] using ((d.paths_all n).small _ he).1.1

variable (formula : LineErrorFormula L K) (hk : 0 ≤ K)
  (small : Small base (U s) L.smallRadius)
  (patch : L.Patched (U s) (fun τ => U (s+τ)))

include formula hk small patch in
theorem uniform : TendstoUniformlyOn (fun n τ => gap 0 1 (d.V n (s+τ)) (U (s+τ)))
    (fun _ => 0) atTop (Icc (0:ℝ) 1) := by
  have hc := zero_le_one.trans d.runs.constants.one
  have hb := d.runs.scale.pos
  refine uniform_L1 (mass := fun n τ => (d.R n).sound (s+τ))
    (paths := fun n τ => d.V n (s+τ)) formula hk hc (by positivity : 0 ≤ 2*d.b)
    patch small le_rfl ?_ d.runs.vanish (by simpa only [V,add_zero] using d.runs.initial)
  filter_upwards [d.runs.labels.bounded d.ha d.hk] with n hn
  exact ⟨(d.paths_all n).tracking,
    fun τ _ => (hn _ (Nat.le_of_lt_succ ((d.R n).stage (s+τ)).isLt)).1⟩

include formula hk small patch in
theorem convergence (ht : t ∈ Icc s (s+1)) :
    TendstoInMeasure (volume.restrict (Icc (0:ℝ) 1)) (fun n => d.V n t) atTop (U t) := by
  have he : t-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  have htend := (d.uniform formula hk small patch).tendsto_at he
  have hlim := (tendsto_gap_iff (P := fun n => d.V n (s+(t-s)))
    (Eventually.of_forall fun n => ((d.paths_all n).small _ he).1)
    (patch.periodBV small le_rfl he)).mp htend
  simpa only [add_sub_cancel] using tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlim

include d formula hk small patch in
theorem continuous (ht : t ∈ Ioc s (s+1)) :
    Tendsto (fun a => eLpNorm (field U entropy a - field U entropy t) 1
      (volume.restrict (Icc (0:ℝ) 1))) (𝓝[<] t) (𝓝 0) := by
  apply entropy_left ht.1
  · intro r hr
    have he : r-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hr.1, by linarith [hr.2, ht.2]⟩
    simpa only [add_sub_cancel] using patch.periodBV small le_rfl he
  apply left_of_uniform (V := fun n r => d.V n (s+r)) (a := start L) (b := finish L)
    (by unfold start; linarith [L.speed_nonneg]) (by unfold finish; linarith [L.speed_nonneg])
    (fun _ hr => patch.periodBV small le_rfl hr) _ (d.uniform formula hk small patch) ht
  exact Eventually.of_forall fun n => ⟨(d.paths_all n).timeLip,
    fun _ hr => ((d.paths_all n).small _ hr).1⟩

end ShortSequence
/-- Small measured mass at any reached time is enough to invoke the
line theory there. The conserved means keep this slice in the small
neighbourhood even when its time is far from the initial time. -/
theorem LocalInput.restart {G : Gas} {base : State} {L : LineInput G base}
    {d A H : ℝ} {q : Scheme L d A H} {U : Flow} {u : Profile}
    {δ s : ℝ} {R : Set ℝ} (h : LocalInput q)
    (hc : ChartBounds G (Metric.closedBall base d) A)
    (mx : MaximalFlow L u U R) (hu : Small base u δ) (hd : δ ≤ q.p.d₀)
    (hs : 0 ≤ s) (hv : RegularTime G U s)
    (cap : soundMass (q.solver.W U) s + q.solver.K U s ≤ q.p.r) :
    Small base (U s) L.smallRadius ∧ L.Patched (U s) (fun r => U (s+r)) := by
  have zero : Small base (U 0) δ := mx.graph.initial.symm ▸ hu
  have init : ∀ x, u x ∈ q.p.domain :=
    fun x => q.initial (Metric.mem_closedBall.mpr ((hu.2.1 x).trans hd))
  have state : ∀ x, U s x ∈ Metric.closedBall base d :=
    fun x => q.inside (mx.range h.states init s hv.1 x)
  let S := (h.profile mx hu hd).slices
  have size : VarLe (U s) ((2*q.J+1) * (soundMass (q.solver.W U) s + q.solver.K U s)) :=
    (S.slice s hs hv).size (zero_le_one.trans q.p.hD) S.positive S.small cap
      (S.vy s hs hv) (S.py s hs hv)
  have hJ : 1 ≤ 2*q.J+1 := by linarith [h.one]
  have hr : q.p.r ≤ q.p.R := by linarith [q.p.hr, q.p.localRadius]
  have hR : q.p.R ≤ L.smallRadius :=
    (le_mul_of_one_le_left (q.p.hr.le.trans hr) hJ).trans q.localSize
  have small : Small base (U s) L.smallRadius := by
    refine ⟨hv.1,fun x => ?_, size.weaken ((mul_le_mul_of_nonneg_left
      (cap.trans hr) (zero_le_one.trans hJ)).trans q.localSize)⟩
    refine (state_near hc (Metric.mem_closedBall_self (hu.2.2.1.trans (hd.trans q.small)))
      zero (fun x => q.inside (by rw [mx.graph.initial]; exact init x)) hs hv state size x).trans
      (le_trans ?_ (q.p.near.trans hR))
    rw [q.scale, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hC := q.p.hC
    have est := mul_le_mul_of_nonneg_left cap (zero_le_one.trans hJ)
    have grow := mul_le_mul_of_nonneg_right h.fits q.p.hr.le
    linarith only [hd,est,grow,q.p.hr,mul_nonneg hC.le q.p.initial.le]
  exact ⟨small,(mx.graph.restart ((mx.domain _).mp hv.1) small le_rfl).2⟩

end PeriodicEuler
end
end
