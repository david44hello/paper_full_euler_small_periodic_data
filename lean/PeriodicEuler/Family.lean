-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis
public import PeriodicEuler.Decay

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace FiniteStrips

set_option autoImplicit false

open Decay (Piece interval)

/-! Proposition 3.5. Run i ends at cut i+1. Cut i consists of the new good
points at its start, even when i = 0. We work in the orientation of the
w-curves (reflect the coordinate for z). A cut can collapse to a point. -/

variable {ι : Type*} {p : ι → Piece} {I J : Piece} {g : ℝ → Prop}

def mapEnds (f : ℝ → ℝ) (I : Piece) : Piece := (f I.1, f I.2)

def Short (I : Piece) : Prop := I.1 ≤ I.2 ∧ I.2 ≤ I.1 + 1

def Ends (g : ℝ → Prop) (I : Piece) : Prop := g I.1 ∧ g I.2

def Apart (I J : Piece) : Prop :=
  ∀ z : ℤ, I.2 ≤ J.1 + z ∨ J.2 + z ≤ I.1

structure Layout (p : ι → Piece) : Prop where
  short : ∀ j, Short (p j)
  apart : Pairwise fun j k => Apart (p j) (p k)

theorem layout_of_family {U : Set ℝ} {a : ℝ} {F : Finset Piece}
    (hU : U ⊆ Icc a (a + 1)) (h : Decay.Family g U F) :
    Layout (fun j : F => j.val) ∧ ∀ j : F, Ends g j.val := by
  have sub (j : F) := (h.sub j.val j.property).2.2.2.trans hU
  have lo (j : F) := (sub j (left_mem_Icc.mpr (h.sub j.val j.property).1.le)).1
  have hi (j : F) := (sub j (right_mem_Icc.mpr (h.sub j.val j.property).1.le)).2
  refine ⟨⟨fun j => ⟨(h.sub j.val j.property).1.le, ?_⟩, ?_⟩, fun j =>
    ⟨(h.sub j.val j.property).2.1, (h.sub j.val j.property).2.2.1⟩⟩
  · exact (hi j).trans (by gcongr; exact lo j)
  intro j k hjk z
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    right
    linarith only [lo j, hi k, hz']
  · simp only [Int.cast_zero, add_zero]
    by_contra! hn
    have hd : Disjoint (interval j.val) (interval k.val) :=
      h.disjoint j.property k.property (fun he => hjk (Subtype.ext he))
    have hm : max j.val.1 k.val.1 ∈ interval j.val :=
      ⟨le_max_left _ _, max_le (h.sub _ j.property).1.le hn.1.le⟩
    exact Set.disjoint_left.mp hd hm
      ⟨le_max_right _ _, max_le hn.2.le (h.sub _ k.property).1.le⟩
  · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    left
    linarith only [hi j, lo k, hz']

/-- Non-crossing and compatibility with the periodic lift. -/
structure Lift (f : ℝ → ℝ) : Prop where
  mono : Monotone f
  translate : ∀ x (z : ℤ), f (x + z) = f x + z

theorem Layout.map (h : Layout p) {f : ℝ → ℝ} (hf : Lift f) :
    Layout (fun j => mapEnds f (p j)) := by
  constructor
  · intro j
    refine ⟨hf.mono (h.short j).1, (hf.mono (h.short j).2).trans_eq ?_⟩
    simpa only [mapEnds, Int.cast_one] using hf.translate (p j).1 1
  intro j k hjk z
  rcases h.apart hjk z with h | h
  · exact Or.inl ((hf.mono h).trans_eq (hf.translate _ _))
  · exact Or.inr ((hf.translate _ _).symm.trans_le (hf.mono h))

theorem Apart.disjoint (h : Apart I J) (z : ℤ) :
    Disjoint (interior (interval I)) ((fun x : ℝ => x + z) '' interior (interval J)) := by
  simp only [interval, interior_Icc]
  apply Set.disjoint_left.mpr
  rintro _ ⟨hl, hr⟩ ⟨y, ⟨hy, hy'⟩, rfl⟩
  rcases h z with h | h <;> linarith

def shift (d : ℝ) (I : Piece) := mapEnds (· + d) I

theorem shift_lift (d : ℝ) : Lift (· + d) :=
  ⟨fun _ _ h => by gcongr, fun x z => by ring⟩

/-- No intervening jump, including at the new point. -/
def Clear (jump : Set ℝ) (d x : ℝ) : Prop :=
  ∀ y ∈ Ioc x (x + d), y ∉ jump

/-- One translation works for the entire finite set, including repeated
endpoints and endpoints differing by an integer. Its size may be prescribed
after the curves and the sampling points of this run are known. -/
theorem simultaneous_shift [Finite ι] {jump sample : Set ℝ} {b : ℝ}
    (p : ι → Piece) (hb : 0 < b) (hg : ∀ᵐ x : ℝ, g x)
    (hs : sample.Countable) (hj : ∀ x, ∃ r > 0, Clear jump r x) :
    ∃ d ∈ Ioo 0 b, ∀ j,
      Ends (Clear jump d) (p j) ∧ Ends (fun x => g x ∧ x ∉ sample) (shift d (p j)) := by
  have gap (x : ℝ) : ∀ᶠ d in 𝓝[>] (0 : ℝ), Clear jump d x := by
    obtain ⟨r, hr, h⟩ := hj x
    filter_upwards [Ioo_mem_nhdsGT hr] with d hd
    exact fun y hy => h y ⟨hy.1, hy.2.trans (by gcongr; exact hd.2.le)⟩
  have safe : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j, Ends (Clear jump d) (p j) :=
    eventually_all.mpr fun j => (gap (p j).1).and (gap (p j).2)
  obtain ⟨r, hr, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (safe.and (Ioo_mem_nhdsGT hb))
  have good : ∀ᵐ x : ℝ, g x ∧ x ∉ sample :=
    hg.and (ae_iff.mpr (by simpa using hs.measure_zero volume))
  have good' (x : ℝ) : ∀ᵐ d : ℝ, g (x + d) ∧ x + d ∉ sample :=
    (measurePreserving_add_left volume x).quasiMeasurePreserving.ae good
  have allGood : ∀ᵐ d : ℝ, ∀ j, Ends (fun x => g x ∧ x ∉ sample) (shift d (p j)) :=
    eventually_all.mpr fun j => (good' (p j).1).and (good' (p j).2)
  obtain ⟨d, hd, hd'⟩ := exists_good_time hr allGood
  exact ⟨d, (h hd).2, fun j => ⟨(h hd).1 j, hd' j⟩⟩


/-! Scalar estimates. Net strength is signed. The three masses need only
one-sided sampling estimates, with the reverse inequality for w at the
end of the previous run. -/

inductive Kind | w | z | contact

structure Waves where
  net : ℝ
  mass : Kind → ℝ

def Waves.V (v : Waves) := v.mass .w + v.mass .z

structure Upper (u v : Waves) (e : ℝ) : Prop where
  net : |u.net - v.net| ≤ e
  mass : ∀ f, u.mass f ≤ v.mass f + e

structure Limit (u v : Waves) (e : ℝ) : Prop where
  net : |u.net - v.net| ≤ e
  mass : v.mass .w ≤ u.mass .w + e

variable {u v w : Waves} {e a b c : ℝ}

/-- The only waves that can change sides at either end are charged to
the positive atom there, plus a sampling error. -/
theorem start_error {l r pl pr : ℝ}
    (hboundary : Upper u v (l + r)) (hsample : Upper v w e)
    (hl : l ≤ pl + e) (hr : r ≤ pr + e) (hpl : pl = 0) (hpr : pr = 0)
    (he : 3 * e ≤ a) : Upper u w a := by
  constructor
  · exact (abs_sub_le u.net v.net w.net).trans (by
      linarith only [hboundary.net, hsample.net, hl, hr, hpl, hpr, he])
  · intro f
    linarith only [hboundary.mass f, hsample.mass f, hl, hr, hpl, hpr, he]

theorem Upper.mono (h : Upper u v a) (hab : a ≤ b) : Upper u v b :=
  ⟨h.net.trans hab, fun f => (h.mass f).trans (by gcongr)⟩

theorem restart_waves (hu : Upper u w a) (hv : Limit v w b) (h : a + b ≤ c) :
    |u.net - v.net| ≤ c ∧ u.mass .w ≤ v.mass .w + c := by
  refine ⟨(abs_sub_le u.net w.net v.net).trans ?_, ?_⟩
  · rw [abs_sub_comm w.net]
    exact (add_le_add hu.net hv.net).trans h
  · linarith only [hu.mass .w, hv.mass, h]

def width (f : ℝ → ℝ) (I : Piece) := ∫ x in I.1..I.2, f x

structure Close (f g : ℝ → ℝ) (I : Piece) (e : ℝ) : Prop where
  approx : IntervalIntegrable f volume I.1 I.2
  exactWeight : IntervalIntegrable g volume I.1 I.2
  error : (∫ x in I.1..I.2, |f x - g x|) ≤ e

theorem Close.width_le {f h : ℝ → ℝ} (he : Close f h I e) (hi : I.1 ≤ I.2) :
    |width f I - width h I| ≤ e := by
  rw [width, width, ← intervalIntegral.integral_sub he.approx he.exactWeight]
  exact (intervalIntegral.abs_integral_le_integral_abs hi).trans he.error

/-- Endpoint motion costs two short integrals. Both L¹ comparisons are
made on the *same* good interval, so neither uses convergence at a moving
endpoint of the earlier run. -/
theorem restart_width {f h k : ℝ → ℝ} {d W : ℝ}
    (hI : I.1 ≤ I.2) (hd : 0 ≤ d)
    (hf : ∀ x y, IntervalIntegrable f volume x y) (hw : ∀ x, |f x| ≤ W)
    (ha : Close f k (shift d I) a) (hb : Close h k (shift d I) b)
    (hc : 2 * W * d + a + b ≤ c) :
    |width f I - width h (shift d I)| ≤ c := by
  have edge (x : ℝ) : |∫ y in x..x+d, f y| ≤ W * d := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hd] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x+d)
        (f := f) (C := W) (fun y _ => by rw [Real.norm_eq_abs]; exact hw y)
  have mov : |width f I - width f (shift d I)| ≤ 2 * W * d := by
    have eq : width f I - width f (shift d I) =
        (∫ y in I.1..I.1+d, f y) - (∫ y in I.2..I.2+d, f y) := by
      simp only [width, shift, mapEnds]
      linarith only [
        intervalIntegral.integral_add_adjacent_intervals (hf I.1 I.2) (hf I.2 (I.2+d)),
        intervalIntegral.integral_add_adjacent_intervals (hf I.1 (I.1+d)) (hf (I.1+d) (I.2+d))]
    rw [eq]
    exact (abs_sub _ _).trans (by linarith only [edge I.1, edge I.2])
  have hi : (shift d I).1 ≤ (shift d I).2 := (shift_lift d).mono hI
  refine (abs_sub_le _ (width k (shift d I)) _).trans ?_
  rw [abs_sub_comm (width k (shift d I)) (width h (shift d I))]
  exact (add_le_add ((abs_sub_le _ (width f (shift d I)) _).trans
    (add_le_add mov (ha.width_le hi))) (hb.width_le hi)).trans hc


/-! Inputs for a *single* run. The choice of side for a boundary curve
is recorded by right t n x, meaning that copy zero of front n lies to
the right of the curve ending at x. Translating x by -k tests copy k.
The functions may be extended constantly beyond the run. -/

structure Run where
  curve : ℝ → ℝ → ℝ
  right : ℝ → ℕ → ℝ → Prop
  weight : ℝ → ℝ → ℝ
  waves : Piece → ℝ → Waves
  theta : Piece → ℝ → ℝ
  source : Piece → ℝ
  jump : Set ℝ
  sample : Set ℝ
  data : Piece → Waves
  defect : ℝ → ℝ

def Run.slice (R : Run) (I : Piece) (t : ℝ) := mapEnds (R.curve t) I
def Run.D (R : Run) (I : Piece) (t : ℝ) := width (R.weight t) (R.slice I t)

def Run.fronts (R : Run) (I : Piece) (t : ℝ) : Set ℕ :=
  {n | ∃ k : ℤ, R.right t n (I.1 - k) ∧ ¬ R.right t n (I.2 - k)}

theorem Run.no_common {R : Run} {t : ℝ} (hr : ∀ n, Antitone (R.right t n))
    (h : Apart I J) : Disjoint (R.fronts I t) (R.fronts J t) := by
  apply Set.disjoint_left.mpr
  rintro n ⟨k, hl, hu⟩ ⟨l, hl', hu'⟩
  have hp := h (k - l)
  rw [Int.cast_sub] at hp
  rcases hp with hp | hp
  · exact hu (hr n (by linarith only [hp] : I.2 - k ≤ J.1 - l) hl')
  · exact hu' (hr n (by linarith only [hp] : J.2 - l ≤ I.1 - k) hl)

structure Model where
  T : ℕ → ℝ
  mesh : ℕ → Set ℝ
  good : ℕ → ℝ → Prop
  exact : ℕ → Piece → Waves
  weight : ℕ → ℝ → ℝ
  atom : ℕ → ℝ → ℝ
  simple₀ : Prop
  run : ℕ → ℝ → Run
  A : ℝ
  C : ℝ
  c : ℝ
  W : ℝ
  κ : ℝ
  ρ : ℝ
  C_nonneg : 0 ≤ C
  W_pos : 0 < W

variable {X : Model} {i M : ℕ} {η : ℝ} {R : Run}

def Model.regular (X : Model) (i : ℕ) := i ≠ 0 ∨ X.simple₀

/-- (H2), (H1) and its subinterval version. All refer to just one
terminal interval in just one run. -/
structure Bounds (X : Model) (i : ℕ) (R : Run) (I : Piece) (e : ℝ) : Prop where
  charges : ∀ s t, X.T i ≤ s → s < t → t ≤ X.T (i+1) →
    |(R.waves I t).net - (R.waves I s).net| ≤ R.source I ∧
      (R.waves I t).mass .w ≤ (R.waves I s).mass .w + R.source I
  theta : ∀ t ∈ Icc (X.T i) (X.T (i+1)), X.c ≤ R.theta I t ∧ R.theta I t ≤ X.C
  differential : ∀ᵐ t ∂volume.restrict (Icc (X.T i) (X.T (i+1))),
    DifferentiableAt ℝ (R.D I) t ∧
    |deriv (R.D I) t - R.theta I t * (R.waves I t).net| ≤
      X.C * (X.A * (R.waves I t).mass .z + (R.waves I t).mass .contact +
        X.A^2 * (R.waves I t).mass .w + e)
  crossing : (∫ t in X.T i..X.T (i+1),
      X.A * (R.waves I t).mass .z + (R.waves I t).mass .contact) ≤
    X.ρ * X.κ * sSup (R.D I '' Icc (X.T i) (X.T (i+1)))
  change : ∀ s t, X.T i ≤ s → s ≤ t → t ≤ X.T (i+1) →
    |R.D I t - R.D I s - (∫ r in s..t, R.theta I r * (R.waves I r).net)| ≤
      X.C * (X.ρ * X.κ * sSup (R.D I '' Icc (X.T i) (X.T (i+1))) +
        (∫ r in s..t, X.A^2 * (R.waves I r).mass .w) + (t - s) * e)

theorem Bounds.mono (h : Bounds X i R I e) (he : e ≤ η) : Bounds X i R I η := by
  refine ⟨h.charges, h.theta, ?_, h.crossing, ?_⟩
  · filter_upwards [h.differential] with t ht
    exact ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_left (by gcongr) X.C_nonneg)⟩
  · intro s t hs hst ht
    exact (h.change s t hs hst ht).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hst))) X.C_nonneg)

/-- The geometric facts, the no-shock boundary accounting and the
sampling bounds are uniform in the terminal interval. The parameter e
is a member of this run's own sequence. -/
structure Local (X : Model) (i : ℕ) (e : ℝ) (R : Run) : Prop where
  order : ∀ t, Lift (R.curve t)
  side : ∀ t n, Antitone (R.right t n)
  terminal : ∀ x, X.good (i+1) x → R.curve (X.T (i+1)) x = x
  bounded : ∀ x, |R.weight (X.T i) x| ≤ X.W
  integrable : ∀ x y, IntervalIntegrable (R.weight (X.T i)) volume x y
  bounded_end : ∀ x, R.weight (X.T (i+1)) x ≤ X.W
  estimates : ∀ I, Short I → Ends (X.good (i+1)) I → Bounds X i R I e
  cost : ∀ I, Short I → Ends (X.good (i+1)) I →
    0 ≤ R.source I ∧ 0 ≤ (R.waves I (X.T i)).V ∧ 0 ≤ (R.waves I (X.T (i+1))).V
  countable : R.sample.Countable
  gap : ∀ x, ∃ r > 0, Clear R.jump r x
  positive : X.regular i → ∀ x, R.defect x ≤ X.atom i x + X.C * e
  boundary : X.regular i → ∀ I, Short I → Ends (X.good (i+1)) I → ∀ d > 0,
    let y := R.slice I (X.T i)
    Ends (Clear R.jump d) y →
    Upper (R.waves I (X.T i)) (R.data (shift d y)) (R.defect y.1 + R.defect y.2)
  sampling : ∀ J, Short J → Ends (· ∉ R.sample) J →
    Upper (R.data J) (X.exact i J) (X.C * e)

/-- No condition here compares two different runs. In particular the
threshold in limits is allowed to depend on I. The initial L¹ estimate
is uniform over intervals of length ≤ 1, as follows from a period bound. -/
structure Inputs (X : Model) (i : ℕ) : Prop where
  time : X.T i < X.T (i+1)
  good : ∀ᵐ x : ℝ, X.good i x
  atomless : X.regular i → ∀ x, X.atom i x = 0
  pos : ∀ e ∈ X.mesh i, 0 < e
  small : ∀ b > 0, ∃ e ∈ X.mesh i, e < b
  localRun : ∀ᶠ e in 𝓝[X.mesh i] 0, Local X i e (X.run i e)
  initial : ∀ δ > 0, ∀ᶠ e in 𝓝[X.mesh i] 0, ∀ J, Short J →
    Close ((X.run i e).weight (X.T i)) (X.weight i) J δ
  terminal : ∀ I, Short I → Ends (X.good (i+1)) I → ∀ δ > 0,
    ∀ᶠ e in 𝓝[X.mesh i] 0, Close ((X.run i e).weight (X.T (i+1))) (X.weight (i+1)) I δ
  limits : ∀ I, Short I → Ends (X.good (i+1)) I → ∀ δ > 0,
    ∀ᶠ e in 𝓝[X.mesh i] 0,
      let v := (X.run i e).waves I (X.T (i+1))
      Limit v (X.exact (i+1) I) (X.C * X.A^2 * v.V + δ)


/-! Backward selection. The common threshold deals only with the current
run. There is no uniformity requirement in the good terminal intervals. -/

theorem simultaneous_refinement [Finite ι] {S : Set ℝ} {Q : ℝ → Prop} {P : ι → ℝ → Prop}
    (pos : ∀ e ∈ S, 0 < e) (small : ∀ b > 0, ∃ e ∈ S, e < b)
    (hq : ∀ᶠ e in 𝓝[S] 0, Q e) (hp : ∀ j, ∀ᶠ e in 𝓝[S] 0, P j e) :
    ∃ e ∈ S, ∀ e' ∈ S, e' ≤ e → Q e' ∧ ∀ j, P j e' := by
  obtain ⟨b, hb, h⟩ := Metric.mem_nhdsWithin_iff.mp (hq.and (eventually_all.mpr hp))
  obtain ⟨e, he, heb⟩ := small b hb
  refine ⟨e, he, fun e' he' hle => h ⟨?_, he'⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (pos _ he')]
  exact hle.trans_lt heb

structure Choice (ι : Type*) where
  ε : ℝ
  d : ℝ
  cut : ι → Piece

structure Ready (X : Model) (i : ℕ) (q : Choice ι) : Prop where
  layout : Layout q.cut
  good : ∀ j, Ends (X.good i) (q.cut j)

/-- Requirements for a mesh member before drawing back the curves. -/
structure Fine (X : Model) (η : ℝ) (i : ℕ) (p : ι → Piece) (e : ℝ) : Prop where
  mesh : e ≤ η
  error : 3 * (X.C * e) ≤ η / 2
  run : Local X i e (X.run i e)
  start : ∀ J, Short J → Close ((X.run i e).weight (X.T i)) (X.weight i) J (η/4)
  finish : ∀ j, Close ((X.run i e).weight (X.T (i+1))) (X.weight (i+1)) (p j) (η/4)
  limit : ∀ j, let v := (X.run i e).waves (p j) (X.T (i+1))
               Limit v (X.exact (i+1) (p j)) (X.C * X.A^2 * v.V + η/2)

variable {q r : Choice ι}

theorem Inputs.refine [Finite ι] (h : Inputs X i) (hη : 0 < η) (hr : Ready X (i+1) r) :
    ∃ e ∈ X.mesh i, ∀ e' ∈ X.mesh i, e' ≤ e → Fine X η i r.cut e' := by
  have tiny : ∀ᶠ e in 𝓝[X.mesh i] 0, e ≤ η ∧ 3 * (X.C * e) ≤ η/2 := by
    have hc : ContinuousAt (fun x : ℝ => 3 * (X.C * x)) 0 := by fun_prop
    have hlim := hc.continuousWithinAt (s := X.mesh i)
    have he : Tendsto (fun x : ℝ => x) (𝓝[X.mesh i] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hc₀ : 3 * (X.C * 0) < η/2 := by simpa using half_pos hη
    filter_upwards [he.eventually (gt_mem_nhds hη),
      hlim.tendsto.eventually (gt_mem_nhds hc₀)] with e he₁ he₂
    exact ⟨le_of_lt he₁, le_of_lt he₂⟩
  have h₄ : 0 < η/4 := by positivity
  obtain ⟨e, he, hh⟩ := simultaneous_refinement h.pos h.small
    (tiny.and (h.localRun.and (h.initial _ h₄))) (fun j =>
      (h.terminal _ (hr.layout.short j) (hr.good j) _ h₄).and
      (h.limits _ (hr.layout.short j) (hr.good j) _ (half_pos hη)))
  refine ⟨e, he, fun e' he' hl => ?_⟩
  obtain ⟨⟨⟨hm, hc⟩, hu, ha⟩, hb⟩ := hh e' he' hl
  exact ⟨hm, hc, hu, ha, fun j => (hb j).1, fun j => (hb j).2⟩

/-- The run at i uses the terminal cut of r. The new good points belong
to q. Recording the whole tail in safe gives the replacement assertion. -/
structure Step (X : Model) (η : ℝ) (i : ℕ) (q r : Choice ι) : Prop where
  mem : q.ε ∈ X.mesh i
  safe : ∀ e ∈ X.mesh i, e ≤ q.ε → Fine X η i r.cut e
  small : 0 < q.d ∧ q.d < η
  move : 2 * X.W * q.d ≤ η / 2
  cut : ∀ j, q.cut j = shift q.d ((X.run i q.ε).slice (r.cut j) (X.T i))
  clear : ∀ j, Ends (Clear (X.run i q.ε).jump q.d) ((X.run i q.ε).slice (r.cut j) (X.T i))
  avoid : ∀ j, Ends (· ∉ (X.run i q.ε).sample) (q.cut j)

theorem Step.fine (h : Step X η i q r) : Fine X η i r.cut q.ε := h.safe _ h.mem le_rfl

theorem Inputs.pull [Finite ι] (h : Inputs X i) (hη : 0 < η) (hr : Ready X (i+1) r)
    (he : e ∈ X.mesh i) (hs : ∀ e' ∈ X.mesh i, e' ≤ e → Fine X η i r.cut e') :
    ∃ q, q.ε = e ∧ Ready X i q ∧ Step X η i q r := by
  let R := X.run i e
  let y (j : ι) := R.slice (r.cut j) (X.T i)
  have hu : Local X i e R := (hs _ he le_rfl).run
  have hW : 0 < 4 * X.W := mul_pos (by norm_num) X.W_pos
  obtain ⟨d, ⟨hpos, hd⟩, hgood⟩ := simultaneous_shift y
    (lt_min hη (div_pos hη hW)) h.good hu.countable hu.gap
  obtain ⟨hdη, hdW⟩ := lt_min_iff.mp hd
  have hy : Layout y := hr.layout.map (hu.order (X.T i))
  refine ⟨⟨e, d, fun j => shift d (y j)⟩, rfl,
    ⟨hy.map (shift_lift d), fun j => ⟨(hgood j).2.1.1, (hgood j).2.2.1⟩⟩,
    ⟨he, hs, ⟨hpos, hdη⟩, ?_, fun _ => rfl, fun j => (hgood j).1,
      fun j => ⟨(hgood j).2.1.2, (hgood j).2.2.2⟩⟩⟩
  change 2 * X.W * d ≤ η / 2
  linarith only [(lt_div_iff₀ hW).mp hdW]

/-- Fill a prefix backwards while leaving the entire given suffix
unchanged. The state b passed to next may encode all later choices. -/
theorem backwards {σ : Type*} {P : ℕ → σ → Prop} {L : ℕ → σ → σ → Prop}
    (next : ∀ i < M, ∀ b, P (i+1) b → ∃ a, P i a ∧ L i a b)
    (s : ℕ → σ) (hs : P M (s M)) :
    ∃ t : ℕ → σ, (∀ k ≥ M, t k = s k) ∧ (∀ k ≤ M, P k (t k)) ∧
      ∀ k < M, L k (t k) (t (k+1)) := by
  induction M generalizing s with
  | zero => exact ⟨s, fun _ _ => rfl, fun k hk => by simpa [Nat.eq_zero_of_le_zero hk],
      fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ m ih =>
    obtain ⟨a, ha, hl⟩ := next m (Nat.lt_succ_self _) _ hs
    obtain ⟨t, ht, hp, hr⟩ := ih (fun i hi => next i (Nat.lt_succ_of_lt hi))
      (Function.update s m a) (by simpa)
    have keep (k : ℕ) (hk : m < k) : t k = s k := by
      rw [ht k hk.le, Function.update_of_ne hk.ne']
    refine ⟨t, keep, ?_, ?_⟩
    · intro k hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rwa [keep _ (Nat.lt_succ_self _)]
      · exact hp k (Nat.le_of_lt_succ hlt)
    · intro k hk
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · rw [keep _ (Nat.lt_succ_self _), ht _ le_rfl, Function.update_self]
        exact hl
      · exact hr k hlt


variable {s : ℕ → Choice ι}

/-- A certificate records the local tests that passed when a run was
chosen. Jump estimates are consequences, hence absent from the tests. -/
structure Selection (X : Model) (M : ℕ) (η : ℝ) (p : ι → Piece) (s : ℕ → Choice ι) : Prop where
  input : ∀ i < M, Inputs X i
  tolerance : 0 < η
  last : (s M).cut = p
  ready : ∀ i ≤ M, Ready X i (s i)
  step : ∀ i < M, Step X η i (s i) (s (i+1))

theorem Inputs.next [Finite ι] (h : Inputs X i) (hη : 0 < η) (r : Choice ι)
    (hr : Ready X (i+1) r) : ∃ q, Ready X i q ∧ Step X η i q r := by
  obtain ⟨_, he, hs⟩ := h.refine hη hr
  obtain ⟨q, _, hq⟩ := h.pull hη hr he hs
  exact ⟨q, hq⟩

/-- Proposition 3.5, with a common sequence of runs even for strips
sharing terminal endpoints. -/
theorem finite_families [Finite ι] (h : ∀ i < M, Inputs X i) (hη : 0 < η)
    (hp : Layout p) (hg : ∀ j, Ends (X.good M) (p j)) :
    ∃ s, Selection X M η p s := by
  let r : Choice ι := ⟨0, 0, p⟩
  obtain ⟨s, hs, hr, hl⟩ := backwards (P := Ready X) (L := Step X η)
    (fun i hi => (h i hi).next hη) (fun _ => r) ⟨hp, hg⟩
  exact ⟨s, h, hη, by rw [hs _ le_rfl], hr, hl⟩

namespace Selection

variable (h : Selection X M η p s)
include h

/-- Replace any one mesh by any smaller member of its sequence.
The chosen member determines fresh good points at i. All indices above
i are fixed, while indices below i are filled again from right to left. -/
theorem replace [Finite ι] (hi : i < M) (he : e ∈ X.mesh i) (hle : e ≤ (s i).ε) :
    ∃ t, Selection X M η p t ∧ (t i).ε = e ∧ ∀ k > i, t k = s k := by
  obtain ⟨q, hε, hq, hl⟩ := (h.input i hi).pull h.tolerance (h.ready (i+1) hi)
    he (fun e' he' hle' => (h.step i hi).safe _ he' (hle'.trans hle))
  obtain ⟨t, ht, hr, hs⟩ := backwards (M := i) (P := Ready X) (L := Step X η)
    (fun k hk => (h.input k (hk.trans hi)).next h.tolerance)
    (Function.update s i q) (by simpa)
  have eq : t i = q := by rw [ht i le_rfl, Function.update_self]
  have keep (k : ℕ) (hk : i < k) : t k = s k := by
    rw [ht _ hk.le, Function.update_of_ne hk.ne']
  refine ⟨t, ⟨h.input, h.tolerance, by rw [keep M hi, h.last], ?_, ?_⟩,
    by rw [eq, hε], keep⟩
  · intro k hk
    rcases le_or_gt k i with hki | hik
    · exact hr k hki
    · rw [keep k hik]
      exact h.ready k hk
  · intro k hk
    rcases lt_trichotomy k i with hki | rfl | hik
    · exact hs k hki
    · rw [eq, keep _ (Nat.lt_succ_self _)]
      exact hl
    · rw [keep k hik, keep (k+1) (Nat.lt_succ_of_lt hik)]
      exact h.step k hk

theorem mesh (hi : i < M) : 0 < (s i).ε ∧ (s i).ε ≤ η :=
  ⟨(h.input i hi).pos _ (h.step i hi).mem, (h.step i hi).fine.mesh⟩

/-- A single monotone periodic lift acts on all ends at a restart.
In particular repeated endpoints get literally equal images. -/
theorem endpoints (hi : i < M) :
    ∃ f : ℝ → ℝ, Lift f ∧ (∀ j, (s i).cut j = mapEnds f ((s (i+1)).cut j)) ∧
      ∀ x, 0 < f x - (X.run i (s i).ε).curve (X.T i) x ∧
        f x - (X.run i (s i).ε).curve (X.T i) x < η := by
  let y := (X.run i (s i).ε).curve (X.T i)
  have hy : Lift y := (h.step i hi).fine.run.order _
  refine ⟨fun x => y x + (s i).d, ⟨(shift_lift _).mono.comp hy.mono, ?_⟩,
    (h.step i hi).cut, fun x => ?_⟩
  · intro x z
    rw [hy.translate]
    ring
  · simpa only [y, add_sub_cancel_left] using (h.step i hi).small

theorem slices (hi : i < M) (t : ℝ) :
    Layout (fun j => (X.run i (s i).ε).slice ((s (i+1)).cut j) t) :=
  (h.ready (i+1) hi).layout.map ((h.step i hi).fine.run.order t)

theorem disjoint (hi : i < M) (t : ℝ) :
    let R := X.run i (s i).ε
    let J := (s (i+1)).cut
    Pairwise fun j k =>
      Disjoint (R.fronts (J j) t) (R.fronts (J k) t) ∧
      ∀ z : ℤ, Disjoint (interior (interval (R.slice (J j) t)))
        ((fun x : ℝ => x + z) '' interior (interval (R.slice (J k) t))) := by
  intro R J j k hjk
  exact ⟨Run.no_common ((h.step i hi).fine.run.side t) ((h.ready (i+1) hi).layout.apart hjk),
    ((h.slices hi t).apart hjk).disjoint⟩

/-- Part (i). -/
theorem bounds (hi : i < M) (j : ι) :
    Bounds X i (X.run i (s i).ε) ((s (i+1)).cut j) η :=
  ((h.step i hi).fine.run.estimates _ ((h.ready _ hi).layout.short j)
    ((h.ready _ hi).good j)).mono (h.mesh hi).2

/-- Stronger form of (iv), also retaining the signed estimate needed
for the comparison with the preceding run. -/
theorem start (hi : i < M) (reg : X.regular i) (j : ι) :
    Upper ((X.run i (s i).ε).waves ((s (i+1)).cut j) (X.T i))
      (X.exact i ((s i).cut j)) (η/2) := by
  have hs := h.step i hi
  have hu := hs.fine.run
  have hr := h.ready (i+1) hi
  have hb := hu.boundary reg _ (hr.layout.short j) (hr.good j) _ hs.small.1 (hs.clear j)
  have ha := hu.sampling _ ((h.ready i hi.le).layout.short j) (hs.avoid j)
  rw [← hs.cut j] at hb
  exact start_error hb ha (hu.positive reg _) (hu.positive reg _)
    ((h.input i hi).atomless reg _) ((h.input i hi).atomless reg _) hs.fine.error

theorem finish (hi : i < M) (j : ι) :
    (X.run i (s i).ε).slice ((s (i+1)).cut j) (X.T (i+1)) = (s (i+1)).cut j := by
  have hu := (h.step i hi).fine.run
  have hg := (h.ready (i+1) hi).good j
  exact Prod.ext (hu.terminal _ hg.1) (hu.terminal _ hg.2)

/-- Part (ii). Only the total *outgoing* variation of run i is charged. -/
theorem restart (hi : i+1 < M) (j : ι) :
    let L := X.run i (s i).ε
    let R := X.run (i+1) (s (i+1)).ε
    let J := (s (i+1)).cut j
    let K := (s (i+2)).cut j
    let t := X.T (i+1)
    let u := R.waves K t
    let v := L.waves J t
    |R.D K t - L.D J t| ≤ η ∧ |u.net - v.net| ≤ X.C * X.A^2 * v.V + η ∧
      u.mass .w ≤ v.mass .w + (X.C * X.A^2 * v.V + η) := by
  intro L R J K t u v
  have hi' := Nat.lt_of_succ_lt hi
  have hl := (h.step i hi').fine
  have hs := h.step (i+1) hi
  have hr := hs.fine
  refine ⟨?_, restart_waves (h.start hi (Or.inl (Nat.succ_ne_zero _)) j) (hl.limit j)
    (by linarith only)⟩
  have ha := hr.start _ ((h.ready (i+1) hi.le).layout.short j)
  have hb := hl.finish j
  have hy := ((h.slices hi t).short j).1
  change |width (R.weight t) (R.slice K t) -
    width (L.weight t) (L.slice ((s (i+1)).cut j) (X.T (i+1)))| ≤ η
  rw [show L.slice ((s (i+1)).cut j) (X.T (i+1)) = _ from h.finish hi' j, hs.cut j]
  rw [hs.cut j] at ha hb
  exact restart_width hy hs.small.1.le hr.run.integrable hr.run.bounded ha hb
    (by linarith only [hs.move])

/-- Part (iii). -/
theorem terminal (hM : M = i+1) (j : ι) :
    let v := (X.run i (s i).ε).waves (p j) (X.T M)
    |v.net - (X.exact M (p j)).net| ≤ X.C * X.A^2 * v.V + η := by
  subst M
  have he := (h.step i (Nat.lt_succ_self _)).fine.limit j
  rw [h.last] at he
  exact he.net.trans (add_le_add le_rfl (half_le_self h.tolerance.le))

end Selection


theorem Lift.comp {f g : ℝ → ℝ} (hf : Lift f) (hg : Lift g) : Lift (f ∘ g) :=
  ⟨hf.mono.comp hg.mono, fun x z => by
    simp only [Function.comp_apply, hg.translate, hf.translate]⟩

/-- Every cut is the image of the original family under a *single*
nondecreasing map commuting with all integer translations. -/
theorem Selection.cut_order (h : Selection X M η p s) (hi : i ≤ M) :
    ∃ f : ℝ → ℝ, Lift f ∧ ∀ j, (s i).cut j = mapEnds f (p j) := by
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨id, ⟨monotone_id, fun _ _ => rfl⟩, fun j => by rw [h.last]; rfl⟩
  | of_succ k hk ih =>
    obtain ⟨f, hf, he⟩ := ih
    obtain ⟨g, hg, he', _⟩ := h.endpoints hk
    exact ⟨g ∘ f, hg.comp hf, fun j => by rw [he', he]; rfl⟩

theorem Selection.slice_order (h : Selection X M η p s) (hi : i < M) (t : ℝ) :
    ∃ f : ℝ → ℝ, Lift f ∧ ∀ j,
      (X.run i (s i).ε).slice ((s (i+1)).cut j) t = mapEnds f (p j) := by
  obtain ⟨f, hf, he⟩ := h.cut_order (i := i+1) hi
  exact ⟨_, ((h.step i hi).fine.run.order t).comp hf, fun j => by rw [he]; rfl⟩

/-- The two endpoint errors, the weighted width jump and both wave
errors at a restart. The last two fields give (iv) and its signed
counterpart on the very same good interval. -/
structure Comparison (η charge : ℝ) (y J : Piece) (Dplus Dminus : ℝ)
    (u v exact : Waves) : Prop where
  left : |J.1 - y.1| ≤ η
  right : |J.2 - y.2| ≤ η
  width : |Dplus - Dminus| ≤ η
  net : |u.net - v.net| ≤ charge + η
  increase : u.mass .w ≤ v.mass .w + (charge + η)
  initial : Upper u exact η

theorem Selection.bookkeeping (h : Selection X M η p s) (hi : i+1 < M) (j : ι) :
    let L := X.run i (s i).ε
    let R := X.run (i+1) (s (i+1)).ε
    let J := (s (i+1)).cut j
    let K := (s (i+2)).cut j
    let t := X.T (i+1)
    let v := L.waves J t
    Comparison η (X.C * X.A^2 * v.V) (R.slice K t) J (R.D K t) (L.D J t)
      (R.waves K t) v (X.exact (i+1) J) := by
  intro L R J K t v
  obtain ⟨hd, hn, hm⟩ := h.restart hi j
  have hs := h.step (i+1) hi
  have he : J = shift (s (i+1)).d (R.slice K t) := hs.cut j
  refine ⟨?_, ?_, hd, hn, hm, (h.start hi (Or.inl (Nat.succ_ne_zero _)) j).mono
    (half_le_self h.tolerance.le)⟩ <;>
    simp only [he, shift, mapEnds, add_sub_cancel_left, abs_of_pos hs.small.1] <;>
    exact hs.small.2.le

/-- Last sentence after Proposition 3.5. The meshes tend to zero along
a sequence of dependent choices for any prescribed tolerances tending to zero. -/
theorem vanishing_meshes [Finite ι] (h : ∀ i < M, Inputs X i) (hp : Layout p)
    (hg : ∀ j, Ends (X.good M) (p j)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ → Choice ι, (∀ n, Selection X M (δ n) p (s n)) ∧
      ∀ i < M, Tendsto (fun n => (s n i).ε) atTop (𝓝 0) := by
  choose s hs using fun n => finite_families h (hδ n) hp hg
  refine ⟨s, hs, fun i hi => ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => ((hs n).mesh hi).1.le) (fun n => ((hs n).mesh hi).2)


/-! Interface to the summation in Decay. A member keeps its certificate,
so it always comes from a single choice shared by the whole family.
The allowance K η is available for Lemma 3.6. Proving L3 for this
allowance is independent of selecting the strips. -/

structure Member (X : Model) (M : ℕ) where
  family : Finset Piece
  η : ℝ
  s : ℕ → Choice family
  cert : Selection X M η (fun j : family => j.val) s
  j : family

namespace Member

variable (P : Member X M)

def run (i : ℕ) := X.run i (P.s i).ε
def target (i : ℕ) := (P.s (i+1)).cut P.j
def source (i : Fin M) := (P.run i).source (P.target i)
def incoming (i : Fin M) := ((P.run i).waves (P.target i) (X.T i)).V
def outgoing (i : Fin M) := ((P.run i).waves (P.target i) (X.T (i.val+1))).V

theorem cost (i : Fin M) :
    0 ≤ P.source i ∧ 0 ≤ P.incoming i ∧ 0 ≤ P.outgoing i :=
  ((P.cert.step _ i.isLt).fine.run.cost _ ((P.cert.ready (i.val+1) i.isLt).layout.short P.j)
    ((P.cert.ready (i.val+1) i.isLt).good P.j))

end Member

def Model.strips (X : Model) (m : ℕ) (K : ℝ) :
    Decay.Strips (Member X (m+1)) (m+1) where
  slice i P t := if t ∈ Icc (X.T i) (X.T (i.val+1)) then
    interval ((P.run i).slice (P.target i) t) else ∅
  fronts i P t := if t ∈ Icc (X.T i) (X.T (i.val+1)) then
    (P.run i).fronts (P.target i) t else ∅
  finish P := interval P.j.val
  width P := (P.run m).D (P.target m) (X.T (m+1))
  net P := ((P.run m).waves (P.target m) (X.T (m+1))).net
  source P := ∑ i, (P.source i + X.A^2 * P.incoming i + X.A^2 * P.outgoing i)
  error P := K * P.η

variable {m : ℕ} {F : Finset Piece} {σ : ℕ → Choice F}

def Selection.member (h : Selection X (m+1) η (fun j : F => j.val) σ) (j : F) :
    Member X (m+1) := ⟨F, η, σ, h, j⟩

theorem Selection.realizes (h : Selection X (m+1) η (fun j : F => j.val) σ) (K : ℝ) :
    (X.strips m K).Realizes F h.member := by
  refine ⟨fun _ => rfl, fun i t j k hjk => ?_⟩
  by_cases ht : t ∈ Icc (X.T i) (X.T (i.val+1))
  · simp only [Model.strips, ite_eq_left ht]
    exact h.disjoint i.isLt t hjk
  · simp only [Model.strips, ite_eq_right ht]
    simp

/-- Proposition 3.5 supplies the full finite-family input of Decay for
any fixed coefficient of the one-strip remainder. The only identification
needed is the signed mass on good terminal intervals. -/
theorem decay_finiteFamilies {U : Set ℝ} {a K : ℝ} {μp μm : Measure ℝ}
    (h : ∀ i < m+1, Inputs X i) (hU : U ⊆ Icc a (a+1)) (hK : 0 ≤ K)
    (hexact : ∀ I, Decay.Admissible (X.good (m+1)) U I →
      (X.exact (m+1) I).net = Decay.signedMass μp μm (interval I)) :
    (X.strips m K).FiniteFamilies (X.good (m+1)) U μp μm X.C X.W := by
  refine Decay.Strips.finiteFamilies_of_runs (A := X.A) (Q := Member.source)
    (V₀ := Member.incoming) (V₁ := Member.outgoing)
    (weight := fun P => (P.run m).weight (X.T (m+1))) X.C_nonneg
    Member.cost (fun _ => rfl) ?_
  intro F hF δ hδ
  have hk : 0 < K + 1 := by positivity
  let η := δ / (K + 1)
  have hη : 0 < η := div_pos hδ hk
  have heq : (K + 1) * η = δ := mul_div_cancel₀ δ hk.ne'
  have hsmall : η ≤ δ := by linarith only [heq, mul_nonneg hK hη.le]
  obtain ⟨hp, hg⟩ := layout_of_family hU hF
  obtain ⟨s, hs⟩ := finite_families h hη hp hg
  refine ⟨hs.member, hs.realizes K, fun j => ?_⟩
  have hi := Nat.lt_succ_self m
  have hu := (hs.step m hi).fine
  let R := X.run m (s m).ε
  let t := X.T (m+1)
  have htarget : (hs.member j).target m = j.val := congrFun hs.last j
  have hfinish : R.slice ((hs.member j).target m) t = j.val :=
    (hs.finish hi j).trans htarget
  have hint := (hu.finish j).approx
  rw [hs.last] at hint
  refine ⟨?_, ?_, ?_, hint, fun x _ => hu.run.bounded_end x⟩
  · change |(R.waves ((hs.member j).target m) t).net - _| ≤
      X.C * X.A^2 * (R.waves ((hs.member j).target m) t).V + δ
    rw [htarget, ← hexact _ (hF.sub j.val j.property)]
    exact (hs.terminal (i := m) rfl j).trans (add_le_add le_rfl hsmall)
  · change K * η ≤ δ
    linarith only [heq, hη]
  · change width (R.weight t) (R.slice ((hs.member j).target m) t) = _
    rw [hfinish]
    rfl

end FiniteStrips
end PeriodicEuler
end
end
