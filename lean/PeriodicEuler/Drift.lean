-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RunInput
public import PeriodicEuler.Budget
public import PeriodicEuler.EntropyStep

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace Drift

open OneStep RunInput FrontConvergence
open EntropyStep (Jump)
open PrefixLink (History Geometry Constants)

set_option autoImplicit false

/-! Entropy drift in the proof of Limits. Keep all the stationary jumps
signed until the two rows have been subtracted. For the additive constant
use the areas swept by fronts in one period, so the nonphysical error is
charged per row even if many such fronts pass a fixed point. -/

variable {r : OneStep.Run} {p q : Row} {s t a b l C c ε δ L x₀ : ℝ}

/-- The signed contact strength, possibly one part of a compound jump. -/
def stationary (f : Front) : ℝ :=
  match f.kind with
  | .contact => entropy f.right - entropy f.left
  | _ => 0

def moving (f : Front) := entropy f.right - entropy f.left - stationary f

theorem moving_le {f : Front} (law : JumpLaw f C) (hc : 0 ≤ C) :
    |moving f| ≤ C * f.sound ^ 3 + f.extra := by
  have hd : |entropy f.right - entropy f.left| ≤ dist f.left f.right := by
    rw [dist_comm, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  unfold moving stationary Front.sound Front.extra
  unfold JumpLaw at law
  cases h : f.kind <;> simp only [h] at law ⊢
  · simpa using law
  · simp [law]
    positivity
  · simp
  · simpa using hd

theorem moving_sum (h : p.Represents r t x₀ C ε) (hc : 0 ≤ C) :
    ∑ i, |moving (p.front i)| ≤ C * (r.sound t)^3 + ε := by
  refine (Finset.sum_le_sum fun i _ => moving_le (h.law i) hc).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← h.sound]
  refine add_le_add (mul_le_mul_of_nonneg_left (Compression.sum_cubes_le_cube ?_) hc) h.extra
  intro i _
  rw [sound_eq]
  exact abs_nonneg _

/-- Signed rate of change of period entropy along one row. -/
def production (p : Row) : ℝ :=
  ∑ i, -(p.front i).speed * (entropy (p.front i).right - entropy (p.front i).left)

theorem production_le (h : p.Represents r t x₀ C ε) (hc : 0 ≤ C)
    (speed : ∀ i, |(p.front i).speed| ≤ C) :
    |production p| ≤ C * (C * (r.sound t)^3 + ε) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (moving_sum h hc) hc))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have valid := (h.valid i).2
  rw [abs_mul, abs_neg]
  by_cases hk : (p.front i).kind = .contact
  · simp only [Front.Valid, hk] at valid
    rw [valid.1, abs_zero, zero_mul]
    exact mul_nonneg hc (abs_nonneg _)
  · have hz : stationary (p.front i) = 0 := by
      unfold stationary
      split <;> simp_all only [not_true_eq_false]
    rw [moving, hz, sub_zero]
    exact mul_le_mul_of_nonneg_right (speed i) (abs_nonneg _)

def jumps (p : Row) (w : Front → ℝ) : List Jump :=
  List.ofFn fun i : Fin p.m => ⟨periodLift ((p.front i).x : Circle), w (p.front i)⟩

private theorem split_trace (h : p.Represents r t x₀ C ε) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    entropy (r.profile t x) = entropy (r.profile t 0) +
      (Jump.trace (jumps p moving) x + Jump.trace (jumps p stationary) x) := by
  rw [h.trace entropy x hx]
  simp only [Jump.trace, Row.jumps, jumps, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by split <;> simp [moving]

/-- A location in the same half-open period as the two rows. -/
def change (d : History) (y : ℕ → Circle) (i : ℕ) : Jump :=
  ⟨periodLift (y i), (d.event i).l - (d.event i).k⟩

/-- Geometry of the contacts. A stage records the signed contact mass
through x in (0,x]. At a replacement only the packet at y changes.
Zero incoming or outgoing packets allow births and cancellations. -/
structure Contacts (d : History) (p q : Row) (j : ℕ) where
  y : ℕ → Circle
  mass : ℕ → ℝ → ℝ
  start : ∀ x ∈ Icc (0:ℝ) 1, mass 0 x = Jump.trace (jumps p stationary) x
  finish : ∀ x ∈ Icc (0:ℝ) 1, mass j x = Jump.trace (jumps q stationary) x
  step : ∀ i < j, ∀ x ∈ Icc (0:ℝ) 1, mass (i+1) x - mass i x =
    if periodLift (y i) ≤ x then (d.event i).l - (d.event i).k else 0

variable {d : History} {j : ℕ}

private theorem Contacts.trace (h : Contacts d p q j) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Jump.trace (jumps q stationary) x - Jump.trace (jumps p stationary) x =
      Jump.trace ((List.range j).map (change d h.y)) x := by
  rw [← h.start x hx, ← h.finish x hx]
  suffices ∀ n ≤ j, h.mass n x - h.mass 0 x =
      Jump.trace ((List.range n).map (change d h.y)) x from this j le_rfl
  intro n hn
  induction n with
  | zero => simp [Jump.trace]
  | succ n ih =>
    rw [← sub_add_sub_cancel (h.mass (n+1) x) (h.mass n x) (h.mass 0 x),
      h.step n hn x hx, ih (Nat.le_of_succ_le hn)]
    simp [List.range_succ, Jump.trace, change, add_comm]

private theorem changes_total (d : History) (y : ℕ → Circle) (j : ℕ) :
    Jump.total ((List.range j).map (change d y)) = (UnitInteractions.totals d.event j).M := by
  induction j with
  | zero => simp [Jump.total, UnitInteractions.totals]
  | succ j ih =>
    simp only [List.range_succ, List.map_append, Jump.total_append, ih,
      UnitInteractions.totals, Finset.sum_range_succ]
    simp [Jump.total, change, UnitInteractions.Event.M]

private theorem trace_append (u v : List Jump) (x : ℝ) :
    Jump.trace (u ++ v) x = Jump.trace u x + Jump.trace v x := by simp [Jump.trace]

/-- Only the changes of contacts enter. The absolute contact masses
at the two times may each be much larger than this bound. -/
theorem variation (hp : p.Represents r s x₀ C ε) (hq : q.Represents r t x₀ C ε)
    (hc : 0 ≤ C) (h : Contacts d p q j) :
    VarLe (fun x => entropy (r.profile t x) - entropy (r.profile s x))
      ((C * (r.sound t)^3 + ε) + (C * (r.sound s)^3 + ε) +
        (UnitInteractions.totals d.event j).M) := by
  let neg := fun f => -moving f
  have flip (x : ℝ) : Jump.trace (jumps p neg) x = -Jump.trace (jumps p moving) x := by
    simp only [Jump.trace, jumps, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp [neg]
  apply VarLe.weaken (Jump.varLe (c := entropy (r.profile t 0) - entropy (r.profile s 0))
    (L := jumps q moving ++ jumps p neg ++ (List.range j).map (change d h.y)) ?_)
  · rw [Jump.total_append, Jump.total_append, changes_total]
    simp only [Jump.total, jumps, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
      neg, abs_neg]
    exact add_le_add (add_le_add (moving_sum hq hc) (moving_sum hp hc)) le_rfl
  · intro x hx
    rw [split_trace hp hx, split_trace hq hx, trace_append, trace_append, flip, ← h.trace hx]
    ring

/-! The mean over a unit period. Cut a motion at every interaction and
at every passage through the seam. Extrapolate the interior row to its
two endpoints, which need only agree with these profiles almost everywhere. -/

/-- Coordinate of the same front at a time offset h from the row. -/
def position (f : Front) (h : ℝ) := periodLift (f.x : Circle) + h * f.speed

def tail (f : Front) (h : ℝ) (g : State → ℝ) : ℝ → ℝ :=
  (Ioc (position f h) 1).indicator (fun _ => g f.right - g f.left)

/-- Between consecutive cuts, the same fronts translate with fixed
speeds. The common state at the seam cancels in the two step profiles. -/
structure Motion (r : OneStep.Run) (p : Row) (a t τ C : ℝ) : Prop where
  speed : ∀ i, |(p.front i).speed| ≤ C
  start : ∀ i, position (p.front i) (a-τ) ∈ Icc (0:ℝ) 1
  finish : ∀ i, position (p.front i) (t-τ) ∈ Icc (0:ℝ) 1
  sweep : ∀ g : State → ℝ, ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),
    g (r.profile t x) - g (r.profile a x) =
      ∑ i, (tail (p.front i) (t-τ) g x - tail (p.front i) (a-τ) g x)

private theorem tail_integrable (f : Front) (h : ℝ) :
    Integrable (tail f h entropy) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr integrableOn_const

private theorem tail_integral {f : Front} {h : ℝ} (hy : position f h ∈ Icc (0:ℝ) 1) :
    (∫ x in Ioc (0:ℝ) 1, tail f h entropy x) =
      (1 - position f h) * (entropy f.right - entropy f.left) := by
  rw [tail, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc hy.1 le_rfl),
    setIntegral_const, Real.volume_real_Ioc_of_le hy.2, smul_eq_mul]

private theorem entropy_integrable {u : Profile} (h : PeriodBV u) :
    IntervalIntegrable (fun x => entropy (u x)) volume 0 1 :=
  h.entropy_profile.2.2.intervalIntegrable (by rw [uIcc_of_le zero_le_one])

/-- The finite front version of the signed entropy balance, including
the speed perturbations and the nonphysical fronts. -/
theorem Motion.balance {τ : ℝ} (h : Motion r p a t τ C)
    (ha : PeriodBV (r.profile a)) (ht : PeriodBV (r.profile t)) :
    Budget.periodEntropy r.profile t - Budget.periodEntropy r.profile a =
      (t-a) * production p := by
  have hi (i : Fin p.m) : Integrable (fun x =>
      tail (p.front i) (t-τ) entropy x - tail (p.front i) (a-τ) entropy x)
      (volume.restrict (Ioc (0:ℝ) 1)) :=
    ((tail_integrable _ _).sub (tail_integrable _ _)).integrableOn
  rw [Budget.periodEntropy, Budget.periodEntropy, ← intervalIntegral.integral_sub
    (entropy_integrable ht) (entropy_integrable ha), intervalIntegral.integral_of_le zero_le_one,
    integral_congr_ae (h.sweep entropy), integral_finsetSum _ (fun i _ => hi i),
    production, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (tail_integrable _ _).integrableOn (tail_integrable _ _).integrableOn,
    tail_integral (h.finish i), tail_integral (h.start i)]
  unfold position
  ring

/-- Finite concatenation. One interior row per motion suffices. -/
inductive Flights (r : OneStep.Run) (P : ℝ → Row) (s C : ℝ) : ℝ → Prop where
  | nil : Flights r P s C s
  | snoc {a t τ : ℝ} (prev : Flights r P s C a) (mid : τ ∈ Ioo a t)
      (stop : t ≤ s+1) (motion : Motion r (P τ) a t τ C) : Flights r P s C t

variable {P : ℝ → Row}

private theorem row_bound (h : p.Represents r t x₀ C ε) (hc : 0 ≤ C)
    (cap : r.sound t ≤ b) : C * (r.sound t)^3 + ε ≤ C * b^3 + ε := by
  have hn : 0 ≤ r.sound t := by
    rw [← h.sound]
    exact Finset.sum_nonneg fun i _ => by rw [sound_eq]; exact abs_nonneg _
  gcongr

/-- The unit horizon charges at most one row bound for the mean.
No sum of nonphysical strengths along a vertical line is needed. -/
theorem Flights.mean (h : Flights r P s C t) (hc : 0 ≤ C)
    (rows : ∀ a ∈ Icc s (s+1), (P a).Represents r a x₀ C ε)
    (bv : ∀ a ∈ Icc s (s+1), PeriodBV (r.profile a))
    (cap : ∀ a ∈ Icc s (s+1), r.sound a ≤ b) :
    |Budget.periodEntropy r.profile t - Budget.periodEntropy r.profile s| ≤
      C * (C * b^3 + ε) := by
  let B := C * (C * b^3 + ε)
  have bound : t ∈ Icc s (s+1) ∧
      |Budget.periodEntropy r.profile t - Budget.periodEntropy r.profile s| ≤ (t-s)*B := by
    induction h with
    | nil => simp
    | @snoc a t τ prev mid stop motion ih =>
      have hat := mid.1.trans mid.2
      have ht : t ∈ Icc s (s+1) := ⟨ih.1.1.trans hat.le, stop⟩
      have hτ : τ ∈ Icc s (s+1) := ⟨ih.1.1.trans mid.1.le, mid.2.le.trans stop⟩
      have hr := rows τ hτ
      have rate : |production (P τ)| ≤ B := (production_le hr hc motion.speed).trans
        (mul_le_mul_of_nonneg_left (row_bound hr hc (cap τ hτ)) hc)
      refine ⟨ht, (abs_sub_le _ (Budget.periodEntropy r.profile a) _).trans ?_⟩
      rw [motion.balance (bv _ ih.1) (bv _ ht), abs_mul, abs_of_pos (sub_pos.mpr hat)]
      exact (add_le_add (mul_le_mul_of_nonneg_left rate (sub_nonneg.mpr hat.le))
        ih.2).trans_eq (by ring)
  have hs : s ∈ Icc s (s+1) := ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
  have hn := (Finset.sum_nonneg fun i _ => abs_nonneg _).trans
    ((moving_sum (rows s hs) hc).trans (row_bound (rows s hs) hc (cap s hs)))
  exact bound.2.trans (mul_le_of_le_one_left (mul_nonneg hc hn) (by linarith only [bound.1.2]))

/-! Passing to the representatives, including the jump set. -/

variable {u v u₀ : Profile} {η D B : ℝ}

/-- Sampling is prescribed only inside cells. In particular no bound on
the jump across a mesh node is included in the oscillation hypothesis. -/
structure Cells (u₀ u : Profile) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  sample : ∀ᵐ x : ℝ, ∃ a b y : ℝ, x ∈ Ioo a b ∧ y ∈ Ioo a b ∧ u x = u₀ y ∧
    eVariationOn u₀ (Ioo a b) ≤ ENNReal.ofReal η

/-- The sample controls every right trace, including at nodes. -/
theorem Cells.right (h : Cells u₀ u η) (hu₀ : PeriodBV u₀) (hu : PeriodBV u) (x : ℝ) :
    |entropy (u x) - entropy (u₀ x)| ≤ η := by
  have ae : ∀ᵐ y : ℝ, |entropy (u y) - entropy (u₀ y)| ≤ η := by
    filter_upwards [h.sample] with y hy
    obtain ⟨a,b,z,hy,hz,he,hv⟩ := hy
    have hd := (edist_le_ofReal h.nonneg).mp ((eVariationOn.edist_le u₀ hz hy).trans hv)
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    rw [he]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have dense : Dense {y | |entropy (u y) - entropy (u₀ y)| ≤ η} := Measure.dense_of_ae ae
  by_contra! bad
  have ht : Tendsto (fun y => |entropy (u y) - entropy (u₀ y)|) (𝓝[>] x)
      (𝓝 |entropy (u x) - entropy (u₀ x)|) :=
    (((hu.2.1 x).snd.snd.sub (hu₀.2.1 x).snd.snd).mono Ioi_subset_Ici_self).tendsto.abs
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.eventually_const_lt bad)
  obtain ⟨y,hy,hy'⟩ := dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hb)
  exact (show |entropy (u y) - entropy (u₀ y)| ≤ η from hy).not_gt (hsub hy')

/-- This uses limits from strictly below, even at the clamped endpoints. -/
theorem left_of_right (hv : PeriodBV v) (hu₀ : PeriodBV u₀)
    (h : ∀ x, |entropy (v x) - entropy (u₀ x)| ≤ B) (z x : ℝ) :
    |leftEntropy v z x - leftEntropy u₀ z x| ≤ B := by
  have hs : Continuous entropy := continuous_snd.comp continuous_snd
  let y := Localize.clampAt z (z+1) x
  exact le_of_tendsto (((hs.tendsto _).comp (Acoustic.tendsto_left hv y)).sub
    ((hs.tendsto _).comp (Acoustic.tendsto_left hu₀ y))).abs (Eventually.of_forall h)

theorem right_of_mean (hu₀ : PeriodBV u₀) (hu : PeriodBV u) (hv : PeriodBV v)
    (cells : Cells u₀ u η) (var : VarLe (fun x => entropy (v x) - entropy (u x)) D)
    (mean : |(∫ x in (0:ℝ)..1, entropy (v x)) - (∫ x in (0:ℝ)..1, entropy (u x))| ≤ B) :
    ∀ x, |entropy (v x) - entropy (u₀ x)| ≤ D + B + η := by
  rw [← intervalIntegral.integral_sub (entropy_integrable hv) (entropy_integrable hu)] at mean
  apply Limits.drift_of_mean (S := entropy ∘ v) (Sinit := entropy ∘ u) (S₀ := entropy ∘ u₀)
    (cells.right hu₀ hu) _ var ((entropy_integrable hv).sub (entropy_integrable hu)) mean
  intro x
  have hp : Function.Periodic (fun y => entropy (v y) - entropy (u y)) 1 :=
    fun y => by simp only [hv.1 y, hu.1 y]
  obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico₀ zero_lt_one x
  exact ⟨y,Ico_subset_Icc_self hy,he⟩

variable {Ω : Set State}

/-- The unit interaction lemma uses the three crossing schedules and
their packet replacements. Its signed change estimate controls even
a newly created contact on the last event of the prefix. -/
theorem contact_changes (scale : Scale b l c) (num : Constants L δ C c)
    (geo : Geometry r d Ω δ L C b l)
    (bound : ∀ i ≤ r.last, r.Fits (2*b) (2*l+b^2) i) (hj : j ≤ r.last) :
    (UnitInteractions.totals d.event j).M ≤ 64 * C^2 * (3*b)^3 := by
  have hb := scale.pos.le
  have hl := scale.nonneg
  rcases j.eq_zero_or_pos with he | hp
  · simp [he, UnitInteractions.totals]
    positivity
  have caps : ∀ i ≤ j, r.Fits (3*b) (3*l + 2*b^2) i :=
    fun i hi => OneStep.Run.widen hb hl (bound i (hi.trans hj))
  exact (geo.physical.estimates num (by positivity) (num.small scale) hj caps
    (fun i hi => geo.solve i (hi.trans_le hj) (caps i hi.le))
    (geo.motion j hj hp caps)).contactChange

/-- The cubic terms are two endpoint shock sums, the contact changes
and the time integral of the absolute production. -/
def cost (C b : ℝ) := (2+C) * (C * (2*b)^3) + 64 * C^2 * (3*b)^3

/-- Finite run estimate, with the sampling error separated from the
instantaneous nonphysical cap. The observation may be at stage zero. -/
theorem right (hu₀ : PeriodBV u₀) (ht : t ∈ Icc s (s+1)) (scale : Scale b l c)
    (num : Constants L δ C c) (geo : Geometry r d Ω δ L C b l)
    (bound : ∀ i ≤ r.last, r.Fits (2*b) (2*l+b^2) i)
    (rows : ∀ a ∈ Icc s (s+1), (P a).Represents r a x₀ C ε)
    (bv : ∀ a ∈ Icc s (s+1), PeriodBV (r.profile a))
    (cells : Cells u₀ (r.profile s) η) (flights : Flights r P s C t)
    (contacts : Contacts d (P s) (P t) (r.stage t)) (x : ℝ) :
    |entropy (r.profile t x) - entropy (u₀ x)| ≤ cost C b + (2+C)*ε + η := by
  have hc := zero_le_one.trans num.one
  have hs : s ∈ Icc s (s+1) := ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
  have hj (a : ℝ) : (r.stage a).val ≤ r.last := Nat.le_of_lt_succ (r.stage a).isLt
  have cap (a : ℝ) : r.sound a ≤ 2*b := (bound _ (hj a)).1
  have mean := flights.mean hc rows bv (fun a _ => cap a)
  have var := (variation (rows s hs) (rows t ht) hc contacts).weaken (add_le_add
    (add_le_add (row_bound (rows t ht) hc (cap t)) (row_bound (rows s hs) hc (cap s)))
    (contact_changes scale num geo bound (hj t)))
  exact (right_of_mean hu₀ (bv s hs) (bv t ht) cells var mean x).trans_eq (by
    unfold cost
    ring)

/-- The preliminary scale in RunInput leaves strict room for the
vanishing mesh errors. No additional factor on its error is necessary. -/
theorem cost_lt (num : Constants L δ C c) (hb : 0 < b) :
    cost C b < C * (coarse C * b)^3 := by
  have hc : 2 ≤ C := by linarith only [num.chart.one, num.chart.sq, num.solver]
  have hc' := zero_lt_two.trans_le hc
  have h₂ := mul_le_mul_of_nonneg_right hc hc'.le
  have h₅ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hc 5
  have h₇ := mul_le_mul_of_nonneg_left h₅ (sq_nonneg C)
  have h : (2+C) * (C * 2^3) + 64 * C^2 * 3^3 < C * (4*C^2)^3 := by
    linarith only [h₂, h₇, pow_pos hc' 2]
  unfold cost coarse
  exact (show _ = ((2+C) * (C * 2^3) + 64 * C^2 * 3^3) * b^3 by ring).trans_lt
    ((mul_lt_mul_of_pos_right h (pow_pos hb 3)).trans_eq (by ring))

/-- Extra geometry at an observation. The history whose crossing
schedules are used must also describe the stationary jumps of these
very rows. The sample and the motions concern the same profiles. -/
structure Observation (u₀ : Profile) (r : OneStep.Run) (P : ℝ → Row)
    (Ω : Set State) (δ L C b l s t η : ℝ) : Prop where
  cells : Cells u₀ (r.profile s) η
  flights : Flights r P s C t
  history : ∃ d, Geometry r d Ω δ L C b l ∧ Nonempty (Contacts d (P s) (P t) (r.stage t))

variable {G : Gas} {base : State} {line : Localize.LineSolver G base}

/-- The left trace inequality for a single approximation. -/
theorem Observation.left (h : Observation u₀ r P Ω δ L C b l s t η)
    (hu₀ : PeriodBV u₀) (ht : t ∈ Icc s (s+1))
    (scale : Scale b l c) (num : Constants L δ C c)
    (bound : ∀ i ≤ r.last, r.Fits (2*b) (2*l+b^2) i)
    (path : RunInput.Path line r P s C ε) (z x : ℝ) :
    |leftEntropy (r.profile t) z x - leftEntropy u₀ z x| ≤ cost C b + (2+C)*ε + η := by
  have bv (a : ℝ) (ha : a ∈ Icc s (s+1)) : PeriodBV (r.profile a) := by
    have hi : a-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ha.1, by linarith only [ha.2]⟩
    simpa only [add_sub_cancel] using (path.small _ hi).1
  obtain ⟨d,geo,⟨contacts⟩⟩ := h.history
  exact left_of_right (bv t ht) hu₀
    (right hu₀ ht scale num geo bound path.rows bv h.cells h.flights contacts) z x

variable {R : ℕ → OneStep.Run} {row : ℕ → ℝ → Row} {err mesh : ℕ → ℝ} {H k : ℝ}

/-- The same index threshold works for every lift and every point.
The error in the path may also be used as the final error envelope. -/
theorem drift (hu₀ : PeriodBV u₀) (ht : t ∈ Icc s (s+1))
    (scale : Scale b l c) (num : Constants L δ C c) (bound : Bounded R b l)
    (paths : ∀ᶠ n in atTop, RunInput.Path line (R n) (row n) s C (err n))
    (he : Tendsto err atTop (𝓝 0)) (hm : Tendsto mesh atTop (𝓝 0))
    (obs : ∀ᶠ n in atTop, Observation u₀ (R n) (row n) Ω δ L C b l s t (mesh n))
    (room : cost C b < C * H^3) :
    ∀ᶠ n in atTop, ∀ z x, |leftEntropy ((R n).profile t) z x - leftEntropy u₀ z x| ≤
      C * H^3 + err n := by
  have lim : Tendsto (fun n => cost C b + (1+C)*err n + mesh n) atTop (𝓝 (cost C b)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := cost C b) |>.add (he.const_mul (1+C))).add hm
  filter_upwards [paths, bound, obs, lim.eventually_lt_const room] with n path hn data small
  intro z x
  refine (data.left hu₀ ht scale num hn path z x).trans ?_
  linarith only [small]

/-- Exactly the drift field of RunInput.CutData for the preliminary
scale used by RunInput.comparison. It also holds after any cofinal
subsequence by applying Tendsto.eventually. -/
theorem cut_drift (hu₀ : PeriodBV u₀) (ht : t ∈ Icc s (s+1))
    (labels : PrefixLink.Tracking R err a k b l c Ω δ L C) (bound : Bounded R b l)
    (paths : ∀ᶠ n in atTop, RunInput.Path line (R n) (row n) s C (err n))
    (hm : Tendsto mesh atTop (𝓝 0))
    (obs : ∀ᶠ n in atTop, Observation u₀ (R n) (row n) Ω δ L C b l s t (mesh n)) (z : ℝ) :
    ∀ᶠ n in atTop, ∀ x, |leftEntropy ((R n).profile t) z x - leftEntropy u₀ z x| ≤
      C * (coarse C * b)^3 + err n :=
  (drift hu₀ ht labels.scale labels.constants bound paths labels.vanish hm obs
    (cost_lt labels.constants labels.scale.pos)).mono fun _ h => h z

end Drift
end PeriodicEuler
end
end
