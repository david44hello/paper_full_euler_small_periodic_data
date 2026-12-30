-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Euler
public import PeriodicEuler.Merges
public import PeriodicEuler.LSC

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace EntropyStep

set_option autoImplicit false

/-! Lemma 4.8 after the assignment to maximal strips. The two families
share a bound W for eligible strip cubes and a linear mass cap per family.
All lists count occurrences, including repeated interactions. -/

/-- The two product coefficients include the small contact and sound
bounds, respectively. The mass cap includes the constant in the estimate
for disjoint strips. The dense coefficient compares W to the sampled CC. -/
structure Factors where
  contact : ℝ
  opposite : ℝ
  massCap : ℝ
  jump : ℝ
  defect : ℝ
  dense : ℝ
  contact_nonneg : 0 ≤ contact
  opposite_nonneg : 0 ≤ opposite
  jump_nonneg : 0 ≤ jump
  dense_nonneg : 0 ≤ dense

/-- The wave in the strip is the second argument. -/
def crossing (a b : ℝ) : ℝ := |a| * |b| ^ 3

/-- One contact change per interaction, including the birth of a contact. -/
inductive Interaction where
  | contact (k b : ℝ)
  | opposite (a b : ℝ)
  | same (x y : ℝ)

def Interaction.cost : Interaction → ℝ
  | .contact k b => crossing k b
  | .opposite a b => |a * b| * (a ^ 2 + b ^ 2)
  | .same x y => Merges.cost x y

theorem split_opposite (a b : ℝ) :
    (Interaction.opposite a b).cost = crossing a b + crossing b a := by
  simp only [Interaction.cost, crossing, abs_mul]
  rw [← sq_abs a, ← sq_abs b]
  ring

/-- Costs as assigned to strips. Only an opposite-family interaction
contributes to two strips, once with each orientation. -/
def Interaction.allocated : Interaction → ℝ
  | .contact k b => crossing k b
  | .opposite a b => crossing a b + crossing b a
  | .same x y => Merges.cost x y

theorem Interaction.cost_eq (e : Interaction) : e.cost = e.allocated := by
  cases e with
  | opposite a b => exact split_opposite a b
  | _ => rfl

/-- An occurrence is (other strength, strength in this strip). -/
abbrev Crossings := List (ℝ × ℝ)

def products (L : Crossings) : ℝ := (L.map fun p => |p.1 * p.2|).sum

def charges (L : Crossings) : ℝ := (L.map fun p => crossing p.1 p.2).sum

structure ProductBound (L : Crossings) (M P : ℝ) : Prop where
  wave : ∀ p ∈ L, |p.2| ≤ M
  product : products L ≤ P * M

theorem ProductBound.cubic {L : Crossings} {M P : ℝ} (h : ProductBound L M P) :
    charges L ≤ P * M ^ 3 := by
  have lift (l : Crossings) (hw : ∀ p ∈ l, |p.2| ≤ M) :
      charges l ≤ M ^ 2 * products l := by
    induction l with
    | nil => simp [charges, products]
    | cons p l ih =>
      simp only [charges, products, List.map_cons, List.sum_cons, mul_add]
      refine add_le_add ?_ (ih fun q hq => hw q (List.mem_cons_of_mem _ hq))
      calc
        crossing p.1 p.2 = |p.2| ^ 2 * |p.1 * p.2| := by
          rw [abs_mul]
          unfold crossing
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hw p (by simp)) _) (abs_nonneg _)
  exact (lift L h.wave).trans ((mul_le_mul_of_nonneg_left h.product
    (sq_nonneg M)).trans_eq (by ring))

/-- The multiset is the last trace inside the strip. If the strip ends
in a cancellation, its last incoming pair costs a formal exact merge,
without counting the terminal point in the source. -/
inductive History (M : ℝ) : Multiset ℝ → ℝ → Prop where
  | finish {u v : Multiset ℝ} {c p : ℝ} (steps : Merges.Chain u v c p)
      (cap : Merges.mass u + p ≤ M) : History M v c
  | cancel {u v : Multiset ℝ} {x y c p : ℝ}
      (steps : Merges.Chain u (x ::ₘ y ::ₘ v) c p) (cap : Merges.mass u + p ≤ M)
      (sign : ¬ (0 < x ∧ 0 < y)) :
      History M (x ::ₘ y ::ₘ v) (c + Merges.cost x y)

theorem History.bounds {M c : ℝ} {v : Multiset ℝ} (h : History M v c) :
    Merges.mass v ≤ M ∧ c ≤ M ^ 3 := by
  cases h with
  | finish a hm => exact ⟨(a.telescope hm).1.trans hm, a.cost_le_cube hm⟩
  | cancel a hm hs => exact ⟨(a.telescope hm).1.trans hm, a.with_terminal hm hs⟩

variable {k : Factors} {ε W : ℝ}

structure Strip (k : Factors) where
  M : ℝ
  last : Multiset ℝ
  same : ℝ
  contacts : Crossings
  opposite : Crossings
  history : History M last same
  contacts_bound : ProductBound contacts M k.contact
  opposite_bound : ProductBound opposite M k.opposite

def Strip.created (p : Strip k) := p.same + charges p.contacts + charges p.opposite

theorem Strip.nonneg (p : Strip k) : 0 ≤ p.M :=
  (Merges.mass_nonneg p.last).trans p.history.bounds.1

/-- A strip that died early may overcount final shocks. This is harmless. -/
theorem Strip.bound (p : Strip k) :
    Merges.shocks p.last + p.created ≤ (2 + k.contact + k.opposite) * p.M ^ 3 := by
  obtain ⟨hm, hc⟩ := p.history.bounds
  have hs := (Merges.shocks_le_cube p.last).trans
    (pow_le_pow_left₀ (Merges.mass_nonneg _) hm 3)
  unfold created
  linarith only [hs, hc, p.contacts_bound.cubic, p.opposite_bound.cubic]

/-- One disjoint family of maximal point strips. Only the subfamily
above the cutoff enters the definition of W. -/
structure Family (k : Factors) (ε W : ℝ) where
  Index : Type
  I : Finset Index
  strip : Index → Strip k
  linear : ∑ i ∈ I, (strip i).M ≤ k.massCap
  eligible : ∑ i ∈ I.filter (fun i => Real.sqrt ε ≤ (strip i).M), (strip i).M ^ 3 ≤ W

namespace Family

variable (f : Family k ε W)

def shocks := ∑ i ∈ f.I, Merges.shocks (f.strip i).last

def created := ∑ i ∈ f.I, (f.strip i).created

theorem cubes (he : 0 ≤ ε) :
    ∑ i ∈ f.I, (f.strip i).M ^ 3 ≤ W + ε * k.massCap := by
  calc
    _ ≤ ∑ i ∈ f.I, ((if Real.sqrt ε ≤ (f.strip i).M then (f.strip i).M ^ 3 else 0) +
        ε * (f.strip i).M) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm := (f.strip i).nonneg
      split
      · exact le_add_of_nonneg_right (mul_nonneg he hm)
      · next h =>
        rw [zero_add, pow_succ]
        exact mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ hm (le_of_not_ge h) 2).trans_eq (Real.sq_sqrt he)) hm
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum]
      exact add_le_add f.eligible (mul_le_mul_of_nonneg_left f.linear he)

theorem bound (he : 0 ≤ ε) :
    f.shocks + f.created ≤ (2 + k.contact + k.opposite) * (W + ε * k.massCap) := by
  unfold shocks created
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun i _ => (f.strip i).bound).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (f.cubes he)
    (add_nonneg (add_nonneg (by norm_num) k.contact_nonneg) k.opposite_nonneg)

end Family

/-- Signed jumps in the difference of the two entropy traces. Represent
the periodic seam by the jump at 1. No ordering of the jumps is needed. -/
structure Jump where
  pos : ℝ
  change : ℝ

namespace Jump

def total (L : List Jump) : ℝ := (L.map fun j => |j.change|).sum

def trace (L : List Jump) (x : ℝ) : ℝ :=
  (L.map fun j => if j.pos ≤ x then j.change else 0).sum

private def spent (L : List Jump) (x : ℝ) : ℝ :=
  (L.map fun j => if j.pos ≤ x then |j.change| else 0).sum

private theorem spent_bounds (L : List Jump) (x : ℝ) :
    0 ≤ spent L x ∧ spent L x ≤ total L := by
  induction L with
  | nil => simp [spent, total]
  | cons j L ih =>
    simp only [spent, total, List.map_cons, List.sum_cons]
    refine ⟨add_nonneg ?_ ih.1, add_le_add ?_ ih.2⟩ <;> split <;>
      first | exact le_rfl | exact abs_nonneg _

private theorem increment (L : List Jump) {x y : ℝ} (h : x ≤ y) :
    |trace L y - trace L x| ≤ spent L y - spent L x := by
  induction L with
  | nil => simp [trace, spent]
  | cons j L ih =>
    simp only [trace, spent, List.map_cons, List.sum_cons, add_sub_add_comm]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    by_cases hj : j.pos ≤ x
    · simp [hj, hj.trans h]
    by_cases hj' : j.pos ≤ y <;> simp [hj, hj']

/-- The nondecreasing sum of absolute jumps pays for every partition.
In particular several changes of one stationary contact may coincide. -/
theorem varLe {F : ℝ → ℝ} {c : ℝ} {L : List Jump}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, F x = c + trace L x) : VarLe F (total L) := by
  refine ⟨(spent_bounds L 0).1.trans (spent_bounds L 0).2, ?_⟩
  apply iSup_le
  rintro ⟨n, u, hu, hs⟩
  have step (i : ℕ) := increment L (hu (Nat.le_succ i))
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal
        (spent L (u (i + 1)) - spent L (u i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [edist_dist, Real.dist_eq, h _ (hs _), h _ (hs _), add_sub_add_left_eq_sub]
      exact ENNReal.ofReal_le_ofReal (step i)
    _ = ENNReal.ofReal (spent L (u n) - spent L (u 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (abs_nonneg _).trans (step i)),
        Finset.sum_range_sub (fun i => spent L (u i))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      ((sub_le_self _ (spent_bounds L _).1).trans (spent_bounds L _).2)

/-- Local jump law and assignment of its incoming cost to the budget.
For opposite waves the cost is split by `split_opposite`. -/
structure Charged {α : Type} (L : List (Jump × α)) (cost : α → ℝ) (J budget : ℝ) : Prop where
  each : ∀ e ∈ L, |e.1.change| ≤ J * cost e.2
  assigned : (L.map fun e => cost e.2).sum ≤ budget

theorem Charged.bound {α : Type} {L : List (Jump × α)} {cost : α → ℝ} {J b : ℝ}
    (h : Charged L cost J b) (hJ : 0 ≤ J) : total (L.map Prod.fst) ≤ J * b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.assigned hJ)
  have he := h.each
  clear h
  induction L with
  | nil => simp [total]
  | cons e L ih =>
    simp only [total, List.map_cons, List.sum_cons, mul_add]
    exact add_le_add (he e (by simp)) (ih fun q hq => he q (List.mem_cons_of_mem _ hq))

theorem total_append (L R : List Jump) : total (L ++ R) = total L + total R := by
  simp [total]

end Jump

/-- One run at a time away from interactions. The initial shock jumps
enter with a minus sign in the trace. Stationary contacts enter only
through their signed changes. The sampled shock cubes are covered by
the sampled concentration cc at threshold 2B. -/
structure Run (k : Factors) (ε W cc : ℝ) (F : ℝ → ℝ) where
  w : Family k ε W
  z : Family k ε W
  initial : List (Jump × ℝ)
  final : List (Jump × ℝ)
  changes : List (Jump × Interaction)
  noise : List Jump
  sampled : Jump.Charged initial (fun x => |x| ^ 3) k.jump cc
  terminal : Jump.Charged final (fun x => |x| ^ 3) k.jump (w.shocks + z.shocks)
  changeLaw : ∀ e ∈ changes, |e.1.change| ≤ k.jump * e.2.cost
  assignment : (changes.map fun e => e.2.allocated).sum ≤ w.created + z.created
  nonphysical : Jump.total noise ≤ k.defect * ε
  decomposition : ∃ c, ∀ x ∈ Icc (0 : ℝ) 1, F x = c + Jump.trace
    (initial.map Prod.fst ++ final.map Prod.fst ++ changes.map Prod.fst ++ noise) x

private theorem enlarge {F : ℝ → ℝ} {a b : ℝ} (h : VarLe F a) (hab : a ≤ b) :
    VarLe F b :=
  ⟨h.1.trans hab, h.2.trans (ENNReal.ofReal_le_ofReal hab)⟩

variable {cc : ℝ} {F : ℝ → ℝ}

/-- Use the local interaction estimate before splitting opposite-family
costs between their two incident strips. -/
theorem Run.contacts (u : Run k ε W cc F) :
    Jump.Charged u.changes Interaction.allocated k.jump (u.w.created + u.z.created) := by
  refine ⟨fun e he => ?_, u.assignment⟩
  rw [← Interaction.cost_eq]
  exact u.changeLaw e he

/-- The finite estimate before applying the dense-strip bound. Each
family contributes W once, including both final shocks and interactions. -/
theorem Run.varLe (u : Run k ε W cc F) (he : 0 ≤ ε) :
    VarLe F (k.jump * (cc + 2 * (2 + k.contact + k.opposite) * (W + ε * k.massCap)) +
      k.defect * ε) := by
  obtain ⟨c, h⟩ := u.decomposition
  apply enlarge (Jump.varLe h)
  simp only [Jump.total_append]
  have hJ := k.jump_nonneg
  refine add_le_add ?_ u.nonphysical
  refine (add_le_add (add_le_add (u.sampled.bound hJ) (u.terminal.bound hJ))
    (u.contacts.bound hJ)).trans ?_
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hJ
  linarith only [u.w.bound he, u.z.bound he]

def Factors.coeff (k : Factors) : ℝ :=
  k.jump * (1 + 2 * (2 + k.contact + k.opposite) * k.dense)

def Factors.error (k : Factors) : ℝ :=
  k.jump * 2 * (2 + k.contact + k.opposite) * k.massCap + k.defect

theorem Factors.coeff_nonneg (k : Factors) : 0 ≤ k.coeff := by
  have hc := k.contact_nonneg
  have ho := k.opposite_nonneg
  have hd := k.dense_nonneg
  unfold coeff
  exact mul_nonneg k.jump_nonneg (by positivity)

/-- Lemma 4.4 supplies hd. The restart error in cc may have a different
rate of decay from the mesh parameter. -/
theorem Run.restart (u : Run k ε W cc F) (he : 0 ≤ ε) (hd : W ≤ k.dense * cc)
    {b : ℝ} (hb : cc ≤ b) : VarLe F (k.coeff * b + k.error * ε) := by
  apply enlarge (u.varLe he)
  have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ k.jump * 2 * (2 + k.contact + k.opposite)
    from mul_nonneg (mul_nonneg k.jump_nonneg (by norm_num))
      (add_nonneg (add_nonneg (by norm_num) k.contact_nonneg) k.opposite_nonneg))
  have h' := mul_le_mul_of_nonneg_left hb k.coeff_nonneg
  unfold Factors.coeff at h' ⊢
  unfold Factors.error
  linarith only [h, h']

/-- Extract a common subsequence at the two times. The estimates may
hold only eventually, with bounds converging to b. -/
theorem sub_limit {v w : ℕ → Profile} {u z : Profile} {q : ℕ → ℝ} {b : ℝ}
    (hu : PeriodBV u) (hz : PeriodBV z)
    (hp : ∀ n, Function.Periodic (v n) 1 ∧ Function.Periodic (w n) 1)
    (hv : TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1)) v atTop u)
    (hw : TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1)) w atTop z)
    (hq : Tendsto q atTop (𝓝 b))
    (hb : ∀ᶠ n in atTop, VarLe (entropy ∘ v n - entropy ∘ w n) (q n)) :
    VarLe (entropy ∘ u - entropy ∘ z) b := by
  obtain ⟨φ, hφ, hv'⟩ := hv.exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hw'⟩ := (hw.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  let σ := φ ∘ ψ
  have hσ : Tendsto σ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  let D (n : ℕ) := entropy ∘ v (σ n) - entropy ∘ w (σ n)
  have hD (n : ℕ) : Function.Periodic (D n) 1 := fun x =>
    congrArg₂ (· - ·) (congrArg entropy ((hp (σ n)).1 x)) (congrArg entropy ((hp (σ n)).2 x))
  have hd : Function.Periodic (entropy ∘ u - entropy ∘ z) 1 := fun x =>
    congrArg₂ (· - ·) (congrArg entropy (hu.1 x)) (congrArg entropy (hz.1 x))
  have hline := ae_tendsto_of_periodic_Icc (F := D) (Eventually.of_forall hD) hd (by
    have hc : Continuous entropy := continuous_snd.comp continuous_snd
    filter_upwards [hv', hw'] with x hx hy
    exact ((hc.tendsto _).comp (hx.comp hψ.tendsto_atTop)).sub ((hc.tendsto _).comp hy))
  refine ⟨ge_of_tendsto hq (hb.mono fun _ h => h.1), ?_⟩
  have hlim := eVariationOn_le_liminf_of_ae_tendsto hD
    (fun x => (hu.2.1 x).snd.snd.sub (hz.2.1 x).snd.snd) hline
  have hq' := ENNReal.tendsto_ofReal (hq.comp hσ)
  exact hlim.trans ((liminf_le_liminf ((hσ.eventually hb).mono fun _ h => h.2)).trans_eq
    hq'.liminf_eq)

variable {U : Flow} {g : ℝ → ℝ} {s r : ℝ}
  {V : ℕ → Flow} {mesh budget sample err : ℕ → ℝ}

/-- At a time avoiding the interactions of the runs. Here sample is
CC at 2B for sampled data, budget is W, and g s is the exact CC at B.
Only the one-sided comparison from restart is used. -/
theorem of_runs (hr : PeriodBV (U r)) (hs : PeriodBV (U s))
    (hp : ∀ n, Function.Periodic (V n r) 1 ∧ Function.Periodic (V n s) 1)
    (hvr : TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1))
      (fun n => V n r) atTop (U r))
    (hvs : TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1))
      (fun n => V n s) atTop (U s))
    (hm : Tendsto mesh atTop (𝓝 0)) (he : ∀ᶠ n in atTop, 0 ≤ mesh n)
    (hd : ∀ᶠ n in atTop, budget n ≤ k.dense * sample n)
    (herr : Tendsto err atTop (𝓝 0))
    (hrestart : ∀ᶠ n in atTop, sample n ≤ g s + err n)
    (hrun : ∀ᶠ n in atTop, Nonempty (Run k (mesh n) (budget n) (sample n)
      (field (V n) entropy r - field (V n) entropy s))) :
    VarLe (field U entropy r - field U entropy s) (k.coeff * g s) := by
  have hq : Tendsto (fun n => k.coeff * (g s + err n) + k.error * mesh n)
      atTop (𝓝 (k.coeff * g s)) := by
    simpa using ((herr.const_add (g s)).const_mul k.coeff).add (hm.const_mul k.error)
  apply sub_limit hr hs hp hvr hvs hq
  filter_upwards [he, hd, hrestart, hrun] with n hn hd' hr' h
  obtain ⟨u⟩ := h
  exact u.restart hn hd' hr'

end EntropyStep

/-- Lemma 4.8 for every time of the short step, given the assigned runs.
The bound needs the interaction accounting only at almost every interior
time. Approaching from the left covers the right endpoint as well. -/
theorem entropy_step {U : Flow} {g : ℝ → ℝ} {s θ C : ℝ} {k : EntropyStep.Factors}
    {V : ℕ → Flow} {mesh budget sample err : ℕ → ℝ}
    (hC : k.coeff ≤ C) (hg : 0 ≤ g s)
    (hbv : ∀ t ∈ Icc s (s + θ), PeriodBV (U t))
    (hc : ∀ t ∈ Ioc s (s + θ), Tendsto (fun a =>
      eLpNorm (field U entropy a - field U entropy t) 1 (volume.restrict (Icc (0 : ℝ) 1)))
      (𝓝[<] t) (𝓝 0))
    (hp : ∀ t ∈ Icc s (s + θ), ∀ n, Function.Periodic (V n t) 1)
    (hv : ∀ t ∈ Icc s (s + θ), TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1))
      (fun n => V n t) atTop (U t))
    (hm : Tendsto mesh atTop (𝓝 0)) (he : ∀ᶠ n in atTop, 0 ≤ mesh n)
    (hd : ∀ᶠ n in atTop, budget n ≤ k.dense * sample n)
    (herr : Tendsto err atTop (𝓝 0)) (hrestart : ∀ᶠ n in atTop, sample n ≤ g s + err n)
    (hruns : ∀ᵐ t : ℝ, t ∈ Ioo s (s + θ) → ∀ᶠ n in atTop,
      Nonempty (EntropyStep.Run k (mesh n) (budget n) (sample n)
        (field (V n) entropy t - field (V n) entropy s)))
    (r : ℝ) (hr : r ∈ Icc s (s + θ)) :
    VarLe (field U entropy r - field U entropy s) (C * g s) := by
  have hs : s ∈ Icc s (s + θ) := ⟨le_rfl, hr.1.trans hr.2⟩
  rcases hr.1.eq_or_lt with h | hsr
  · rw [← h, sub_self]
    exact ⟨mul_nonneg (k.coeff_nonneg.trans hC) hg, by simp [Pi.zero_def, variation_const]⟩
  have often : ∃ᶠ t in 𝓝[<] r, t ∈ Icc s (s + θ) ∧
      VarLe (field U entropy t - field U entropy s) (C * g s) := by
    rw [(nhdsLT_basis r).frequently_iff]
    intro x hx
    obtain ⟨t, ⟨ht, htr⟩, run⟩ := exists_good_time (max_lt hx hsr) hruns
    have hi : t ∈ Ioo s (s + θ) := ⟨(max_lt_iff.mp ht).2, htr.trans_le hr.2⟩
    have ht' := Ioo_subset_Icc_self hi
    refine ⟨t, ⟨(max_lt_iff.mp ht).1, htr⟩, ht', ?_⟩
    exact EntropyStep.enlarge (EntropyStep.of_runs (hbv t ht') (hbv s hs)
      (fun n => ⟨hp t ht' n, hp s hs n⟩) (hv t ht') (hv s hs) hm he hd herr hrestart (run hi))
      (mul_le_mul_of_nonneg_right hC hg)
  obtain ⟨t, ht, hgood⟩ := exists_seq_forall_of_frequently often
  have hconv : TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1))
      (field U entropy) (𝓝[<] r) (field U entropy r) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hc r ⟨hsr, hr.2⟩)
  obtain ⟨φ, _, hae⟩ := (hconv.comp ht).exists_seq_tendsto_ae
  have hper (n : ℕ) : Function.Periodic (field U entropy (t (φ n))) 1 :=
    (hbv _ (hgood (φ n)).1).1.comp entropy
  have hline := ae_tendsto_of_periodic_Icc (F := fun n => field U entropy (t (φ n)))
    (Eventually.of_forall hper) ((hbv _ hr).1.comp entropy) hae
  refine varLe_of_ae_tendsto (F := fun n => field U entropy (t (φ n)) - field U entropy s)
    (fun n x => congrArg₂ (· - ·) (hper n x) (congrArg entropy ((hbv _ hs).1 x)))
    (fun x => ((hbv _ hr).2.1 x).snd.snd.sub ((hbv _ hs).2.1 x).snd.snd) ?_
    (fun n => (hgood (φ n)).2)
  filter_upwards [hline] with x hx
  exact hx.sub tendsto_const_nhds

end PeriodicEuler
end
end
