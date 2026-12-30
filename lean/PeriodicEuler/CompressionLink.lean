-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Waves
public import PeriodicEuler.LongSources
public import PeriodicEuler.Rare

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace PeriodicEuler
namespace CompressionLink

set_option autoImplicit false

/-! The four budgets in Theorem 4.1. The same short-step estimates apply
to the backward strips used for rarefactions and the forward strips of
the middle blocks and final cells. Only the latter two families retain
an approximation error in the compression run. -/

/-- M bounds five times the number of steps, Bstar is the short-strip
density and C is the common short-step constant. H bounds the summed
rarefaction estimate and the terminal width estimate. -/
structure Constants where
  M : ℝ
  Bstar : ℝ
  C : ℝ
  H : ℝ
  count : 0 ≤ M
  density : 0 ≤ Bstar
  step : 0 ≤ C
  one : 1 ≤ H

namespace Constants

variable (c : Constants)

def threshold := c.M * (max c.C 4 * c.Bstar)
def longCoeff := c.M ^ 4 * (max c.C 64 * c.C)

/-- The larger of the two required coefficients is the one from Lemma 4.6. -/
def coeff := (2 * c.H) ^ 3 * c.longCoeff + (16 * c.H ^ 2 * c.threshold) ^ 3

theorem threshold_nonneg : 0 ≤ c.threshold :=
  mul_nonneg c.count (mul_nonneg (c.step.trans (le_max_left _ _)) c.density)

theorem longCoeff_nonneg : 0 ≤ c.longCoeff :=
  mul_nonneg (by positivity) (mul_nonneg (c.step.trans (le_max_left _ _)) c.step)

theorem longCoeff_le : c.longCoeff ≤ c.coeff := by
  have h : (1 : ℝ) ≤ (2 * c.H) ^ 3 := one_le_pow₀ (by linarith only [c.one])
  exact (le_mul_of_one_le_left c.longCoeff_nonneg h).trans
    (le_add_of_nonneg_right (pow_nonneg (mul_nonneg (by positivity) c.threshold_nonneg) _))

/-- One smallness choice, uniform in both rarefaction thresholds. -/
structure Small (B κ : ℝ) : Prop where
  nonneg : 0 ≤ κ
  weight : 4 * κ ≤ 1
  rare : ∀ b : ℝ, 8 * c.H ≤ b → RareParameters b B c.H c.threshold κ

theorem eventually_small (B : ℝ) : ∀ᶠ κ in 𝓝[≥] (0 : ℝ), c.Small B κ := by
  have h : ∀ᶠ κ in 𝓝[≥] (0 : ℝ), κ ≤ 1 / 4 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h, rare_parameters_small B c.one c.threshold_nonneg]
    with κ hκ h4 hr
  exact ⟨hκ, by linarith only [h4], hr⟩

/-- A bound for the two approximation losses, uniform for subfamilies
of the fixed test family. The first loss comes from restart. -/
def loss {ι : Type*} (J : Finset ι) (κ cut e : ℝ) :=
  LongSources.error J c.M cut (max c.C 64 * c.C * κ ^ 3 * e)

theorem eventually_loss {ι τ : Type*} {l : Filter τ} {cut e : τ → ℝ}
    (J : Finset ι) (κ : ℝ) {E : ℝ} (hE : 0 < E)
    (hc : Tendsto cut l (𝓝 0)) (he : Tendsto e l (𝓝 0)) :
    ∀ᶠ t in l, 0 ≤ cut t → ∀ s ⊆ J, c.loss s κ (cut t) (e t) ≤ E := by
  have ht : Tendsto (fun t => c.loss J κ (cut t) (e t)) l (𝓝 0) := by
    apply LongSources.tendsto_error J c.M hc
    simpa using he.const_mul (max c.C 64 * c.C * κ ^ 3)
  filter_upwards [ht.eventually (eventually_le_nhds hE)] with t h
  intro hcut s hs
  refine le_trans ?_ h
  unfold loss LongSources.error
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card hs) (pow_nonneg (mul_nonneg c.count hcut) _))

end Constants

variable {ι : Type*} {c : Constants} {s : Finset ι} {D S : ι → ℝ}
    {B κ G E P ρ : ℝ}

/-- Data from the short runs underlying one disjoint family. The estimates
include the row tests at each time side and the comparison of the sampled
concentration with its value at the good time. -/
structure Steps (c : Constants) (s : Finset ι) (D S : ι → ℝ) (κ G E : ℝ) where
  N : ℕ
  step : Fin N → LongSources.Step ι
  cut : ℝ
  e : ℝ
  count : 5 * (N : ℝ) ≤ c.M
  width : ∀ j ∈ s, 0 ≤ D j
  source : ∀ j ∈ s, S j = ∑ i, (step i).mass j
  mesh : 0 ≤ cut
  restart : 0 ≤ e
  fine : c.loss s κ cut e ≤ E
  estimates : ∀ i, (step i).Estimates s D c.Bstar κ c.C G cut e

namespace Steps

variable (a : Steps c s D S κ G E)
include a

theorem nonneg (h : c.Small B κ) : ∀ j ∈ s, 0 ≤ S j :=
  (LongSources.Rows.ofSteps a.count a.width a.source c.density c.step
    h.nonneg h.weight a.mesh a.estimates).mass_nonneg

/-- Lemma 4.5, including both the cutoff and the restart error. -/
theorem budget (h : c.Small B κ) (hG : 0 ≤ G) :
    Compression.Budget s D S (c.threshold * κ) (c.longCoeff * κ ^ 3 * G + E) := by
  intro t ht hd
  have hl := LongSources.long_sources_of_steps a.count a.width a.source c.density
    c.step h.nonneg h.weight a.mesh (add_nonneg hG a.restart) a.estimates ht hd
  refine hl.trans (le_trans (le_of_eq ?_) (add_le_add le_rfl a.fine))
  unfold Constants.loss Constants.longCoeff LongSources.error
  ring

/-- The compression scale may use a stronger width test. -/
theorem budget_le (h : c.Small B κ) (hG : 0 ≤ G)
    (hρ : c.threshold * κ ≤ ρ) (hP : c.coeff ≤ P) :
    Compression.Budget s D S ρ (P * κ ^ 3 * G + E) := by
  intro t ht hd
  refine (a.budget h hG t ht fun i hi =>
    (mul_le_mul_of_nonneg_right hρ (a.width i (ht hi))).trans (hd i hi)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (c.longCoeff_le.trans hP) (pow_nonneg h.nonneg _)) hG) le_rfl

end Steps

variable {μ ν : WaveMass} {b R : ℝ}

/-- Total mass on a disjoint family of arcs in one period. -/
theorem amount_le_size (ν : WaveMass) (t : Finset Arc)
    (ht : (t : Set Arc).PairwiseDisjoint Arc.carrier) :
    ∑ i ∈ t, WaveMass.amount ν i ≤ WaveMass.size ν :=
  sum_measureReal_le_measureReal_univ (fun i _ => i.measurable) ht

private theorem positive_sum (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, x i ^ 3 = ∑ i ∈ s with 0 < x i, x i ^ 3 := by
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro i hi hn
  have hz : x i = 0 := le_antisymm (not_lt.mp fun h => hn (mem_filter.mpr ⟨hi, h⟩)) (hx i hi)
  simp [hz]

/-- Only the positive-mass labels need be injective. In particular empty
cells can occur more than once in the initial partition. -/
private theorem arc_image [DecidableEq Arc] {f : ι → Arc}
    (hd : (s : Set ι).PairwiseDisjoint (fun i => (f i).carrier))
    (hp : ∀ i ∈ s, 0 < WaveMass.amount ν (f i)) :
    (↑(s.image f) : Set Arc).PairwiseDisjoint Arc.carrier ∧
      ∑ i ∈ s, WaveMass.amount ν (f i) ^ 3 =
        ∑ j ∈ s.image f, WaveMass.amount ν j ^ 3 := by
  constructor
  · rw [coe_image]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
    exact hd hi hj fun he => hne (congrArg f he)
  · symm
    apply sum_image
    intro i hi j hj he
    by_contra hne
    have hdisj := hd hi hj hne
    change Disjoint (f i).carrier (f j).carrier at hdisj
    rw [← he, disjoint_self] at hdisj
    have hzero : (f i).carrier = ∅ := hdisj
    have := hp i hi
    simp [WaveMass.amount, hzero] at this

/-- Pull back concentration at the exact threshold along an indexed
disjoint family. Lengths and masses only need to agree on that family. -/
theorem budget_of_arcs {f : ι → Arc} {d v : ι → ℝ}
    (hs : (s : Set ι).PairwiseDisjoint (fun i => (f i).carrier))
    (hlen : ∀ i ∈ s, d i = (f i).length)
    (hv : ∀ i ∈ s, v i = WaveMass.amount ν (f i))
    (hc : concentration ν b ≤ R) : Compression.Budget s d v b R := by
  classical
  intro t ht hd
  have hmass : ∑ i ∈ t, v i ^ 3 = ∑ i ∈ t, WaveMass.amount ν (f i) ^ 3 :=
    sum_congr rfl fun i hi => by rw [hv i (ht hi)]
  rw [hmass, positive_sum t (fun i => WaveMass.amount ν (f i)) (fun _ _ => measureReal_nonneg)]
  let u := t.filter fun i => 0 < WaveMass.amount ν (f i)
  have hut : u ⊆ t := filter_subset _ _
  obtain ⟨hdisj, heq⟩ := arc_image (ν := ν) (f := f) (hs.subset (hut.trans ht))
    (fun i hi => (mem_filter.mp hi).2)
  refine heq.le.trans (le_trans ?_ hc)
  apply sum_cubes_le_cubeConcentration (x := WaveMass.amount ν) (fun _ => measureReal_nonneg)
    (amount_le_size ν) hdisj
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  rw [← hlen i (ht (hut hi)), ← hv i (ht (hut hi))]
  exact hd i (hut hi)

/-- The geometric endpoint approximation needed from the atomless
positive wave measure. The density after shortening is proved below. -/
def Shortening (ν : WaveMass) (good : Arc → Prop) : Prop :=
  ∀ j : Arc, 0 < WaveMass.amount ν j → ∀ e : ℝ, 0 < e → ∃ i : Arc,
    good i ∧ i.carrier ⊆ j.carrier ∧ i.length ≤ j.length ∧
      WaveMass.amount ν j ≤ WaveMass.amount ν i + e

/-- Pass from individual endpoint approximations to the finite-family
hypothesis in Lemma 4.6. The restart inequality halves the density and
controls the entire loss by three times the squared total mass times e. -/
theorem Shortening.family {good : Arc → Prop} (h : Shortening ν good)
    (hle : ∀ j, WaveMass.amount ν j ≤ WaveMass.amount μ j) (hb : 0 ≤ b)
    (t : Finset Arc) (ht : (t : Set Arc).PairwiseDisjoint Arc.carrier)
    (hd : ∀ j ∈ t, b * j.length ≤ WaveMass.amount ν j) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : Finset Arc, (u : Set Arc).PairwiseDisjoint Arc.carrier ∧
      (∀ j ∈ u, good j ∧ RareInterval b j.length (WaveMass.amount ν j) (WaveMass.amount μ j)) ∧
      ∑ j ∈ t, WaveMass.amount ν j ^ 3 ≤ (∑ j ∈ u, WaveMass.amount ν j ^ 3) + ε := by
  classical
  let e := ε / (3 * WaveMass.size ν ^ 2 + 1)
  have he : 0 < e := by unfold e; positivity
  have he' : 3 * e * WaveMass.size ν ^ 2 ≤ ε := by
    have heq := div_mul_cancel₀ ε (show 3 * WaveMass.size ν ^ 2 + 1 ≠ 0 by positivity)
    change e * _ = _ at heq
    linarith only [he, heq]
  have move (j : Arc) : ∃ i : Arc, i.carrier ⊆ j.carrier ∧ i.length ≤ j.length ∧
      WaveMass.amount ν j ≤ WaveMass.amount ν i + e ∧ (0 < WaveMass.amount ν i → good i) := by
    by_cases hj : 0 < WaveMass.amount ν j
    · obtain ⟨i, hi, hs, hl, hm⟩ := h j hj e he
      exact ⟨i, hs, hl, hm, fun _ => hi⟩
    · exact ⟨j, Set.Subset.rfl, le_rfl, le_add_of_nonneg_right he.le, fun hp => (hj hp).elim⟩
  choose f hf using move
  let v (j : Arc) := WaveMass.amount ν (f j)
  have hv (j : Arc) : 0 ≤ v j := measureReal_nonneg
  have hsum := restart_sum_cubes_le (y := v) he.le (fun _ _ => measureReal_nonneg)
    (fun j _ => hv j) (amount_le_size ν t ht) (fun j _ => (hf j).2.2.1) hd
  let r := t.filter fun j => b / 2 * j.length ≤ v j
  let u := r.filter fun j => 0 < v j
  have sub : u ⊆ t := (filter_subset _ _).trans (filter_subset _ _)
  have hsep : (u : Set Arc).PairwiseDisjoint (fun j => (f j).carrier) :=
    fun i hi j hj hn => (ht (sub hi) (sub hj) hn).mono (hf i).1 (hf j).1
  obtain ⟨hs, heq⟩ := arc_image (ν := ν) (f := f) hsep fun j hj => (mem_filter.mp hj).2
  refine ⟨u.image f, hs, ?_, hsum.trans (add_le_add ?_ he')⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    obtain ⟨hr, hp⟩ := mem_filter.mp hj
    exact ⟨(hf j).2.2.2 hp, measureReal_nonneg, hp,
      (mul_le_mul_of_nonneg_left (hf j).2.1 (by positivity : 0 ≤ b / 2)).trans
        (mem_filter.mp hr).2, hle _⟩
  · exact ((positive_sum r v (fun j _ => hv j)).trans heq).le

/-- The subintervals selected inside one shortened arc. Here μ is the
total variation and ν the positive part, so the negative part has mass
μ(i) − ν(i). The trace comparison and (L3) are on the smaller strips. -/
structure Subdivision (c : Constants) (μ ν : WaveMass) (j : Arc) (a S E : ℝ) where
  pieces : Finset Arc
  n : Arc → ℝ
  src : Arc → ℝ
  err : Arc → ℝ
  η : ℝ
  capture : WaveMass.amount ν j - η ≤ ∑ i ∈ pieces, WaveMass.amount ν i
  negative : ∑ i ∈ pieces, (WaveMass.amount μ i - WaveMass.amount ν i) ≤ η
  length : ∑ i ∈ pieces, i.length ≤ j.length
  source : ∑ i ∈ pieces, src i ≤ S
  nonneg : ∀ i ∈ pieces, 0 ≤ err i
  trace : ∀ i ∈ pieces,
    |n i - (WaveMass.amount ν i - (WaveMass.amount μ i - WaveMass.amount ν i))| ≤
      c.H / 2 * src i + err i
  decay : ∀ i ∈ pieces, a * n i ≤ c.H / 2 * (i.length + a * src i) + err i
  fine : 2 * η + 3 * ∑ i ∈ pieces, err i ≤ E

theorem Subdivision.bound {j : Arc} {a S : ℝ}
    (d : Subdivision c μ ν j a S E) (ha : 1 / 2 ≤ a) :
    WaveMass.amount ν j ≤ c.H * (j.length + S) + E := by
  have hh := zero_le_one.trans c.one
  have h := rare_subintervals_le (C := c.H / 2) (len := Arc.length) ha (by positivity)
    d.capture d.negative d.length d.source (fun _ _ => measureReal_nonneg)
    d.nonneg d.trace d.decay
  rw [show 2 * (c.H / 2) = c.H by ring] at h
  exact h.trans (add_le_add le_rfl d.fine)

/-- Geometry on a backward chain of duration at least half a unit.
The width input is (L2) at the terminal time. -/
structure Backward (c : Constants) (μ ν : WaveMass) (t : Finset Arc) (κ G E : ℝ) where
  a : ℝ
  duration : 1 / 2 ≤ a
  D : Arc → ℝ
  S : Arc → ℝ
  chain : Steps c t D S κ G E
  pieces : ∀ j ∈ t, Subdivision c μ ν j a (S j) E
  width : ∀ j ∈ t, D j ≤ c.H * (j.length + WaveMass.amount μ j + S j) + E

theorem Backward.bounds {t : Finset Arc} (d : Backward c μ ν t κ G E)
    (h : c.Small B κ) (hG : 0 ≤ G) :
    RareStripBounds t Arc.length (WaveMass.amount ν) (WaveMass.amount μ) d.S d.D
      c.H c.threshold κ c.longCoeff G E where
  source := d.chain.nonneg h
  decay j hj := (d.pieces j hj).bound d.duration
  width := d.width
  long := d.chain.budget h hG

/-- Inputs at one good time. G controls the total concentration here
and at the good times in the chains. No rarefaction estimate is assumed. -/
structure AtTime (c : Constants) (μ ν : WaveMass) (B κ G : ℝ) where
  good : Arc → Prop
  small : c.Small B κ
  total : ∀ j, WaveMass.amount ν j ≤ WaveMass.amount μ j
  peak : concentration μ B ≤ G
  shorten : Shortening ν good
  approx : ∀ t : Finset Arc, (t : Set Arc).PairwiseDisjoint Arc.carrier →
    (∀ j ∈ t, good j ∧ 0 < WaveMass.amount ν j) →
    ∀ E : ℝ, 0 < E → Nonempty (Backward c μ ν t κ G E)

namespace AtTime

variable (h : AtTime c μ ν B κ G)
include h

theorem nonneg : 0 ≤ G := (concentration_bounds μ B).1.trans h.peak

/-- Lemma 4.6, with the long-strip coefficient computed from the steps.
The approximation error disappears before the forward run is chosen. -/
theorem rare (hb : 8 * c.H ≤ b) :
    concentration ν b ≤ c.coeff * κ ^ 3 * G := by
  refine rare_cubeConcentration_le (good := h.good) (L := c.longCoeff)
    (h.small.rare b hb) (fun _ => measureReal_nonneg) (amount_le_size μ) h.peak
    (h.shorten.family h.total (by linarith only [c.one, hb])) ?_
  intro t ht hj E hE
  obtain ⟨d⟩ := h.approx t ht (fun j hi => ⟨(hj j hi).1, (hj j hi).2.positive⟩) E hE
  exact ⟨d.S, d.D, d.bounds h.small h.nonneg⟩

theorem budget {f : ι → Arc} {d v : ι → ℝ}
    (hb : 8 * c.H ≤ b) (hP : c.coeff ≤ P)
    (hs : (s : Set ι).PairwiseDisjoint (fun i => (f i).carrier))
    (hlen : ∀ i ∈ s, d i = (f i).length)
    (hv : ∀ i ∈ s, v i = WaveMass.amount ν (f i)) :
    Compression.Budget s d v b (P * κ ^ 3 * G) :=
  budget_of_arcs hs hlen hv ((h.rare hb).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hP (pow_nonneg h.small.nonneg _)) h.nonneg))

end AtTime

open Compression (Scale Initial Strip retained collected Run)

variable {J : Finset Arc} {K A σ V L δ : ℝ}

/-- B₁ = 8H. With Bτ = C₄ and C₅ = 3(5C²+1)C₄, the paper's
condition B ≥ 2C₅B₁ gives the lower bound for the cell test. -/
theorem cellTest_of_large (p : Scale) {C₄ : ℝ} (hτ : p.B * p.τ = C₄)
    (hB : 2 * (3 * (5 * p.C ^ 2 + 1) * C₄) * (8 * c.H) ≤ p.B) :
    8 * c.H ≤ p.density / 2 := by
  have ht := p.hτ
  have hbt : 0 < p.B * p.τ := by linarith only [p.hC, p.hB]
  have hb := pos_of_mul_pos_left hbt ht.le
  rw [← hτ] at hB
  unfold Scale.density
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hb
  linarith only [hB]

/-- The scale condition Bτ ≥ 32C makes the cell test sufficient for
both applications of Lemma 4.6. -/
theorem density_le (p : Scale) : p.density / 2 ≤ p.B / 8 := by
  have ht := p.hτ
  have hbt : 32 ≤ p.B * p.τ := by linarith only [p.hC, p.hB]
  have hs := mul_nonneg (sq_nonneg p.C) (show 0 ≤ p.B * p.τ by linarith only [hbt])
  unfold Scale.density
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by positivity)]
  linarith only [hbt, hs]

/-- One forward approximation. The moved arcs and the cells refer to
the exact time slice. The strip strengths in X refer to sampled data.
The source decompositions use different index sets, even when several
initial intervals assign their compression to the same final cell. -/
structure Forward (ι : Type*) [DecidableEq ι] (c : Constants) (μ ν : WaveMass)
    (J : Finset Arc) (B K A σ κ G V L δ : ℝ) where
  p : Scale
  I : Finset ι
  U : Arc → Initial ι
  X : ι → Strip
  moved : Arc → Arc
  cell : ι → Arc
  threshold : p.B = B
  factorY : p.K = K
  factorX : p.A = A
  precision : p.ζ = δ
  widthTest : c.threshold * κ ≤ p.ρ
  cellTest : 8 * c.H ≤ p.density / 2
  moved_disjoint : (J : Set Arc).PairwiseDisjoint (fun j => (moved j).carrier)
  cell_disjoint : (I : Set ι).PairwiseDisjoint (fun i => (cell i).carrier)
  moved_length : ∀ j ∈ J, (U j).len = (moved j).length
  moved_plus : ∀ j ∈ J, (U j).plus = WaveMass.amount ν (moved j)
  cell_length : ∀ i ∈ I, (X i).len = (cell i).length
  move : ∀ j ∈ J, WaveMass.amount μ j ≤ (U j).q + δ
  dense : ∀ j ∈ J, Initial.Dense p (U j)
  mid : ∀ j ∈ retained p J U, Initial.Geometry p I (U j)
  geom : ∀ i ∈ I, Strip.Geometry p (X i)
  cover : ∀ i ∈ I, collected p J U i ≤ (X i).minus
  total : ∑ j ∈ J, (U j).q ≤ V
  minus : ∑ i ∈ I, (X i).minus ≤ V
  plus : ∑ i ∈ I, (X i).plus ≤ V
  shocks : ∑ i ∈ I, (X i).σ ^ 3 ≤ σ
  count : (I.card : ℝ) * p.ζ ≤ L
  restart : ∀ i ∈ I, (X i).plus ≤ WaveMass.amount ν (cell i) + δ
  middleSteps : Steps c (retained p J U) (fun j => (U j).D) (fun j => (U j).S) κ G δ
  cellSteps : Steps c I (fun i => (X i).D) (fun i => (X i).S) κ G δ

/-- Fill the four budgets of a compression run. The two forward chains
pay at most δ extra each. The exact rarefaction budgets have no such
loss. The sampled restart is applied by Compression.finite. -/
def Forward.toRun [DecidableEq ι]
    (d : Forward ι c μ ν J B K A σ κ G V L δ) (h : AtTime c μ ν B κ G)
    (hP : c.coeff ≤ P) :
    Run ι J (WaveMass.amount μ) B K A σ (P * κ ^ 3 * G) V L δ where
  p := d.p
  I := d.I
  U := d.U
  X := d.X
  y i := WaveMass.amount ν (d.cell i)
  threshold := d.threshold
  factorY := d.factorY
  factorX := d.factorX
  precision := d.precision
  move := d.move
  dense := d.dense
  mid := d.mid
  geom := d.geom
  cover := d.cover
  total := d.total
  minus := d.minus
  plus := d.plus
  shocks := d.shocks
  count := d.count
  srcY := d.middleSteps.budget_le h.small h.nonneg d.widthTest hP
  srcX := d.cellSteps.budget_le h.small h.nonneg d.widthTest hP
  rare₀ := h.budget (d.cellTest.trans (density_le d.p)) hP
    d.moved_disjoint d.moved_length d.moved_plus
  rare := h.budget d.cellTest hP d.cell_disjoint d.cell_length (fun _ _ => rfl)
  nonneg _ _ := measureReal_nonneg
  restart := d.restart

/-- The single-family input to Waves.payment, in the form used by
FrontData.runs with κ = k + a² and G the peak on the time window. -/
theorem AtTime.hasRuns (h : AtTime c μ ν B κ G)
    (hP : c.coeff ≤ P)
    (runs : ∀ J : Finset Arc, (J : Set Arc).PairwiseDisjoint Arc.carrier →
      (∀ j ∈ J, B * j.length ≤ WaveMass.amount μ j) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), Nonempty (Forward ℕ c μ ν J B K A σ κ G V L δ)) :
    HasRuns μ B K A σ (P * κ ^ 3 * G) V L := by
  intro J hd hm
  filter_upwards [runs J hd hm] with δ hδ
  exact hδ.map fun d => d.toRun h hP

end CompressionLink
end PeriodicEuler
end
end
