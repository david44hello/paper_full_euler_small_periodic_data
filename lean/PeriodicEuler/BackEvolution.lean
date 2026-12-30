-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Shortening
public import PeriodicEuler.WaveMeasure
public import PeriodicEuler.Sampling
public import PeriodicEuler.SoundInputs
public import PeriodicEuler.StripIncidence

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace PeriodicEuler
namespace BackEvolution

open Composite (Runs)
open CompressionLink (Constants GoodEnds)
open Sampling (Part)

set_option autoImplicit false

/-! Lemma 4.6. The parent and its selected children use the final incoming
traces of the composite runs. The terminal comparison costs only the last
weighted variation. The other mesh losses can accumulate at each restart.

* For given composite runs use `Terminal.trace`, `Terminal.decay`,
  `Terminal.width` and `Selection.subdivision`.
* `select` fixes good arcs for the true Jordan parts. `Selection.row`
  counts the labels taken by those arcs in a physical run.
* `Data.refinements` makes the simultaneous finite approximation. Its
  parent runs can be used for the long budget in `Data.backward`. -/

variable {μ : SignedMeasure Circle} {j : Arc} {R : Runs} {c : Constants}
  {A κ a e E ε : ℝ}

theorem negative_eq (μ : SignedMeasure Circle) (j : Arc) :
    WaveMass.amount (Part.variation.mass μ) j - WaveMass.amount (Part.positive.mass μ) j =
      μ.toJordanDecomposition.negPart.real j.carrier := by
  change μ.totalVariation.real j.carrier - μ.toJordanDecomposition.posPart.real j.carrier = _
  rw [SignedMeasure.totalVariation, measureReal_add_apply, add_sub_cancel_left]

theorem signed_eq (μ : SignedMeasure Circle) (j : Arc) :
    WaveMass.amount (Part.positive.mass μ) j -
      (WaveMass.amount (Part.variation.mass μ) j - WaveMass.amount (Part.positive.mass μ) j) =
        μ j.carrier := by
  rw [negative_eq]
  exact (μ.apply_eq_posPart_real_sub_negPart_real j.measurable).symm

/-- One choice of H independent of the number of time steps and the mesh. -/
def coefficient (lo C W : ℝ) :=
  max (4 * ((1 + C)^2 + W)) (2 * ((4 / lo + 3) * (2 + C + W)))

/-- The final width is bounded by the maximum weight times the arc length,
with allowance for an endpoint error. The trace is Proposition 3.5(iii)
before paying for the variation. -/
structure Terminal (c : Constants) (μ : SignedMeasure Circle) (j : Arc)
    (R : Runs) (A κ a e : ℝ) where
  rate : ℝ
  η : ℝ
  lo : ℝ
  C : ℝ
  W : ℝ
  estimate : R.Estimates A κ rate η lo C
  small : R.M * κ ≤ Composite.Runs.threshold rate lo C
  clock : R.duration = a
  short : a ≤ 1
  weight : 0 ≤ W
  coeff : coefficient lo C W ≤ c.H
  fine : c.H * (R.M * η) ≤ e
  transfer : |R.n (R.M-1) (R.T R.M) - μ j.carrier| ≤ C * A^2 * R.V₁ (R.M-1) + η
  finish : R.D (R.M-1) (R.T R.M) ≤ W * j.length + η

namespace Terminal

variable (h : Terminal c μ j R A κ a e)
include h

theorem time : 0 ≤ a := h.clock ▸ (sub_nonneg.mpr R.time : 0 ≤ R.duration)

theorem mesh : h.η ≤ R.M * h.η ∧ R.M * h.η ≤ e := by
  have hm : (1 : ℝ) ≤ R.M := by exact_mod_cast R.pos
  exact ⟨le_mul_of_one_le_left h.estimate.mesh hm,
    (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) h.estimate.mesh) c.one).trans h.fine⟩

theorem variation : A^2 * R.V₁ (R.M-1) ≤ R.sbar A := by
  have hm := Nat.sub_lt R.pos zero_lt_one
  have hs : R.charge A (R.M-1) ≤ R.sbar A :=
    Finset.single_le_sum (fun _ hi => h.estimate.charge_nonneg (Finset.mem_range.mp hi))
      (Finset.mem_range.mpr hm)
  exact (le_add_of_nonneg_left (add_nonneg (h.estimate.source_nonneg hm)
    (mul_nonneg (sq_nonneg _) (h.estimate.variation _ hm).1))).trans hs

theorem comparison :
    |R.n (R.M-1) (R.T R.M) - μ j.carrier| ≤ h.C * R.sbar A + h.η := by
  refine h.transfer.trans ?_
  rw [mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h.variation h.estimate.C_nonneg) le_rfl

theorem trace :
    |R.n (R.M-1) (R.T R.M) - (WaveMass.amount (Part.positive.mass μ) j -
      (WaveMass.amount (Part.variation.mass μ) j - WaveMass.amount (Part.positive.mass μ) j))| ≤
      c.H / 2 * R.sbar A + e := by
  rw [signed_eq]
  have hc : h.C ≤ c.H / 2 := by
    linarith only [(le_max_left _ _).trans h.coeff, h.weight, h.estimate.C_nonneg, sq_nonneg h.C]
  exact h.comparison.trans (add_le_add (mul_le_mul_of_nonneg_right hc h.estimate.sbar_nonneg)
    (h.mesh.1.trans h.mesh.2))

theorem error :
    R.error A h.η h.C ≤ h.C * a * R.sbar A + (1 + h.C) * (R.M * h.η) := by
  rw [Composite.Runs.error, h.clock]
  have he := (mul_le_of_le_one_left h.estimate.mesh h.short).trans h.mesh.1
  linarith only [mul_le_mul_of_nonneg_left he h.estimate.C_nonneg]

/-- (L3) at the last incoming trace, keeping the elapsed time on the source. -/
theorem decay :
    a * R.n (R.M-1) (R.T R.M) ≤ c.H / 2 * (j.length + a * R.sbar A) + e := by
  have hr := (h.estimate.right h.small).2
  rw [h.clock, Composite.Runs.oscillation] at hr
  have hc := h.estimate.C_nonneg
  have hw := h.weight
  have h₄ : 0 ≤ 4 / h.lo := div_nonneg (by norm_num) h.estimate.c_pos.le
  have hh := (le_max_right _ _).trans h.coeff
  have hl : 4 / h.lo * h.W ≤ c.H / 2 := by
    linarith only [hh, h₄, mul_nonneg h₄ hc, hc, hw]
  have hs : 4 / h.lo * h.C + 3 * (1 + h.C) ≤ c.H / 2 := by
    linarith only [hh, h₄, mul_nonneg h₄ hw, hw]
  have hm : 4 / h.lo * (2 + h.C) + 3 ≤ c.H := by
    linarith only [hh, h₄, hc, hw, mul_nonneg h₄ hc, mul_nonneg h₄ hw]
  have he := mul_nonneg (Nat.cast_nonneg R.M (α := ℝ)) h.estimate.mesh
  linarith only [hr, mul_le_mul_of_nonneg_left h.error h₄,
    mul_le_mul_of_nonneg_left (h.finish.trans (add_le_add le_rfl h.mesh.1)) h₄,
    mul_le_mul_of_nonneg_right hl (show 0 ≤ j.length from measureReal_nonneg),
    mul_le_mul_of_nonneg_right hs (mul_nonneg h.time h.estimate.sbar_nonneg),
    mul_le_of_le_one_left he h.short, mul_le_mul_of_nonneg_right hm he, h.fine]

/-- (L2) at the terminal time, with the net dominated by the true variation. -/
theorem width :
    R.star ≤ c.H * (j.length + WaveMass.amount (Part.variation.mass μ) j + R.sbar A) + e := by
  have hw := (h.estimate.right h.small).1
  rw [h.clock, Composite.Runs.oscillation] at hw
  have hn : |R.n (R.M-1) (R.T R.M)| ≤
      h.C * R.sbar A + h.η + WaveMass.amount (Part.variation.mass μ) j :=
    (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h.comparison)).trans
      (add_le_add le_rfl (Acoustic.abs_le_variation μ j.measurable))
  have hc := h.estimate.C_nonneg
  have hs := h.estimate.sbar_nonneg
  have he := mul_nonneg (Nat.cast_nonneg R.M (α := ℝ)) h.estimate.mesh
  have ht : 0 ≤ WaveMass.amount (Part.variation.mass μ) j := measureReal_nonneg
  have hnet : a * (|R.n (R.M-1) (R.T R.M)| + ((1 + h.C) * R.sbar A + R.M * h.η)) ≤
      WaveMass.amount (Part.variation.mass μ) j + (1 + 2 * h.C) * R.sbar A + 2 * (R.M * h.η) :=
    (mul_le_of_le_one_left (by positivity) h.short).trans (by linarith only [hn, h.mesh.1])
  have hh := (le_max_left _ _).trans h.coeff
  have hl : 2 * h.W ≤ c.H := by linarith only [hh, h.weight, sq_nonneg (1 + h.C)]
  have hq : 2 * h.C ≤ c.H := by linarith only [hh, hc, h.weight, sq_nonneg h.C]
  have hb : 4 * h.C * (1 + h.C) ≤ c.H := by linarith only [hh, hc, h.weight]
  have hm : 4 + 6 * h.C ≤ c.H := by linarith only [hh, hc, h.weight, sq_nonneg h.C]
  linarith only [hw, h.finish, h.mesh.1, h.error, h.fine, mul_le_mul_of_nonneg_left hnet hc,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hs h.short) hc,
    mul_le_mul_of_nonneg_right hl (show 0 ≤ j.length from measureReal_nonneg),
    mul_le_mul_of_nonneg_right hq ht, mul_le_mul_of_nonneg_right hb hs,
    mul_le_mul_of_nonneg_right hm he]

end Terminal

section Member

variable {X : FiniteStrips.Model} {p : Sound.Coefficients} {m : ℕ} {b k : ℝ}

/-- Direct specialization to the finite selection. Only the identification
of the exact signed mass and the length of the lifted interval depend on
the orientation. The geometry supplies both terminal estimates. -/
def Terminal.ofMember (P : FiniteStrips.Member X (m+1))
    (g : Sound.Geometry p X b k (m+1)) (hb : 0 < b) (hk : 0 ≤ k)
    (hs : 2*b + (2*k + b^2) ≤ p.radius)
    (hm : ((m+1 : ℕ) : ℝ) * Sound.runScale b k ≤ p.radius)
    (ht : X.T (m+1) - X.T 0 = a) (ha : a ≤ 1)
    (hc : coefficient X.c X.C X.W ≤ c.H)
    (he : c.H * (((m+1 : ℕ) : ℝ) * P.η) ≤ e)
    (hlen : P.j.val.2 - P.j.val.1 ≤ j.length)
    (hnet : (X.exact (m+1) P.j.val).net = μ j.carrier) :
    Terminal c μ j (Sound.Strip.runs P) X.A X.κ a e where
  rate := X.ρ
  η := P.η
  lo := X.c
  C := X.C
  W := X.W
  estimate := Sound.Strip.estimates P g hb hk hs
  small := by
    rw [g.scale, g.rate, g.lower, g.upper]
    exact hm.trans ((min_le_right _ _).trans (min_le_right _ _))
  clock := ht
  short := ha
  weight := X.W_pos.le
  coeff := hc
  fine := he
  transfer := by
    change |((P.run m).waves (P.target m) (X.T (m+1))).net - μ j.carrier| ≤
      X.C * X.A^2 * ((P.run m).waves (P.target m) (X.T (m+1))).V + P.η
    rw [Sound.Strip.target, ← hnet]
    exact P.cert.terminal (i := m) rfl P.j
  finish := (Sound.Strip.width P).trans
    ((mul_le_mul_of_nonneg_left hlen X.W_pos.le).trans
      (le_add_of_nonneg_right P.cert.tolerance.le))

end Member

section Capture

open Decay (interval Piece)
variable {g : Set ℝ}

/-- The arcs are fixed before choosing the approximation. Their lifts lie
strictly inside the parent, even if the parent crosses the seam. -/
structure Selection (μ : SignedMeasure Circle) (g : Set ℝ) (j : Arc) (ε : ℝ) where
  pieces : Finset Arc
  good : ∀ i ∈ pieces, GoodEnds g i
  inside : ∀ i ∈ pieces, i.lift ⊆ interior j.lift
  positive : ∀ i ∈ pieces, 0 < WaveMass.amount (Part.positive.mass μ) i
  disjoint : (pieces : Set Arc).PairwiseDisjoint Arc.carrier
  capture : WaveMass.amount (Part.positive.mass μ) j - ε ≤
    ∑ i ∈ pieces, WaveMass.amount (Part.positive.mass μ) i
  negative : ∑ i ∈ pieces, μ.toJordanDecomposition.negPart.real i.carrier ≤ ε
  length : ∑ i ∈ pieces, i.length ≤ j.length

private def rep (l : ℝ) (x : Circle) : ℝ := AddCircle.equivIco (1 : ℝ) l x

private theorem meas (l : ℝ) : Measurable (rep l) :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) l).measurable

private theorem preimage {l : ℝ} {s : Set ℝ} (hs : s ⊆ Ico l (l+1)) :
    rep l ⁻¹' s = (fun y : ℝ => (y : Circle)) '' s := by
  ext q
  constructor
  · exact fun h => ⟨rep l q, h, AddCircle.coe_equivIco⟩
  · rintro ⟨x, hx, rfl⟩
    change rep l (x : Circle) ∈ s
    rwa [show rep l (x : Circle) = x from AddCircle.equivIco_coe_of_mem (hs hx)]

private theorem singular (μ : SignedMeasure Circle) (l : ℝ) :
    (μ.toJordanDecomposition.posPart.map (rep l)) ⟂ₘ
      (μ.toJordanDecomposition.negPart.map (rep l)) := by
  obtain ⟨s, hs, hp, hn⟩ := μ.toJordanDecomposition.mutuallySingular
  let π : ℝ → Circle := fun x => x
  have hm : MeasurableSet (π ⁻¹' s) := (AddCircle.continuous_mk' (1 : ℝ)).measurable hs
  have he : rep l ⁻¹' (π ⁻¹' s) = s := by
    ext q
    simp only [mem_preimage, π, rep, AddCircle.coe_equivIco]
  refine ⟨_, hm, ?_, ?_⟩
  · rwa [Measure.map_apply (meas l) hm, he]
  · rwa [Measure.map_apply (meas l) hm.compl, preimage_compl, he]

private theorem null_map (l : ℝ) {ν : Measure Circle} (h : NoAtoms ν) :
    NullSingletonClass (ν.map (rep l)) := by
  refine ⟨fun x => ?_⟩
  rw [Measure.map_apply (meas l) (measurableSet_singleton x)]
  have hz : ν {(x : Circle)} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp fun hp =>
    h.not_isAtom _ (Measure.isAtom_singleton_iff.mpr hp))
  refine measure_mono_null ?_ hz
  intro q hq
  change rep l q = x at hq
  rw [← hq]
  exact (show (rep l q : Circle) = q from AddCircle.coe_equivIco).symm

/-- Select with the true Jordan decomposition on the lift of j, then
shorten the positive pieces once more. This last step needs only density
of g and cannot increase the captured negative mass. -/
theorem select (hμ : NoAtoms (Part.positive.mass μ : Measure Circle))
    (hg : Dense g) (hj : GoodEnds g j) (hε : 0 < ε) :
    Nonempty (Selection μ g j ε) := by
  classical
  obtain ⟨l, _, r, _, _, hspan, heq⟩ := hj
  let ν := μ.toJordanDecomposition.posPart
  let ω := μ.toJordanDecomposition.negPart
  let v (p : Piece) := (ν.map (rep l)).real (interval p)
  let w (p : Piece) := (ω.map (rep l)).real (interval p)
  have hJ : Icc l r ⊆ Ico l (l+1) := fun _ hx =>
    ⟨hx.1, hx.2.trans_lt (by linarith only [hspan])⟩
  let _ : NullSingletonClass (ν.map (rep l)) := null_map l (ν := ν) hμ
  obtain ⟨F, hF, hp, hn⟩ := Decay.select_intervals (good := fun _ => True)
    (singular μ l) (Eventually.of_forall fun _ => trivial)
    Ioo_subset_Icc_self (Subset.rfl : Icc l r ⊆ Icc l r) (half_pos hε)
  have htop : (ν.map (rep l)).real (Icc l r) = WaveMass.amount (Part.positive.mass μ) j := by
    rw [map_measureReal_apply (meas l) measurableSet_Icc, preimage hJ]
    unfold WaveMass.amount Arc.carrier
    rw [heq]
    rfl
  change (ν.map (rep l)).real (Icc l r) ≤ (∑ p ∈ F, v p) + ε / 2 at hp
  rw [htop] at hp
  let U := F.filter fun p => 0 < v p
  have sub : U ⊆ F := Finset.filter_subset _ _
  have hu : ∑ p ∈ U, v p = ∑ p ∈ F, v p := by
    refine Finset.sum_subset sub fun p h hn' => ?_
    exact le_antisymm (not_lt.mp fun h' => hn' (Finset.mem_filter.mpr ⟨h,h'⟩))
      measureReal_nonneg
  let δ := (ε / 2) / (U.card + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hcost : (U.card : ℝ) * δ ≤ ε / 2 := by
    have h : ((U.card : ℝ) + 1) * δ = ε / 2 := mul_div_cancel₀ _ (by positivity)
    linarith only [h, hδ]
  have chooseArc (p : Piece) (h : p ∈ U) : ∃ i : Arc,
      GoodEnds g i ∧ i.lift ⊆ interior (interval p) ∧ 0 < WaveMass.amount (Part.positive.mass μ) i ∧
      v p ≤ WaveMass.amount (Part.positive.mass μ) i + δ ∧
      ω.real i.carrier ≤ w p ∧ i.length ≤ p.2 - p.1 := by
    obtain ⟨hlt, _, _, hi⟩ := hF.sub p (sub h)
    have hlen : p.2 - p.1 ≤ 1 :=
      (sub_le_sub (hi (right_mem_Icc.mpr hlt.le)).2 (hi (left_mem_Icc.mpr hlt.le)).1).trans hspan.le
    let k := closedArc p.1 p.2 hlen
    have hmass (ζ : Measure Circle) :
        (ζ.map (rep l)).real (interval p) = ζ.real k.carrier := by
      rw [map_measureReal_apply (meas l) (show MeasurableSet (interval p) from measurableSet_Icc),
        preimage (hi.trans hJ)]
      rfl
    have hv : v p = WaveMass.amount (Part.positive.mass μ) k := hmass ν
    obtain ⟨i, hgood, hs, hc, hl, hpos, hv'⟩ :=
      CompressionLink.exists_shortening hμ hg k (hv ▸ (Finset.mem_filter.mp h).2) hδ
    exact ⟨i, hgood, hs, hpos, hv.trans_le hv'.le,
      (measureReal_mono hc).trans_eq (hmass ω).symm,
      hl.trans_eq (Real.volume_real_Icc_of_le hlt.le)⟩
  let _ : Nonempty Arc := ⟨j⟩
  choose! f hf using chooseArc
  have hd : (U : Set Piece).PairwiseDisjoint (fun p => (f p).carrier) := by
    intro p h q k hne
    have sub' (x) (hx : x ∈ U) : (f x).carrier ⊆ rep l ⁻¹' interval x := by
      rw [preimage ((hF.sub _ (sub hx)).2.2.2.trans hJ)]
      exact image_mono ((hf x hx).2.1.trans interior_subset)
    exact ((hF.disjoint (sub h) (sub k) hne).preimage (rep l)).mono (sub' _ h) (sub' _ k)
  have hinj : InjOn f U := by
    intro p h q k he
    by_contra hne
    obtain ⟨x,hx⟩ := nonempty_of_measureReal_ne_zero (hf p h).2.2.1.ne'
    exact Set.disjoint_left.mp (hd h k hne) hx (show x ∈ (f q).carrier from he ▸ hx)
  refine ⟨⟨U.image f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hi
    exact (hf p h).1
  · intro i hi
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hi
    rw [heq]
    exact (hf p h).2.1.trans (interior_mono (hF.sub _ (sub h)).2.2.2)
  · intro i hi
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hi
    exact (hf p h).2.2.1
  · rw [Finset.coe_image]
    rintro _ ⟨p,h,rfl⟩ _ ⟨q,k,rfl⟩ hne
    exact hd h k fun he => hne (congrArg f he)
  · rw [Finset.sum_image hinj]
    have hs := Finset.sum_le_sum (s := U) fun p h => (hf p h).2.2.2.1
    rw [hu, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    linarith only [hs, hp, hcost]
  · rw [Finset.sum_image hinj]
    exact (Finset.sum_le_sum fun p h => (hf p h).2.2.2.2.1).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => measureReal_nonneg)).trans
        (hn.trans (half_le_self hε.le)))
  · rw [Finset.sum_image hinj, Arc.length, heq]
    exact (Finset.sum_le_sum fun p h => (hf p h).2.2.2.2.2).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg sub (fun p h _ =>
        sub_nonneg.mpr (hF.sub p h).1.le)).trans (hF.length isCompact_Icc.measure_ne_top))

end Capture

section Sources

open Decay (Piece)
open FiniteStrips (Apart)

variable {ι : Type*} {F : Finset ι} {P : ι → Runs} {i : ℕ}

/-- Count a label only in the child that owns it. Unselected labels
are allowed, since the gaps between the selected intervals are omitted. -/
theorem sources_le {r : Charge.Run} {n : ℕ} {I : Charge.Strip r} {J : ι → Charge.Strip r}
    (sub : ∀ j ∈ F, ∀ x < n, (J j).cut x ⊆ I.cut x)
    (apart : ∀ x < n, Charge.Strip.DisjointAt F J x) :
    ∑ j ∈ F, (J j).source n ≤ I.source n := by
  classical
  unfold Charge.Strip.source
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  have hu : F.biUnion (fun j => (J j).cut x) ⊆ I.cut x :=
    Finset.biUnion_subset.mpr fun j hj => sub j hj x hx'
  unfold Charge.Strip.q
  rw [Charge.Vertex.split (fun j _ => (J j).cut_subset x) (apart x hx'),
    (r.vertex x).charge_eq_sum _ (hu.trans (I.cut_subset x)),
    (r.vertex x).charge_eq_sum _ (I.cut_subset x)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hu fun a _ _ => (r.vertex x).cost_nonneg a

/-- The corresponding count at either one-sided trace. This counts
fronts by their labels, including different pieces of a fan. -/
theorem variation_le {w : Multiset ℝ} {ok : Piece → Prop} {V : Piece → ℝ}
    (d : Sound.Trace w ok V) {I : Piece} {J : ι → Piece}
    (hi : ok I) (hj : ∀ j ∈ F, ok (J j))
    (apart : (F : Set ι).Pairwise fun j k => Apart (J j) (J k))
    (sub : ∀ j ∈ F, d.take (J j) ⊆ d.take I) :
    ∑ j ∈ F, V (J j) ≤ V I := by
  have hd : (F : Set ι).PairwiseDisjoint (fun j => d.take (J j)) :=
    fun _ h _ k hn => d.apart _ _ (hj _ h) (hj _ k) (apart h k hn)
  rw [d.value I hi]
  refine (Finset.sum_congr rfl (fun j h => d.value _ (hj j h))).trans_le ?_
  rw [← Finset.sum_biUnion hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr sub)
    fun _ _ _ => abs_nonneg _

/-- Identifications of the three terms in the composite charge with
a physical run. -/
structure Reads (u : FiniteStrips.Run) (x y : ℝ) (I : Piece) (R : Runs) (i : ℕ) : Prop where
  source : R.S i = u.source I
  initial : R.V₀ i = (u.waves I x).V
  terminal : R.V₁ i = (u.waves I y).V

/-- Per-step accounting. The two constructions below use either a
subfamily with common front labels or a full division including gaps. -/
structure Row (F : Finset ι) (R : Runs) (P : ι → Runs) (i : ℕ) : Prop where
  source : ∑ j ∈ F, (P j).S i ≤ R.S i
  initial : ∑ j ∈ F, (P j).V₀ i ≤ R.V₀ i
  terminal : ∑ j ∈ F, (P j).V₁ i ≤ R.V₁ i

theorem Row.ofFronts {p : Sound.Coefficients} {b k x y : ℝ} {u : FiniteStrips.Run}
    {ok : Piece → Prop} (d : Sound.Fronts p b k u x y ok)
    {I : Piece} {J : ι → Piece} (hi : ok I) (hj : ∀ j ∈ F, ok (J j))
    (parent : Reads u x y I R i) (child : ∀ j ∈ F, Reads u x y (J j) (P j) i)
    (apart : (F : Set ι).Pairwise fun j k => Apart (J j) (J k))
    (cuts : ∀ j ∈ F, ∀ z < d.n, (d.strip (J j)).cut z ⊆ (d.strip I).cut z)
    (left : ∀ j ∈ F, d.left.take (J j) ⊆ d.left.take I)
    (right : ∀ j ∈ F, d.right.take (J j) ⊆ d.right.take I) :
    Row F R P i := by
  constructor
  · rw [parent.source, d.source I hi]
    refine (Finset.sum_congr rfl (fun j h =>
      (child j h).source.trans (d.source _ (hj j h)))).trans_le ?_
    exact sources_le (J := fun j => d.strip (J j)) cuts
      fun z hz _ h _ k hn => d.separate _ _ (hj _ h) (hj _ k) (apart h k hn) z hz
  · rw [parent.initial]
    exact (Finset.sum_congr rfl (fun j h => (child j h).initial)).trans_le
      (variation_le d.left hi hj apart left)
  · rw [parent.terminal]
    exact (Finset.sum_congr rfl (fun j h => (child j h).terminal)).trans_le
      (variation_le d.right hi hj apart right)

/-- If all separating curves are drawn, subtract the omitted gaps using
only nonnegativity of their physical costs. -/
theorem Row.ofPartition {all : Finset ι} (sub : F ⊆ all)
    (hs : ∑ j ∈ all, (P j).S i = R.S i)
    (h₀ : ∑ j ∈ all, (P j).V₀ i = R.V₀ i)
    (h₁ : ∑ j ∈ all, (P j).V₁ i = R.V₁ i)
    (gaps : ∀ j ∈ all, j ∉ F → 0 ≤ (P j).S i ∧ 0 ≤ (P j).V₀ i ∧ 0 ≤ (P j).V₁ i) :
    Row F R P i where
  source := (Finset.sum_le_sum_of_subset_of_nonneg sub fun j h k => (gaps j h k).1).trans_eq hs
  initial := (Finset.sum_le_sum_of_subset_of_nonneg sub fun j h k => (gaps j h k).2.1).trans_eq h₀
  terminal := (Finset.sum_le_sum_of_subset_of_nonneg sub fun j h k => (gaps j h k).2.2).trans_eq h₁

/-- Sum over the runs only after adding all three terms of each row.
No disjointness of strips belonging to different approximations is used. -/
theorem sbar_le (A : ℝ) (steps : ∀ j ∈ F, (P j).M = R.M)
    (rows : ∀ i < R.M, Row F R P i) :
    ∑ j ∈ F, (P j).sbar A ≤ R.sbar A := by
  calc
    _ = ∑ j ∈ F, ∑ i ∈ Finset.range R.M, (P j).charge A i := by
      refine Finset.sum_congr rfl fun j h => ?_
      rw [Composite.Runs.sbar, steps j h]
    _ ≤ _ := by
      rw [Finset.sum_comm, Composite.Runs.sbar]
      refine Finset.sum_le_sum fun i hi => ?_
      have h := rows i (Finset.mem_range.mp hi)
      simp only [Composite.Runs.charge, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (add_le_add h.source (mul_le_mul_of_nonneg_left h.initial (sq_nonneg A)))
        (mul_le_mul_of_nonneg_left h.terminal (sq_nonneg A))

end Sources

section Incidence

open Decay (Piece)
open FiniteStrips (Apart mapEnds)
open StripIncidence (Record Section)
open PrefixLink.CrossingGeometry (Diagram)
variable {g : Set ℝ} {P : Arc → Runs} {i : ℕ}

/-- Lifted terminal endpoints. -/
def ends (j : Arc) : Piece := (sInf j.lift, sSup j.lift)

theorem ends_spec (h : GoodEnds g j) :
    j.lift = Decay.interval (ends j) ∧ FiniteStrips.Short (ends j) ∧
      FiniteStrips.Ends (· ∈ g) (ends j) ∧ (ends j).2 - (ends j).1 = j.length := by
  obtain ⟨l, hl, r, hr, hlt, hs, he⟩ := h
  have he' : ends j = (l,r) := by rw [ends, he, csInf_Icc hlt.le, csSup_Icc hlt.le]
  rw [he', Arc.length, he, Real.volume_real_Icc_of_le hlt.le]
  exact ⟨rfl, ⟨hlt.le, by dsimp; linarith only [hs]⟩, ⟨hl, hr⟩, rfl⟩

/-- The right-continuous convention used by the physical signed waves
agrees with the closed arc on a good cut. Only the left endpoint needs
to be clear of negative atoms. -/
theorem signed_arc (hμ : NoAtoms (Part.positive.mass μ : Measure Circle))
    (hj : GoodEnds g j) (hl : μ.toJordanDecomposition.negPart {((ends j).1 : Circle)} = 0) :
    μ (Acoustic.arc (ends j).1 (ends j).2) = μ j.carrier := by
  obtain ⟨he, hs, _⟩ := ends_spec hj
  let I := Acoustic.arc (ends j).1 (ends j).2
  have hi : MeasurableSet I := Acoustic.measurable_arc (by linarith only [hs.2])
  have hsub : I ⊆ j.carrier := by
    rw [Arc.carrier, he]
    exact image_mono Ioc_subset_Icc_self
  have hp : μ.toJordanDecomposition.posPart {((ends j).1 : Circle)} = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp fun h =>
      hμ.not_isAtom _ (Measure.isAtom_singleton_iff.mpr h))
  have hz : μ.totalVariation (j.carrier \ I) = 0 := by
    have hzero : μ.totalVariation {((ends j).1 : Circle)} = 0 := by
      rw [SignedMeasure.totalVariation, add_apply, hl, hp, add_zero]
    refine measure_mono_null ?_ hzero
    rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
    rw [he] at hx
    rcases hx.1.eq_or_lt with hx' | hx'
    · exact congrArg (fun x : ℝ => (x : Circle)) hx'.symm
    exact (hn ⟨x, ⟨hx',hx.2⟩,rfl⟩).elim
  have h := μ.of_add_of_sdiff hi (show MeasurableSet j.carrier from j.measurable) hsub
  rw [μ.null_of_totalVariation_zero hz, add_zero] at h
  exact h

/-- Disjoint circle carriers separate the lifted intervals in every translate. -/
theorem apart {k : Arc} (hj : GoodEnds g j) (hk : GoodEnds g k)
    (hd : Disjoint j.carrier k.carrier) : Apart (ends j) (ends k) := by
  intro z
  by_contra! h
  let x := max ((ends j).1 - z) (ends k).1
  have hl : (ends j).1 ≤ x + z := sub_le_iff_le_add.mp (le_max_left _ _)
  have hu : x + z ≤ (ends j).2 := by
    apply le_sub_iff_add_le.mp
    exact max_le (sub_le_sub (ends_spec hj).2.1.1 le_rfl) (le_sub_iff_add_le.mpr h.1.le)
  have hx : x ≤ (ends k).2 :=
    max_le (sub_le_iff_le_add.mpr h.2.le) (ends_spec hk).2.1.1
  have he : (↑(x + z) : Circle) = (x : Circle) := by
    symm
    apply QuotientAddGroup.eq.mpr
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z, by simp⟩
  exact Set.disjoint_left.mp hd
    ⟨x + z, by rw [(ends_spec hj).1]; exact ⟨hl,hu⟩, he⟩
    ⟨x, by rw [(ends_spec hk).1]; exact ⟨le_max_right _ _,hx⟩, rfl⟩

/-- Noncrossing and periodicity, as in Selection.cut_order, preserve
both nesting and separation even if some widths become zero. -/
theorem Selection.mapped {ε : ℝ} (s : Selection μ g j ε) (hj : GoodEnds g j)
    {f : ℝ → ℝ} (hf : FiniteStrips.Lift f) :
    (∀ k ∈ s.pieces, f (ends j).1 ≤ f (ends k).1 ∧ f (ends k).2 ≤ f (ends j).2) ∧
    (s.pieces : Set Arc).Pairwise fun k l => Apart (mapEnds f (ends k)) (mapEnds f (ends l)) := by
  constructor
  · intro k hk
    have hs := (s.inside k hk).trans interior_subset
    have hp := ends_spec (s.good k hk)
    rw [hp.1, (ends_spec hj).1] at hs
    exact ⟨hf.mono (hs (left_mem_Icc.mpr hp.2.1.1)).1,
      hf.mono (hs (right_mem_Icc.mpr hp.2.1.1)).2⟩
  · intro k hk l hl hne z
    rcases apart (s.good _ hk) (s.good _ hl) (s.disjoint hk hl hne) z with h | h
    · exact Or.inl ((hf.mono h).trans_eq (hf.translate _ _))
    · exact Or.inr ((hf.translate _ _).symm.trans_le (hf.mono h))

private theorem side_mono {side : ℝ → Prop} (h : Antitone side) {I J : Piece}
    (sub : I.1 ≤ J.1 ∧ J.2 ≤ I.2)
    (mem : ∃ z : ℤ, side (J.1 - z) ∧ ¬ side (J.2 - z)) :
    ∃ z : ℤ, side (I.1 - z) ∧ ¬ side (I.2 - z) := by
  obtain ⟨z, hl, hr⟩ := mem
  exact ⟨z, h (sub_le_sub sub.1 le_rfl) hl, fun he => hr (h (sub_le_sub sub.2 le_rfl) he)⟩

private theorem section_sub {u : FiniteStrips.Run} {t : ℝ} {w : Multiset ℝ}
    {ok : Piece → Prop} (d : Section u t w ok) (side : ∀ l, Antitone (u.right t l))
    {I J : Piece} (sub : I.1 ≤ J.1 ∧ J.2 ≤ I.2) :
    (d.trace side).take J ⊆ (d.trace side).take I := by
  classical
  intro l hl
  obtain ⟨h, hm⟩ := Finset.mem_filter.mp hl
  exact Finset.mem_filter.mpr ⟨h, side_mono (side l) sub hm⟩

/-- Physical source accounting from one common cut map. The interactions
and the two endpoint traces use the same side convention as the run.
The inclusions are proved separately for each translate. -/
theorem Selection.row (s : Selection μ g j ε) (hj : GoodEnds g j)
    {f : ℝ → ℝ} (hf : FiniteStrips.Lift f)
    {d : Diagram} {n : ℕ} {h : Record d n} {u : FiniteStrips.Run} {x y : ℝ}
    {ok : Piece → Prop} (read : h.Read u x y ok) (side : ∀ t l, Antitone (u.right t l))
    {w₀ w₁ : Multiset ℝ} (start : Section u x w₀ ok) (last : Section u y w₁ ok)
    (hi : ok (mapEnds f (ends j))) (hk : ∀ k ∈ s.pieces, ok (mapEnds f (ends k)))
    (parent : Reads u x y (mapEnds f (ends j)) R i)
    (child : ∀ k ∈ s.pieces, Reads u x y (mapEnds f (ends k)) (P k) i) :
    Row s.pieces R P i := by
  let J (k : Arc) := mapEnds f (ends k)
  obtain ⟨sub, hd⟩ := s.mapped hj hf
  have inc (k) (hk' : k ∈ s.pieces) : (J j).1 ≤ (J k).1 ∧ (J k).2 ≤ (J j).2 := sub k hk'
  constructor
  · rw [parent.source, read.source _ hi]
    refine (Finset.sum_congr rfl (fun k hk' =>
      (child k hk').source.trans (read.source _ (hk k hk')))).trans_le ?_
    apply sources_le (J := fun k => h.strip x y (J k))
    · intro k hk' z _ label hl
      obtain ⟨hv, ht, hm⟩ := (h.cut _ _).mp hl
      exact (h.cut _ _).mpr ⟨hv, ht, side_mono (h.mono _) (inc k hk') hm⟩
    · exact fun z _ _ hu _ hv hn => h.disjoint (hd hu hv hn) z
  · rw [parent.initial]
    exact (Finset.sum_congr rfl (fun k hk' => (child k hk').initial)).trans_le
      (variation_le (start.trace (side x)) hi hk hd fun k h' => section_sub _ _ (inc k h'))
  · rw [parent.terminal]
    exact (Finset.sum_congr rfl (fun k hk' => (child k hk').terminal)).trans_le
      (variation_le (last.trace (side y)) hi hk hd fun k h' => section_sub _ _ (inc k h'))

end Incidence

section Assembly

variable {g : Set ℝ} {P : Arc → Runs} {G k : ℝ} {J : Finset Arc}

/-- The per-piece allowance is chosen only after the finite family is fixed. -/
def allowance (F : Finset Arc) (E : ℝ) := E / (6 * ((F.card : ℝ) + 1))

theorem allowance_pos (F : Finset Arc) (hE : 0 < E) : 0 < allowance F E := by
  unfold allowance
  positivity

theorem allowance_fine (F : Finset Arc) (hE : 0 ≤ E) :
    2 * (E / 4) + 3 * (∑ _i ∈ F, allowance F E) ≤ E := by
  have h : 6 * ((F.card : ℝ) + 1) * allowance F E = E := mul_div_cancel₀ _ (by positivity)
  have hn : 0 ≤ allowance F E := by unfold allowance; positivity
  rw [Finset.sum_const, nsmul_eq_mul]
  linarith only [h, hn]

/-- The raw comparison and (L3) enter separately, with the same allowance
for both errors on each selected piece. -/
def Selection.subdivision (s : Selection μ g j ε) {err : Arc → ℝ}
    (terminal : ∀ i ∈ s.pieces, Terminal c μ i (P i) A κ a (err i))
    (steps : ∀ i ∈ s.pieces, (P i).M = R.M)
    (rows : ∀ t < R.M, Row s.pieces R P t)
    (fine : 2 * ε + 3 * ∑ i ∈ s.pieces, err i ≤ E) :
    CompressionLink.Subdivision c (Part.variation.mass μ) (Part.positive.mass μ)
      j a (R.sbar A) E where
  pieces := s.pieces
  n i := (P i).n ((P i).M-1) ((P i).T (P i).M)
  src i := (P i).sbar A
  err := err
  η := ε
  capture := s.capture
  negative := by simpa only [negative_eq] using s.negative
  length := s.length
  source := sbar_le A steps rows
  nonneg i hi := (terminal i hi).estimate.mesh.trans
    ((terminal i hi).mesh.1.trans (terminal i hi).mesh.2)
  trace i hi := (terminal i hi).trace
  decay i hi := (terminal i hi).decay
  fine := fine

/-- Data for one shortened arc on one approximation. The parent is the
run whose source is charged by the long budget. Its children use the same
time steps. The selection has already been made on the exact slice. -/
structure Refinement (c : Constants) (R : Runs) (A κ a E : ℝ)
    (s : Selection μ g j (E / 4)) where
  parent : Terminal c μ j R A κ a E
  child : Arc → Runs
  terminal : ∀ i ∈ s.pieces, Terminal c μ i (child i) A κ a (allowance s.pieces E)
  steps : ∀ i ∈ s.pieces, (child i).M = R.M
  rows : ∀ t < R.M, Row s.pieces R child t

namespace Refinement

variable {s : Selection μ g j (E / 4)} (d : Refinement c R A κ a E s)

def subdivision :
    CompressionLink.Subdivision c (Part.variation.mass μ) (Part.positive.mass μ)
      j a (R.sbar A) E :=
  s.subdivision (err := fun _ => allowance s.pieces E) d.terminal d.steps d.rows
    (allowance_fine s.pieces (d.parent.estimate.mesh.trans
      (d.parent.mesh.1.trans d.parent.mesh.2)))

include d in
theorem width :
    R.star ≤ c.H * (j.length + WaveMass.amount (Part.variation.mass μ) j + R.sbar A) + E :=
  d.parent.width

end Refinement

/-- Keep the source steps for the parent strips. The parameter k of the
long budget may differ from the composite smallness parameter κ. -/
def backward {s : ∀ j ∈ J, Selection μ g j (E / 4)} (time : 1 / 2 ≤ a)
    (chain : CompressionLink.Steps c J (fun j => (P j).star) (fun j => (P j).sbar A) k G E)
    (d : ∀ j, ∀ hj : j ∈ J, Refinement c (P j) A κ a E (s j hj)) :
    CompressionLink.Backward c (Part.variation.mass μ) (Part.positive.mass μ) J k G E where
  a := a
  duration := time
  D j := (P j).star
  S j := (P j).sbar A
  chain := chain
  pieces j hj := (d j hj).subdivision
  width j hj := (d j hj).width

/-- The finite approximation is requested after all the subarcs are
known. This order allows the choice of one mesh for the entire family. -/
theorem exists_backward (hμ : NoAtoms (Part.positive.mass μ : Measure Circle))
    (hg : Dense g) (hj : ∀ j ∈ J, GoodEnds g j) (hE : 0 < E)
    (runs : ∀ s : ∀ j ∈ J, Selection μ g j (E / 4),
      ∃ (P : Arc → Runs) (a : ℝ), 1 / 2 ≤ a ∧
        Nonempty (CompressionLink.Steps c J (fun j => (P j).star)
          (fun j => (P j).sbar A) k G E) ∧
        ∀ j, ∀ h : j ∈ J, Nonempty (Refinement c (P j) A κ a E (s j h))) :
    Nonempty (CompressionLink.Backward c (Part.variation.mass μ) (Part.positive.mass μ)
      J k G E) := by
  let s (j) (h : j ∈ J) := (select hμ hg (hj j h) (show 0 < E / 4 by positivity)).some
  obtain ⟨P, a, ha, ⟨chain⟩, d⟩ := runs s
  exact ⟨backward (s := s) ha chain fun j h => (d j h).some⟩

end Assembly

section Joint

open Decay (Piece)
open FiniteStrips (Model Choice Lift mapEnds)
variable {X : Model} {L : Finset Arc} {M i m : ℕ} {η : ℝ} {g : Set ℝ}

/-! The exact limit test is needed for both a parent and its children.
They overlap, so do not put them in a single disjoint layout. Choose
the mesh and the shift simultaneously, testing each interval separately.
The common map keeps every shared endpoint identical at every restart. -/

structure Cut where
  mesh : ℝ
  shift : ℝ
  f : ℝ → ℝ

def Cut.one (q : Cut) (j : Arc) : Choice ↥({ends j} : Finset Piece) :=
  ⟨q.mesh, q.shift, fun _ => mapEnds q.f (ends j)⟩

private def tag (j : Arc) : ↥({ends j} : Finset Piece) := ⟨_, Finset.mem_singleton_self _⟩

private theorem ready_one {q : Cut} (hs : FiniteStrips.Short (mapEnds q.f (ends j)))
    (hg : FiniteStrips.Ends (X.good i) (mapEnds q.f (ends j))) :
    FiniteStrips.Ready X i (q.one j) := by
  refine ⟨⟨fun _ => hs, ?_⟩, fun _ => hg⟩
  intro u v h
  exact (h (Subtype.ext ((Finset.mem_singleton.mp u.property).trans
    (Finset.mem_singleton.mp v.property).symm))).elim

private def Ready (X : Model) (L : Finset Arc) (i : ℕ) (q : Cut) :=
  Lift q.f ∧ ∀ j ∈ L, FiniteStrips.Ready X i (q.one j)

private theorem next_cut (input : FiniteStrips.Inputs X i) (hη : 0 < η)
    (r : Cut) (hr : Ready X L (i+1) r) :
    ∃ q : Cut, Ready X L i q ∧
      ∀ j ∈ L, FiniteStrips.Step X η i (q.one j) (r.one j) := by
  have tests (j : L) : ∀ᶠ e in nhdsWithin (0 : ℝ) (X.mesh i),
      FiniteStrips.Fine X η i (r.one j.val).cut e := by
    obtain ⟨e, he, fine⟩ := input.refine hη (hr.2 _ j.property)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_le_nhds (input.pos e he)).filter_mono nhdsWithin_le_nhds] with t ht hte
    exact fine t ht hte
  obtain ⟨e, he, fine⟩ := FiniteStrips.simultaneous_refinement
    input.pos input.small input.localRun tests
  let u := X.run i e
  have hu : FiniteStrips.Local X i e u := (fine e he le_rfl).1
  let y (j : L) := u.slice (mapEnds r.f (ends j.val)) (X.T i)
  have hW : 0 < 4 * X.W := mul_pos (by norm_num) X.W_pos
  obtain ⟨δ, ⟨hpos, hd⟩, good⟩ := FiniteStrips.simultaneous_shift y
    (lt_min hη (div_pos hη hW)) input.good hu.countable hu.gap
  obtain ⟨hδ,hδ'⟩ := lt_min_iff.mp hd
  let q : Cut := ⟨e, δ, fun z => u.curve (X.T i) (r.f z) + δ⟩
  have order : Lift q.f :=
    (FiniteStrips.shift_lift δ).comp ((hu.order (X.T i)).comp hr.1)
  refine ⟨q, ⟨order, ?_⟩, ?_⟩
  · intro j hj
    have h := good ⟨j,hj⟩
    exact ready_one ((((hr.2 j hj).layout.map (hu.order (X.T i))).map
      (FiniteStrips.shift_lift δ)).short (tag j)) ⟨h.2.1.1, h.2.2.1⟩
  · intro j hj
    have h := good ⟨j,hj⟩
    refine ⟨he, fun t ht hte => (fine t ht hte).2 ⟨j,hj⟩, ⟨hpos,hδ⟩, ?_,
      fun _ => rfl, fun _ => h.1, fun _ => ⟨h.2.1.2, h.2.2.2⟩⟩
    change 2 * X.W * δ ≤ η / 2
    linarith only [(lt_div_iff₀ hW).mp hδ']

/-- A common approximation, including the limit tests for overlapping arcs. -/
structure Joint (X : Model) (L : Finset Arc) (M : ℕ) (η : ℝ) where
  cut : ℕ → Cut
  input : ∀ i < M, FiniteStrips.Inputs X i
  order : ∀ i ≤ M, Lift (cut i).f
  cert : ∀ j ∈ L, FiniteStrips.Selection X M η
    (fun z : ↥({ends j} : Finset Piece) => z.val) (fun i => (cut i).one j)

theorem joint (input : ∀ i < M, FiniteStrips.Inputs X i) (hη : 0 < η)
    (good : ∀ j ∈ L, GoodEnds g j) (hg : ∀ x ∈ g, X.good M x) :
    Nonempty (Joint X L M η) := by
  let r : Cut := ⟨0,0,id⟩
  have last : Ready X L M r := by
    refine ⟨⟨monotone_id, fun _ _ => rfl⟩, fun j hj => ?_⟩
    obtain ⟨_, hs, he, _⟩ := ends_spec (good j hj)
    exact ready_one hs ⟨hg _ he.1, hg _ he.2⟩
  obtain ⟨t,ht,ready,step⟩ := FiniteStrips.backwards (M := M) (P := Ready X L)
    (L := fun i q r => ∀ j ∈ L, FiniteStrips.Step X η i (q.one j) (r.one j))
    (fun i hi => next_cut (input i hi) hη) (fun _ => r) last
  refine ⟨⟨t, input, fun i hi => (ready i hi).1, fun j hj =>
    ⟨input, hη, ?_, fun i hi => (ready i hi).2 j hj, fun i hi => step i hi j hj⟩⟩⟩
  rw [ht _ le_rfl]
  exact funext fun z => (Finset.mem_singleton.mp z.property).symm

namespace Joint

variable (d : Joint X L (m+1) η)

def member (j : Arc) (hj : j ∈ L) : FiniteStrips.Member X (m+1) :=
  ⟨{ends j}, η, fun i => (d.cut i).one j, d.cert j hj, ⟨_, Finset.mem_singleton_self _⟩⟩

def run (i : ℕ) := X.run i (d.cut i).mesh
def target (i : ℕ) (j : Arc) := mapEnds (d.cut (i+1)).f (ends j)

/-- Extend the composite run to an ambient function on arcs, as required
by Steps and Subdivision. Its estimates are used only on the test family. -/
def runs (j : Arc) : Runs where
  M := m+1
  pos := Nat.succ_pos _
  T := X.T
  step i hi := (d.input i hi).time
  D i := (d.run i).D (d.target i j)
  n i t := ((d.run i).waves (d.target i j) t).net
  θ i := (d.run i).theta (d.target i j)
  Vw i t := ((d.run i).waves (d.target i j) t).mass .w
  V₀ i := ((d.run i).waves (d.target i j) (X.T i)).V
  V₁ i := ((d.run i).waves (d.target i j) (X.T (i+1))).V
  S i := (d.run i).source (d.target i j)

theorem runs_eq (hj : j ∈ L) : d.runs j = Sound.Strip.runs (d.member j hj) := rfl

theorem reads (i : ℕ) (j : Arc) :
    Reads (d.run i) (X.T i) (X.T (i+1)) (d.target i j) (d.runs j) i :=
  ⟨rfl,rfl,rfl⟩

theorem eligible (hi : i < m+1) (hj : j ∈ L) :
    Sound.eligible X i (d.target i j) :=
  ⟨((d.cert j hj).ready (i+1) hi).layout.short (tag j),
    ((d.cert j hj).ready (i+1) hi).good (tag j)⟩

/-- On a disjoint test family the shared cuts give an ordinary layout,
including repeated endpoints at earlier times. -/
theorem layout {J : Finset Arc} (good : ∀ j ∈ J, GoodEnds g j)
    (hd : (J : Set Arc).PairwiseDisjoint Arc.carrier) (hi : i < m+1) :
    FiniteStrips.Layout (fun j : J => d.target i j.val) := by
  have h : FiniteStrips.Layout (fun j : J => ends j.val) :=
    ⟨fun j => (ends_spec (good _ j.property)).2.1, fun {j k} ne =>
      apart (good _ j.property) (good _ k.property)
        (hd j.property k.property fun e => ne (Subtype.ext e))⟩
  exact h.map (d.order (i+1) hi)

theorem mesh (hi : i < m+1) (hj : j ∈ L) :
    (d.cut i).mesh ∈ X.mesh i ∧ (d.cut i).mesh ∈ Ioc 0 η ∧
      FiniteStrips.Local X i (d.cut i).mesh (d.run i) :=
  ⟨((d.cert j hj).step i hi).mem, (d.cert j hj).mesh hi, ((d.cert j hj).step i hi).fine.run⟩

end Joint

/-- Extra one-run data to read the actual occurrence labels. The separate
trace lists include both sound families. No additivity estimate is assumed. -/
structure Incidence (u : FiniteStrips.Run) (x y : ℝ) (ok : Piece → Prop) where
  diagram : PrefixLink.CrossingGeometry.Diagram
  n : ℕ
  record : StripIncidence.Record diagram n
  read : record.Read u x y ok
  start : StripIncidence.Section u x (diagram.history.sounds 0) ok
  last : StripIncidence.Section u y (diagram.history.sounds n) ok

/-- Local inputs for producing all the backward estimates on one chain
of time steps. The exact identification is on good closed arcs. -/
structure Data (c : Constants) (μ : SignedMeasure Circle) (g : Set ℝ) (X : Model) (m : ℕ) where
  p : Sound.Coefficients
  b : ℝ
  k : ℝ
  geometry : Sound.Geometry p X b k (m+1)
  sound : 0 < b
  contact : 0 ≤ k
  small : 2*b + (2*k + b^2) ≤ p.radius
  count : ((m+1 : ℕ) : ℝ) * Sound.runScale b k ≤ p.radius
  short : X.T (m+1) - X.T 0 ≤ 1
  coeff : coefficient X.c X.C X.W ≤ c.H
  good : ∀ x ∈ g, X.good (m+1) x
  signed : ∀ j, GoodEnds g j → (X.exact (m+1) (ends j)).net = μ j.carrier
  incidence : ∀ i < m+1, ∀ e ∈ X.mesh i, FiniteStrips.Local X i e (X.run i e) →
    Nonempty (Incidence (X.run i e) (X.T i) (X.T (i+1)) (Sound.eligible X i))

namespace Joint

variable (d : Joint X L (m+1) η) (data : Data c μ g X m)

def terminal (hj : GoodEnds g j) (hl : j ∈ L)
    (he : c.H * (((m+1 : ℕ) : ℝ) * η) ≤ e) :
    Terminal c μ j (d.runs j) X.A X.κ (X.T (m+1) - X.T 0) e :=
  Terminal.ofMember (d.member j hl) data.geometry data.sound data.contact data.small
    data.count rfl data.short data.coeff he (ends_spec hj).2.2.2.le (data.signed j hj)

include data in
theorem row (hj : GoodEnds g j) (hl : j ∈ L) (s : Selection μ g j ε)
    (sub : s.pieces ⊆ L) (hi : i < m+1) : Row s.pieces (d.runs j) d.runs i := by
  have step := (d.cert j hl).step i hi
  obtain ⟨inc⟩ := data.incidence i hi (d.cut i).mesh step.mem step.fine.run
  exact s.row hj (d.order (i+1) hi) inc.read step.fine.run.side inc.start inc.last
    (d.eligible hi hl) (fun _ h => d.eligible hi (sub h))
    (d.reads i j) (fun k _ => d.reads i k)

/-- All subdivision fields and the terminal width from one joint choice. -/
def refinement (hj : GoodEnds g j) (hl : j ∈ L) (s : Selection μ g j (E / 4))
    (sub : s.pieces ⊆ L) (hE : 0 ≤ E)
    (fine : c.H * (((m+1 : ℕ) : ℝ) * η) ≤ allowance L E) :
    Refinement c (d.runs j) X.A X.κ (X.T (m+1) - X.T 0) E s where
  parent := d.terminal data hj hl (fine.trans
    (div_le_self hE (by linarith only [Nat.cast_nonneg L.card (α := ℝ)])))
  child := d.runs
  terminal k hk := d.terminal data (s.good k hk) (sub hk) (fine.trans (by
    have hn : (s.pieces.card : ℝ) ≤ L.card := by exact_mod_cast Finset.card_le_card sub
    unfold allowance
    exact div_le_div_of_nonneg_left hE (by positivity) (by linarith only [hn])))
  steps _ _ := rfl
  rows _ hi := d.row data hj hl s sub hi

end Joint

/-- Make all choices after the arcs are fixed, at an arbitrarily small
common tolerance. The resulting parent runs are available to the external
long budget, including the case of an empty family. -/
theorem Data.refinements (data : Data c μ g X m) {J : Finset Arc} {δ : ℝ}
    (hj : ∀ j ∈ J, GoodEnds g j) (hE : 0 < E) (hδ : 0 < δ)
    (s : ∀ j ∈ J, Selection μ g j (E / 4)) :
    ∃ (L : Finset Arc) (η : ℝ) (d : Joint X L (m+1) η), J ⊆ L ∧
      (∀ j ∈ L, GoodEnds g j) ∧ 0 < η ∧ η ≤ δ ∧
      ∀ j, ∀ h : j ∈ J, Nonempty
        (Refinement c (d.runs j) X.A X.κ (X.T (m+1) - X.T 0) E (s j h)) := by
  classical
  let L := J ∪ J.attach.biUnion (fun j => (s j.val j.property).pieces)
  have sub : J ⊆ L := Finset.subset_union_left
  have inside (j) (h : j ∈ J) : (s j h).pieces ⊆ L :=
    fun _ hk => Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨⟨j,h⟩, Finset.mem_attach _ _, hk⟩)
  have good : ∀ j ∈ L, GoodEnds g j := by
    intro j h
    rcases Finset.mem_union.mp h with h | h
    · exact hj j h
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp h
    exact (s k.val k.property).good _ hk
  let η := min δ (allowance L E / (c.H * ((m+1 : ℕ) : ℝ)))
  have hp : 0 < c.H * ((m+1 : ℕ) : ℝ) := mul_pos (zero_lt_one.trans_le c.one) (by positivity)
  have hη : 0 < η := lt_min hδ (div_pos (allowance_pos L hE) hp)
  have fine : c.H * (((m+1 : ℕ) : ℝ) * η) ≤ allowance L E := by
    rw [← mul_assoc]
    exact (le_div_iff₀' hp).mp (min_le_right _ _)
  obtain ⟨d⟩ := joint data.geometry.inputs hη good data.good
  exact ⟨L, η, d, sub, good, hη, min_le_left _ _, fun j h =>
    ⟨d.refinement data (hj j h) (sub h) (s j h) (inside j h) hE.le fine⟩⟩

/-- Complete backward construction. The only remaining family estimate
is the long-step budget for the parent runs on sufficiently fine meshes. -/
theorem Data.backward (data : Data c μ g X m) {J : Finset Arc} {δ k G : ℝ}
    (hμ : NoAtoms (Part.positive.mass μ : Measure Circle)) (hg : Dense g)
    (hj : ∀ j ∈ J, GoodEnds g j) (hE : 0 < E) (hδ : 0 < δ)
    (time : 1 / 2 ≤ X.T (m+1) - X.T 0)
    (budget : ∀ L : Finset Arc, J ⊆ L → (∀ j ∈ L, GoodEnds g j) →
      ∀ η ∈ Ioc 0 δ, ∀ d : Joint X L (m+1) η,
        Nonempty (CompressionLink.Steps c J (fun j => (d.runs j).star)
          (fun j => (d.runs j).sbar X.A) k G E)) :
    Nonempty (CompressionLink.Backward c (Part.variation.mass μ) (Part.positive.mass μ)
      J k G E) := by
  apply exists_backward (A := X.A) (κ := X.κ) hμ hg hj hE
  intro s
  obtain ⟨L, η, d, sub, good, hη, fine, ref⟩ := data.refinements hj hE hδ s
  exact ⟨d.runs, _, time, budget L sub good η ⟨hη,fine⟩ d, ref⟩

end Joint

end BackEvolution
end PeriodicEuler
end
end
