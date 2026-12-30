-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LiftMass
public import PeriodicEuler.SampleTogether
public import PeriodicEuler.SliceLink

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace ArcTransfer

set_option autoImplicit false

open RunInput (Row Exact liftAt)
open PrefixLink (Measures)
open Decay (Piece)
open FiniteStrips (Short Ends Limit)
open Sound.SliceLink (arc)

/-! Transfer the two estimates of Lemma 3.4 to the terminal intervals of
Proposition 3.5. The three signed measures live in physical coordinates.
Only the choice of arc and the order of the acoustic families depend on
the strip coordinate. -/

/-- Only contacts contribute to the signed contact measure. -/
def contactWeight (f : FrontConvergence.Front) : ℝ :=
  match f.kind with
  | .contact => entropy f.right - entropy f.left
  | _ => 0

theorem abs_contactWeight (f : FrontConvergence.Front) :
    |contactWeight f| = RunInput.contact f := by
  cases hf : f.kind <;> simp [contactWeight, RunInput.contact, hf]

def atoms (p : Row) (v : Fin p.m → ℝ) : SignedMeasure Circle :=
  ∑ i, VectorMeasure.dirac ((p.front i).x : Circle) (v i)

/-- Combine coincident signed atoms before taking any variation. -/
def rowMeasures (p : Row) : Measures where
  w := atoms p (p.weight true)
  z := atoms p (p.weight false)
  contact := atoms p (fun i => contactWeight (p.front i))

def sound (m : Measures) (w : Bool) : SignedMeasure Circle :=
  if w then m.w else m.z

/-- In a reflected strip the z family occupies the principal slot.
Reflection preserves signed strengths. -/
def waves (m : Measures) (w : Bool) (s : Set Circle) : FiniteStrips.Waves where
  net := sound m w s
  mass
    | .w => (sound m w).totalVariation.real s
    | .z => (sound m (!w)).totalVariation.real s
    | .contact => m.contact.totalVariation.real s

theorem waves_V (m : Measures) (w : Bool) (s : Set Circle) :
    (waves m w s).V = m.w.totalVariation.real s + m.z.totalVariation.real s := by
  cases w
  · exact add_comm _ _
  · rfl

variable {F : RiemannSolver} {u : Profile} {a b B C k δ x y z : ℝ}

def exactWaves (h : Exact F u a b B C) (w : Bool) (I : Piece) :=
  waves (Sampling.packet h.profile) w (arc w I)

def rowWaves (p : Row) (w : Bool) (I : Piece) :=
  waves (rowMeasures p) w (arc w I)

/-- Identification with the terminal net in `Sound.Tracking.SolverSlice`. -/
theorem exact_net (h : Exact F u a b B C) (w : Bool) (I : Piece) :
    (exactWaves h w I).net = Sound.SliceLink.wave w (F.sounds u) (arc w I) := by
  rw [h.profile.sounds_eq]
  rfl

def lift (m : Measures) (z : ℝ) : Limits.Sound := fun f => (sound m f).map (liftAt z)

theorem exact_lift (h : Exact F u a b B C) (z : ℝ) :
    h.lift z = lift (Sampling.packet h.profile) z := by
  funext f
  cases f <;> rfl

theorem row_lift (p : Row) (z : ℝ) : p.lift z = lift (rowMeasures p) z := by
  funext f
  have eq : sound (rowMeasures p) f = atoms p (p.weight f) := by cases f <;> rfl
  unfold lift
  rw [eq]
  change _ = VectorMeasure.mapGm (liftAt z)
    (∑ i, VectorMeasure.dirac ((p.front i).x : Circle) (p.weight f i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply VectorMeasure.ext
  intro s hs
  have hm := (RunInput.measurableEmbedding_liftAt z).measurable
  rw [VectorMeasure.mapGm_apply, VectorMeasure.map_apply _ hm hs]
  by_cases hi : liftAt z ((p.front i).x : Circle) ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem hs hi, VectorMeasure.dirac_apply_of_mem (hm hs) hi]
  · rw [VectorMeasure.dirac_apply_of_notMem hi, VectorMeasure.dirac_apply_of_notMem
      (show ((p.front i).x : Circle) ∉ liftAt z ⁻¹' s from hi)]

theorem lift_arc (m : Measures) (f : Bool) (hx : z ≤ x) (hxy : x ≤ y) (hy : y ≤ z+1) :
    lift m z f (Ioc x y) = sound m f (Acoustic.arc x y) ∧
    Limits.tv (lift m z f) (Ioc x y) = (sound m f).totalVariation.real (Acoustic.arc x y) := by
  have he : liftAt z ⁻¹' Ioc x y = Acoustic.arc x y := by
    rw [RunInput.preimage_liftAt_Ioc, Localize.clamp_eq ⟨hx,hxy.trans hy⟩,
      Localize.clamp_eq ⟨hx.trans hxy,hy⟩]
    rfl
  unfold lift Limits.tv
  rw [VectorMeasure.map_apply _ (RunInput.measurableEmbedding_liftAt z).measurable
    measurableSet_Ioc, RunInput.mass_liftAt _ _ measurableSet_Ioc, he]
  exact ⟨rfl, rfl⟩

/-- The estimate on a lifted interval has exactly the outgoing variation
of the physical arc as its error multiplier, in either orientation. -/
theorem sharp_limit {μ ν : Measures} (w : Bool) (hx : z ≤ x) (hxy : x ≤ y) (hy : y ≤ z+1)
    (hs : Limits.Sharp (lift μ z) (lift ν z) (Ioc x y) k δ) :
    let v := waves ν w (Acoustic.arc x y)
    Limit v (waves μ w (Acoustic.arc x y)) (k * v.V + δ) := by
  have hv : Limits.V (lift ν z) (Ioc x y) = (waves ν w (Acoustic.arc x y)).V := by
    rw [Limits.V, (lift_arc ν true hx hxy hy).2, (lift_arc ν false hx hxy hy).2, waves_V]
    rfl
  have h := hs w
  rw [hv, (lift_arc ν w hx hxy hy).1, (lift_arc μ w hx hxy hy).1,
    (lift_arc μ w hx hxy hy).2, (lift_arc ν w hx hxy hy).2, add_assoc] at h
  exact ⟨h.1, h.2⟩

/-- One sequence for all physical cuts and endpoints. The index threshold
may depend on the cut, interval and tolerance. -/
def AllCuts (h : Exact F u a b B C) (p : ℕ → Row) (g : Set ℝ) (k : ℝ) : Prop :=
  ∀ z ∈ Ioo (0 : ℝ) 1, z ∈ g → ∀ x ∈ g, ∀ y ∈ g, z ≤ x → x ≤ y → y ≤ z+1 →
    ∀ δ > 0, ∀ᶠ n in atTop, Limits.Sharp (h.lift z) ((p n).lift z) (Ioc x y) k δ

/-- Exclude integers so that the left endpoint itself can serve as a cut
in the open reference period, even for arcs of length one. -/
def shifts (g : Set ℝ) : Set ℝ :=
  {x | x ∉ range (fun j : ℤ => (j : ℝ)) ∧ ∀ j : ℤ, x - j ∈ g}

/-- A common endpoint set for the two strip coordinates. -/
def good (g : Set ℝ) : Set ℝ := {x | x ∈ shifts g ∧ -x ∈ shifts g}

variable {g : Set ℝ} {h : Exact F u a b B C} {p : ℕ → Row} {I : Piece}

theorem good_subset (g : Set ℝ) : good g ⊆ g := by
  intro x hx
  simpa using hx.1.2 0

theorem good_ae (hg : ∀ᵐ x : ℝ, x ∈ g) : ∀ᵐ x : ℝ, x ∈ good g := by
  have hs : ∀ᵐ x : ℝ, x ∈ shifts g := by
    have hall : ∀ᵐ x : ℝ, ∀ j : ℤ, x - j ∈ g :=
      ae_all_iff.mpr fun j =>
        (measurePreserving_sub_right volume (j : ℝ)).quasiMeasurePreserving.ae hg
    exact ((countable_range (fun j : ℤ => (j : ℝ))).ae_notMem volume).and hall
  exact hs.and ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hs)

theorem arc_shift (x y : ℝ) (j : ℤ) :
    Acoustic.arc (x - j) (y - j) = Acoustic.arc x y := by
  have hp : Function.Periodic (fun t : ℝ => (t : Circle)) (j : ℝ) := by
    have hp₁ : Function.Periodic (fun t : ℝ => (t : Circle)) 1 := AddCircle.coe_add_period 1
    simpa only [mul_one] using hp₁.int_mul j
  ext q
  constructor
  · rintro ⟨t, ⟨hl, hr⟩, rfl⟩
    exact ⟨t + j, ⟨sub_lt_iff_lt_add.mp hl, le_sub_iff_add_le.mp hr⟩, hp t⟩
  · rintro ⟨t, ⟨hl, hr⟩, rfl⟩
    exact ⟨t - j, ⟨sub_lt_sub_right hl _, sub_le_sub_right hr _⟩, hp.sub_eq t⟩

/-- Shift both ends by the same integer after choosing physical coordinates.
There is no split at the old seam. -/
theorem choose_cut (w : Bool) (hI : Short I) (he : Ends (· ∈ good g) I) :
    ∃ x ∈ Ioo (0 : ℝ) 1, x ∈ g ∧ ∃ y ∈ g, x ≤ y ∧ y ≤ x+1 ∧
      Acoustic.arc x y = arc w I := by
  obtain ⟨l,r,hl,hr,hlr,hlen,ha⟩ : ∃ l r : ℝ, l ∈ shifts g ∧ r ∈ shifts g ∧
      l ≤ r ∧ r ≤ l+1 ∧ Acoustic.arc l r = arc w I := by
    cases w
    · exact ⟨-I.2, -I.1, he.2.2, he.1.2, neg_le_neg hI.1, by linarith only [hI.2], rfl⟩
    · exact ⟨I.1, I.2, he.1.1, he.2.1, hI.1, hI.2, rfl⟩
  have hlo : (⌊l⌋ : ℝ) < l :=
    lt_of_le_of_ne (Int.floor_le _) (fun eq => hl.1 ⟨⌊l⌋, eq⟩)
  refine ⟨l - ⌊l⌋, ⟨sub_pos.mpr hlo, Int.fract_lt_one l⟩, hl.2 _,
    r - ⌊l⌋, hr.2 _, sub_le_sub_right hlr _, ?_, (arc_shift l r _).trans ha⟩
  linarith only [hlen]

/-- Terminal estimates on a single strip. Both the sequence and the
endpoint predicate are independent of the interval and of the family. -/
theorem AllCuts.limits (hs : AllCuts h p g k) (w : Bool) (I : Piece)
    (hI : Short I) (he : Ends (· ∈ good g) I) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      let v := rowWaves (p n) w I
      Limit v (exactWaves h w I) (k * v.V + δ) := by
  obtain ⟨x, hx, hxg, y, hyg, hxy, hy, ha⟩ := choose_cut w hI he
  filter_upwards [hs x hx hxg x hxg y hyg le_rfl hxy hy δ hδ] with n hn
  rw [exact_lift, row_lift] at hn
  have ht := sharp_limit w le_rfl hxy hy hn
  rw [ha] at ht
  exact ht

theorem AllCuts.limits_ae (hs : AllCuts h p g k) (hg : ∀ᵐ x : ℝ, x ∈ g) :
    ∃ G : Set ℝ, G ⊆ g ∧ (∀ᵐ x : ℝ, x ∈ G) ∧
      ∀ (w : Bool) (I : Piece), Short I → Ends (· ∈ G) I → ∀ δ > 0,
        ∀ᶠ n in atTop,
          let v := rowWaves (p n) w I
          Limit v (exactWaves h w I) (k * v.V + δ) :=
  ⟨good g, good_subset g, good_ae hg, hs.limits⟩

/-- A finite initial segment of a sequence misses a neighborhood of zero
within a positive mesh, even if some mesh values are repeated. -/
theorem eventually_mesh {ε : ℕ → ℝ} {S : Set ℝ} {P : ℝ → Prop}
    (cover : S ⊆ range ε) (pos : ∀ e ∈ S, 0 < e) (hp : ∀ᶠ n in atTop, P (ε n)) :
    ∀ᶠ e in 𝓝[S] 0, P e := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  have fin := ((finite_Iio N).image ε).inter_of_left S
  have h₀ : (0 : ℝ) ∈ (ε '' Iio N ∩ S)ᶜ := fun he => (lt_irrefl _) (pos _ he.2)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (fin.isClosed.isOpen_compl.mem_nhds h₀)] with e he hv
  obtain ⟨n, rfl⟩ := cover he
  exact hN n (le_of_not_gt fun hn => hv ⟨⟨n, hn, rfl⟩, he⟩)

/-- The `FiniteStrips.Inputs.limits` field for a mesh covered by the
fixed sequence. Wave identifications are needed only on good intervals,
and the row identification may hold just eventually for each interval. -/
theorem AllCuts.model_limits (hs : AllCuts h p g k) (w : Bool)
    {X : FiniteStrips.Model} {i : ℕ} {ε : ℕ → ℝ}
    (coeff : k ≤ X.C * X.A^2)
    (cover : X.mesh i ⊆ range ε) (pos : ∀ e ∈ X.mesh i, 0 < e)
    (ends : ∀ x, X.good (i+1) x → x ∈ good g)
    (exact_id : ∀ I, Short I → Ends (X.good (i+1)) I →
      X.exact (i+1) I = exactWaves h w I)
    (row_id : ∀ I, Short I → Ends (X.good (i+1)) I → ∀ᶠ n in atTop,
      (X.run i (ε n)).waves I (X.T (i+1)) = rowWaves (p n) w I) :
    ∀ I, Short I → Ends (X.good (i+1)) I → ∀ δ > 0,
      ∀ᶠ e in 𝓝[X.mesh i] 0,
        let v := (X.run i e).waves I (X.T (i+1))
        Limit v (X.exact (i+1) I) (X.C * X.A^2 * v.V + δ) := by
  intro I hI he δ hδ
  apply eventually_mesh cover pos
  have hg : Ends (· ∈ good g) I := ⟨ends _ he.1, ends _ he.2⟩
  filter_upwards [hs.limits w I hI hg δ hδ, row_id I hI he] with n hn hr
  rw [hr, exact_id I hI he]
  have hv : 0 ≤ (rowWaves (p n) w I).V := by
    rw [rowWaves, waves_V]
    exact add_nonneg measureReal_nonneg measureReal_nonneg
  have le := add_le_add_left (mul_le_mul_of_nonneg_right coeff hv) δ
  exact ⟨hn.net.trans le, hn.mass.trans (add_le_add_right le _)⟩

end ArcTransfer
end PeriodicEuler
end
end
