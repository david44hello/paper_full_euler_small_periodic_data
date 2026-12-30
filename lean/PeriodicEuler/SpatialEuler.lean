-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.MassUnits
public import PeriodicEuler.SpaceChange

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

/-!
# Spatially periodic data

The mass-coordinate results require no change-of-coordinates theorem.
This application uses the direction from mass to space in Wagner's
equivalence of weak solutions, away from vacuum.
-/

def Gas.densityAt (G : Gas) (z : State) := (G.volumeAt z)⁻¹

/-- The physical equations on a cylinder of circumference Q, in the state
variables (velocity, pressure, entropy). All densities and fluxes are
locally integrable, including the endpoint sections. -/
def SpatialLaws (Q : ℝ) (G : Gas) (V : Flow) (T : ℝ) : Prop :=
  let ρ := G.densityAt
  (∀ f ∈ ([ρ, fun z => ρ z * velocity z, fun z => ρ z * G.energyAt z,
          fun z => ρ z * entropy z, fun z => ρ z * velocity z ^ 2 + pressure z,
          fun z => (ρ z * G.energyAt z + pressure z) * velocity z,
          fun z => ρ z * entropy z * velocity z] : List (State → ℝ)),
      IntegrableOn (Function.uncurry (field V f)) (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) Q) ∧
      ∀ t ∈ Icc 0 T, IntegrableOn (field V f t) (Icc 0 Q)) ∧
  ConservesAt Q (field V ρ) (field V (fun z => ρ z * velocity z)) T ∧
  ConservesAt Q (field V (fun z => ρ z * velocity z))
    (field V (fun z => ρ z * velocity z ^ 2 + pressure z)) T ∧
  ConservesAt Q (field V (fun z => ρ z * G.energyAt z))
    (field V (fun z => (ρ z * G.energyAt z + pressure z) * velocity z)) T ∧
  ∀ φ, TestAt Q φ → (∀ t x, 0 ≤ φ t x) →
    weakIntegralAt Q (field V (fun z => ρ z * entropy z))
      (field V (fun z => ρ z * entropy z * velocity z)) φ T ≤
    pairingAt Q (field V (fun z => ρ z * entropy z)) φ T -
      pairingAt Q (field V (fun z => ρ z * entropy z)) φ 0

def SpatialSolution (Q : ℝ) (G : Gas) (u : Profile) (V : Flow) : Prop :=
  V 0 = u ∧ ∀ t ≥ 0, PeriodBVAt Q (V t) ∧ (∀ x, InChart G (V t x)) ∧ SpatialLaws Q G V t

/-- Forward weak change of coordinates, in the periodic, positive-volume case
of D. H. Wagner, J. Differential Equations 68 (1987), 118–136,
Theorem 1 and Section 2. See also (3.1) and Theorem 2.
The balances include the two time traces. The datum fixes the origin.
No solution construction, smallness threshold or variation estimate in
the new coordinates is included in this input. -/
def Wagner (G : Gas) : Prop :=
  ∀ (P Q : ℝ), 0 < P → 0 < Q → ∀ (u : Profile) (U : Flow),
    EntropySolutionAt P G u U →
    (∀ t ≥ 0, (∫ m in (0 : ℝ)..P, G.volumeAt (U t m)) = Q) →
    (∃ K : Set State, IsCompact K ∧ (∀ z ∈ K, G.Regular z) ∧
      ∀ t ≥ 0, ∀ m, U t m ∈ K) →
    (∀ T ≥ 0, ∃ L ≥ (0:ℝ), ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      (∫ m in (0:ℝ)..P, dist (U s m) (U t m)) ≤ L * (t-s)) →
    ∃ X : ℝ → (ℝ ≃o ℝ), X 0 0 = 0 ∧
      (∀ t ≥ 0, ∀ a b, X t b - X t a = ∫ m in a..b, G.volumeAt (U t m)) ∧
      (∃ L, ∀ m, LipschitzOnWith L (fun t => X t m) (Ici 0)) ∧
      (∀ᵐ z : ℝ × ℝ, 0 < z.1 →
        HasDerivAt (fun t => X t z.2) (velocity (U z.1 z.2)) z.1) ∧
      ∀ t ≥ 0, SpatialLaws Q G (fun s => U s ∘ (X s).symm) t

variable {G : Gas} {base : State} {P Q r C E δ : ℝ} {u : Profile} {U : Flow}

/-- Simultaneous dilation of mass and time preserves the Lipschitz constant. -/
theorem Slab.scale_gap {T L : ℝ} (hP : 0 < P) (h : Slab U (T / P) L)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ m in (0:ℝ)..P, dist (massRescale P U s m) (massRescale P U t m)) ≤ L * (t-s) := by
  have le := h.time (s/P) (t/P) (div_nonneg hs hP.le)
    (div_le_div_of_nonneg_right hst hP.le) (div_le_div_of_nonneg_right ht hP.le)
  let f := fun m => dist (massRescale P U s m) (massRescale P U t m)
  have eq := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f P
  rw [smul_eq_mul, mul_zero, mul_one] at eq
  change (∫ m in (0:ℝ)..P, f m) ≤ _
  rw [← eq]
  simp only [f, massRescale, mul_div_cancel_left₀ _ hP.ne']
  refine (mul_le_mul_of_nonneg_left le hP.le).trans_eq ?_
  rw [← sub_div, mul_left_comm, mul_div_cancel₀ _ hP.ne']

/-- The mass solution and the physical solution are related on every
slice, with the same physical period throughout. -/
def SpatialPair (P Q : ℝ) (G : Gas) (u : Profile) (U V : Flow) : Prop :=
  ∃ (X : ℝ → (ℝ ≃o ℝ)) (lo hi : ℝ), 0 < lo ∧
    (∀ x, (X 0).symm x = ∫ y in (0:ℝ)..x, G.densityAt (u y)) ∧
    (∀ t ≥ 0, ∃ c : SpaceChange (field U G.volumeAt t) P Q lo hi,
      c.coord = X t ∧ V t = U t ∘ c.coord.symm ∧
        (∫ x in (0:ℝ)..Q, G.densityAt (V t x)) = P) ∧
    (∃ L, ∀ m, LipschitzOnWith L (fun t => X t m) (Ici 0)) ∧
    (∀ᵐ z : ℝ × ℝ, 0 < z.1 →
      HasDerivAt (fun t => X t z.2) (velocity (U z.1 z.2)) z.1)

/-- Existence and bounded variation in space. The constants are independent
of the physical period and of the datum. The limit and rates in LongTimeAt
are in the original mass coordinate, with period P and term P/t. -/
theorem spatialEuler (gas : G.Regular base) (line : CauchyTheory G base) (bv : RectBV.Theory)
    (change : Wagner G) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ Q > 0, ∀ δ ≤ d, ∀ u : Profile, SmallAt Q base u δ →
      let P := ∫ x in (0:ℝ)..Q, G.densityAt (u x)
      let M := fun x => ∫ y in (0:ℝ)..x, G.densityAt (u y)
      0 < P ∧ ∃ U V : Flow, SpatialSolution Q G u V ∧
        (∀ t ≥ 0, VarLeAt Q (V t) (C * δ)) ∧
        GlobalBoundAt P G (u ∘ Function.invFun M) U (C * δ) ∧ LongTimeAt P U C ∧
        SpatialPair P Q G u U V := by
  obtain ⟨theory,_⟩ := line.choose gas
  obtain ⟨r,hr,room,_,_,_,_,_,d,C,E,hd,_,hC,_,solve⟩ := periodic_data gas theory bv.interior.cylinder
  let m := gas.solver
  have fit : r ≤ m.radius := room.trans m.frozenBox.inside
  refine ⟨min d r,C,lt_min hd hr,hC,?_⟩
  intro Q hQ δ hδ u hu P M
  obtain ⟨hP,_,_,w,c,init,hw,_,unit,_⟩ :=
    m.spaceData hQ (u := u) (δ := δ) hu ((hδ.trans (min_le_right _ _)).trans fit)
  obtain ⟨Y,mx,asym⟩ := solve δ (hδ.trans (min_le_left _ _)) _ unit
  let U := massRescale P Y
  have sol : GlobalBoundAt P G (u ∘ c.coord) U (C * δ) :=
    asym.global.of_unitMass (u := u ∘ c.coord) hP
  have close (t : ℝ) (ht : 0 ≤ t) (a : ℝ) : U t a ∈ closedBall base m.radius :=
    closedBall_subset_closedBall fit (asym.confined _ (div_nonneg ht hP.le) (a/P))
  have period (t : ℝ) (ht : 0 ≤ t) : (∫ a in (0:ℝ)..P, G.volumeAt (U t a)) = Q := by
    rw [sol.1.volume_integral ht]
    exact (show (∫ a in (0:ℝ)..P, G.volumeAt ((u ∘ c.coord) a)) = Q by
      have e := c.period_eq
      rw [hw] at e
      exact e.symm)
  have lip (T : ℝ) (hT : 0 ≤ T) : ∃ L ≥ (0:ℝ), ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      (∫ a in (0:ℝ)..P, dist (U s a) (U t a)) ≤ L * (t-s) := by
    obtain ⟨L,hL⟩ := mx.slab (theory.bounds r hr) (show T/P ∈ Ici (0:ℝ) from div_nonneg hT hP.le)
    exact ⟨L,hL.nonneg,hL.scale_gap hP⟩
  obtain ⟨X,x0,inc,xtime,der,laws⟩ := change P Q hP hQ _ U sol.1 period
    ⟨_,isCompact_closedBall _ _,m.estimates.regular,close⟩ lip
  have M_eq (x : ℝ) : M x = c.coord.symm x := (init x).symm
  have inv_eq : Function.invFun M = ⇑c.coord := by
    funext a
    rw [show M = ⇑c.coord.symm from funext M_eq]
    apply c.coord.symm.injective
    rw [Function.invFun_eq (c.coord.symm.surjective a),OrderIso.symm_apply_apply]
  have origin : c.coord 0 = 0 := by
    apply c.coord.symm.injective
    rw [OrderIso.symm_apply_apply,init]
    simp
  have end0 : X 0 = c.coord := by
    ext b
    have dX := inc 0 le_rfl 0 b
    rw [x0,sub_zero,sol.1.1] at dX
    have dc := c.increment 0 b
    rw [origin,sub_zero] at dc
    simp only [hw] at dc
    exact dX.trans dc.symm
  let V : Flow := fun t => U t ∘ (X t).symm
  have datum : V 0 = u := by
    funext x
    simp only [V,Function.comp_apply,sol.1.1,end0,OrderIso.apply_symm_apply]
  obtain ⟨lo,hi,hl,bounds⟩ := m.volume_bounds
  have transport (t : ℝ) (ht : 0 ≤ t) :
      ∃ a : SpaceChange (field U G.volumeAt t) P Q lo hi, a.coord = X t := by
    have reg := (sol.1.2 t ht).1
    have vol := m.volume_slice (P := P) (u := U t) reg (close t ht)
    exact ⟨⟨X t,hP,hl,fun y => bounds _ (close _ ht y),vol.1,
      SpaceChange.integrable_slice hP vol _ _,(period t ht).symm,inc t ht⟩,rfl⟩
  refine ⟨hP,U,V,⟨datum,?_⟩,?_,by rw [inv_eq]; exact sol,asym.long.rescaleMass hP,
    X,lo,hi,hl,?_,?_,xtime,der⟩
  · intro t ht
    obtain ⟨a,e⟩ := transport t ht
    have reg := sol.1.2 t ht
    have eq : V t = U t ∘ a.coord.symm := by rw [e]
    exact ⟨eq.symm ▸ a.toSpace reg.1,fun x => reg.2.1 _,laws t ht⟩
  · intro t ht
    obtain ⟨a,e⟩ := transport t ht
    have b := sol.2 t ht
    refine ⟨b.1, ?_⟩
    change eVariationOn (U t ∘ (X t).symm) (Icc 0 Q) ≤ _
    rw [← e,a.variation_toSpace (sol.1.2 t ht).1.1]
    exact b.2
  · intro x
    rw [end0]
    exact init x
  · intro t ht
    obtain ⟨a,e⟩ := transport t ht
    have eq : V t = U t ∘ a.coord.symm := by rw [e]
    refine ⟨a,e,eq,?_⟩
    rw [eq]
    have vol := m.volume_slice (P := P) (u := U t) (sol.1.2 t ht).1 (close t ht)
    exact (a.symm vol).period_eq.symm

end PeriodicEuler
end
end
