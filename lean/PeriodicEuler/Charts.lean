-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Mean

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology ContDiff NNReal
namespace PeriodicEuler

/-- Both distance estimates on a common neighbourhood of a point. -/
private def LocalBounds (f : State → State) (a : State) : Prop :=
  ∃ W ∈ 𝓝 a, ∃ K : ℝ, 0 < K ∧ ∀ x ∈ W, ∀ y ∈ W,
    dist (f x) (f y) ≤ K * dist x y ∧ dist x y ≤ K * dist (f x) (f y)

private theorem localBounds_of_deriv {a : State} {f : State → State} {D : State →L[ℝ] State}
    (hd : HasStrictFDerivAt f D a) (hk : ∀ w, D w = 0 → w = 0) : LocalBounds f a := by
  have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 hk
  let e : State ≃L[ℝ] State :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
  have he : HasStrictFDerivAt f (e : State →L[ℝ] State) a := hd
  obtain ⟨W, ha, hW, hw⟩ := he.approximates_deriv_on_open_nhds
  obtain ⟨A, hA⟩ : ∃ A, LipschitzWith A (W.domRestrict f) := ⟨_, hw.lipschitzWith⟩
  obtain ⟨B, hB⟩ : ∃ B, AntilipschitzWith B (W.domRestrict f) :=
    ⟨_, hw.antilipschitzWith (e.subsingleton_or_nnNorm_symm_pos.imp id fun hp =>
      NNReal.half_lt_self (inv_pos.mpr hp).ne')⟩
  refine ⟨W, hW.mem_nhds ha, max 1 (max (A : ℝ) (B : ℝ)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx y hy => ⟨?_, ?_⟩⟩
  · exact (hA.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg)
  · exact (hB.le_mul_dist ⟨x, hx⟩ ⟨y, hy⟩).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)

variable {G : Gas}

/-- Differentiate the energy in the volume variable while keeping entropy as a parameter. -/
private theorem pressure_smooth {z : ℝ × ℝ} (he : ContDiffAt ℝ ∞ G.energy z) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => G.p q.1 q.2) z := by
  let F := fun (q : ℝ × ℝ) (v : ℝ) => G.energy (v, q.2)
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (z, z.1) :=
    he.comp (z, z.1) (f := fun w : (ℝ × ℝ) × ℝ => (w.2, w.1.2)) (by fun_prop)
  have hd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => fderiv ℝ (F q) q.1) z :=
    ContDiffAt.fderiv (f := F) (g := Prod.fst) hF contDiffAt_fst (by simp)
  exact (hd.clm_apply (contDiffAt_const (c := (1 : ℝ)))).neg

-- In the following two maps, the input coordinates are (u, v, S).
private def toState (G : Gas) (y : State) : State :=
  (y.1, G.p y.2.1 y.2.2, y.2.2)

private def toConserved (G : Gas) (y : State) : State :=
  (y.2.1, y.1, G.energy y.2 + y.1 ^ 2 / 2)

/-- Only the volume direction can lie in the kernel, and pressure detects that direction. -/
private theorem state_bounds {a : State} (he : ContDiffAt ℝ ∞ G.energy a.2)
    (hp : deriv (fun v => G.p v a.2.2) a.2.1 < 0) : LocalBounds (toState G) a := by
  let P := fun q : ℝ × ℝ => G.p q.1 q.2
  let D := fderiv ℝ P a.2
  have hd : HasStrictFDerivAt P D a.2 := (pressure_smooth he).hasStrictFDerivAt_fderiv one_ne_zero
  have haxis : D (1, 0) ≠ 0 := by
    have hc : HasDerivAt (fun v => (v, a.2.2)) (1, 0) a.2.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have h : deriv (fun v => G.p v a.2.2) a.2.1 = D (1, 0) :=
      (hd.hasFDerivAt.comp_hasDerivAt_of_eq a.2.1 hc rfl).deriv
    rw [← h]
    exact hp.ne
  have hu := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := a)
  have hvs := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := a)
  refine localBounds_of_deriv (hu.prodMk ((hd.comp a hvs).prodMk hvs.snd)) ?_
  rintro ⟨u, v, s⟩ h
  change (u, D (v, s), s) = (0, 0, 0) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, hv, rfl⟩ := h
  have hz : v • D (1, 0) = 0 := by
    rw [← map_smul]
    simpa using hv
  have hzero := (smul_eq_zero.mp hz).resolve_right haxis
  subst v
  rfl

/-- After fixing volume and velocity the energy derivative is the positive temperature. -/
private theorem conserved_bounds {a : State} (he : ContDiffAt ℝ ∞ G.energy a.2)
    (ht : 0 < deriv (fun S => G.energy (a.2.1, S)) a.2.2) :
    LocalBounds (toConserved G) a := by
  let E := fun y : State => G.energy y.2 + y.1 ^ 2 / 2
  have hE : ContDiffAt ℝ 1 E a :=
    ((he.of_le (by simp)).comp a contDiffAt_snd).add ((contDiffAt_fst.pow 2).div_const 2)
  let D := fderiv ℝ E a
  have hd : HasStrictFDerivAt E D a := hE.hasStrictFDerivAt_fderiv one_ne_zero
  have haxis : D (0, 0, 1) ≠ 0 := by
    have hc : HasDerivAt (fun S => (a.1, a.2.1, S)) (0, 0, 1) a.2.2 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have h : deriv (fun S => G.energy (a.2.1, S) + a.1 ^ 2 / 2) a.2.2 = D (0, 0, 1) :=
      (hd.hasFDerivAt.comp_hasDerivAt_of_eq a.2.2 hc rfl).deriv
    rw [← h, deriv_add_const]
    exact ht.ne'
  have hu := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := a)
  have hv := (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := a)).fst
  refine localBounds_of_deriv (hv.prodMk (hu.prodMk hd)) ?_
  rintro ⟨u, v, s⟩ h
  change (v, u, D (u, v, s)) = (0, 0, 0) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hs⟩ := h
  have hz : s • D (0, 0, 1) = 0 := by
    rw [← map_smul]
    simpa using hs
  have hzero := (smul_eq_zero.mp hz).resolve_right haxis
  subst s
  rfl

/-- Near a regular state, the conserved variables and the state coordinates control
each other's distances with a common positive constant. -/
theorem Gas.Regular.exists_chartBounds {base : State} (h : G.Regular base) :
    ∃ V ∈ 𝓝 base, ∃ L : ℝ, ChartBounds G V L := by
  obtain ⟨U, hU, ha, he, _, hsign, hinv⟩ := h.localLaw
  let lift : State → State := fun x => (x.1, G.vol x.2, x.2.2)
  have he' : ContDiffAt ℝ ∞ G.energy (lift base).2 := he.contDiffAt (hU.mem_nhds ha)
  obtain ⟨ht, hp, _⟩ := hsign _ ha
  obtain ⟨W, hW, A, hA, hP⟩ := state_bounds (a := lift base) he' hp
  obtain ⟨T, hT, B, hB, hQ⟩ := conserved_bounds (a := lift base) he' ht
  have hv : ContinuousAt G.vol base.2 := h.chart
  have hl : ContinuousAt lift base :=
    continuousAt_fst.prodMk ((hv.comp continuousAt_snd).prodMk continuousAt_snd.snd)
  let V := {x | lift x ∈ W ∧ lift x ∈ T ∧ toState G (lift x) = x}
  have hV : V ∈ 𝓝 base := by
    filter_upwards [hl.preimage_mem_nhds hW, hl.preimage_mem_nhds hT,
      (continuousAt_snd (p := base)).tendsto.eventually hinv] with x hx hy hz
    exact ⟨hx, hy, Prod.ext rfl (Prod.ext hz.2.2 rfl)⟩
  have hstate (x : State) (hx : x ∈ V) (y : State) (hy : y ∈ V) :
      dist x y ≤ A * dist (lift x) (lift y) ∧ dist (lift x) (lift y) ≤ A * dist x y := by
    have hd := hP (lift x) hx.1 (lift y) hy.1
    rw [hx.2.2, hy.2.2] at hd
    exact hd
  refine ⟨V, hV, A * B, mul_pos hA hB, ?_, ?_⟩
  · intro x hx y hy
    rw [mul_comm A B, mul_assoc]
    exact (hQ (lift x) hx.2.1 (lift y) hy.2.1).1.trans
      (mul_le_mul_of_nonneg_left (hstate x hx y hy).2 hB.le)
  · intro x hx y hy
    rw [mul_assoc]
    exact (hstate x hx y hy).1.trans
      (mul_le_mul_of_nonneg_left (hQ (lift x) hx.2.1 (lift y) hy.2.1).2 hA.le)

end PeriodicEuler
end
end
