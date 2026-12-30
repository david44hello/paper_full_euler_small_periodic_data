-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PhysicalEvents

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff NNReal
namespace PeriodicEuler
namespace SimpleFront
open PhysicalTimes SingleSolver ContactInteraction
open UnitInteractions (Event)
open FrozenFront (Wave)

set_option autoImplicit false

/-! # The simplified physical solver

Prescribe signed strengths in spatial order z, contact, w. The fast curve
takes its right state as argument, so first solve for that state locally.
After superposition the remaining jump to the original right datum is the
nonphysical front. -/

variable {G : Gas} {base U P R A B : State} {a : LocalProfile.Curves G base}
  {m : GasSolver G base} {α k β α' k' β' δ r x y z : ℝ}

private theorem ds_smooth {s : ℝ} {c : LocalProfile.Curve base s}
    (hf : ContDiffAt ℝ 1 c.factor (0,base)) :
    ContDiffAt ℝ 1 (fun q : ℝ × State => c.ds q.1 q.2) (0,base) := by
  have he (t : ℝ) : Interaction.shock t ^ 3 = Interaction.shock t ^ 2 * (-t) := by
    rcases le_total t 0 with h | h
    · simp [Interaction.shock, max_eq_left (neg_nonneg.mpr h), pow_succ]
    · simp [Interaction.shock, max_eq_right (neg_nonpos.mpr h)]
  simp only [LocalProfile.Curve.ds, he]
  have hs : ContDiffAt ℝ 1 (fun q : ℝ × State => Interaction.shock q.1 ^ 2) (0,base) :=
    WaveSplice.shock_sq_contDiff.contDiffAt.comp ((0 : ℝ),base) contDiffAt_fst
  exact (hs.mul contDiffAt_fst.neg).mul hf

private theorem w_zero (a : LocalProfile.Curves G base) :
    ∀ᶠ R in 𝓝 base, wStart a (0,R) = R := by
  filter_upwards [a.w.zero] with R hR
  simp [wStart, hR, velocity, pressure, entropy]

/-- The two local inverse identities hold for either sign of the strength. -/
structure Forward (a : LocalProfile.Curves G base) where
  wEnd : ℝ × State → State
  smooth : ContDiffAt ℝ 1 wEnd (0,base)
  at_base : wEnd (0,base) = base
  solve : ∀ᶠ q : ℝ × State in 𝓝 (0,base), wStart a (q.1,wEnd q) = q.2
  recover : ∀ᶠ q : ℝ × State in 𝓝 (0,base), wEnd (q.1,wStart a q) = q.2

/-- In the equation wStart(β,R) − B = 0, the R derivative at zero
strength is the identity because wStart(0,R) = R near the base. -/
theorem exists_forward (hw : ContDiffAt ℝ 1 a.w.factor (0,base)) :
    Nonempty (Forward a) := by
  let p := ((0 : ℝ),base)
  let F := fun q : (ℝ × State) × State => wStart a (q.1.1,q.2) - q.1.2
  have hW : ContDiffAt ℝ 1 (wStart a) p :=
    (contDiffAt_snd.fst.sub contDiffAt_fst).prodMk
      ((contDiffAt_snd.snd.fst.sub a.w.smooth).prodMk
        (contDiffAt_snd.snd.snd.sub (ds_smooth hw)))
  have hf : ContDiffAt ℝ 1 F (p,base) :=
    (hW.comp (p,base) (f := fun q : (ℝ × State) × State => (q.1.1,q.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have hz : F (p,base) = 0 := sub_eq_zero.mpr (w_zero a).self_of_nhds
  let L := fderiv ℝ F (p,base) ∘L ContinuousLinearMap.inr ℝ (ℝ × State) State
  have hd : HasFDerivAt (fun R => F (p,R)) L base :=
    (hf.differentiableAt one_ne_zero).hasFDerivAt.comp base (hasFDerivAt_prodMk_right p base)
  have hid : HasFDerivAt (fun R => F (p,R)) (ContinuousLinearMap.id ℝ State) base := by
    apply ((hasFDerivAt_id (𝕜 := ℝ) base).sub_const base).congr_of_eventuallyEq
    filter_upwards [w_zero a] with R hR
    exact congrArg (· - base) hR
  have hi : L.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ State, hid.unique hd⟩
  let g := hf.implicitFunction one_ne_zero hi
  have huniq : ∀ᶠ q in 𝓝 (p,base), F q = 0 ↔ g q.1 = q.2 := by
    simpa only [hz] using hf.eventually_apply_eq_iff_implicitFunction one_ne_zero hi
  refine ⟨⟨g, hf.contDiffAt_implicitFunction one_ne_zero hi,
    hf.implicitFunction_apply_self one_ne_zero hi, ?_, ?_⟩⟩
  · have h : ∀ᶠ q in 𝓝 p, F (q,g q) = 0 := by
      simpa only [hz] using hf.eventually_apply_implicitFunction one_ne_zero hi
    exact h.mono fun _ hq => sub_eq_zero.mp hq
  · have ht : Tendsto (wStart a) (𝓝 p) (𝓝 base) := by
      simpa only [p, (w_zero a).self_of_nhds] using hW.continuousAt.tendsto
    have hq : Tendsto (fun q : ℝ × State => ((q.1,wStart a q),q.2))
        (𝓝 p) (𝓝 (p,base)) :=
      (continuousAt_fst.tendsto.prodMk_nhds ht).prodMk_nhds continuousAt_snd.tendsto
    exact (hq.eventually huniq).mono fun _ h => h.mp (sub_self _)

/-- The contact leaves velocity and pressure fixed. -/
def contact (A : State) (k : ℝ) : State := (velocity A, pressure A, entropy A + k)

theorem contact_jump (A : State) (k : ℝ) : Jump A (contact A k) k :=
  ⟨rfl,rfl,add_sub_cancel_left _ _⟩

theorem contact_eq (h : Jump A B k) : contact A k = B :=
  Prod.ext h.vel (Prod.ext h.press (by
    change entropy A + k = entropy B
    rw [← h.ent, add_sub_cancel]))

/-- Signed strengths follow the left datum in spatial order. -/
abbrev Data := State × ℝ × ℝ × ℝ

def Small (δ α k β : ℝ) : Prop := |α| ≤ δ ∧ |k| ≤ δ ∧ |β| ≤ δ

theorem data_mem : (U,α,k,β) ∈ closedBall ((base,0,0,0) : Data) δ ↔
    U ∈ closedBall base δ ∧ Small δ α k β := by
  simp only [mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff, Small]

namespace Forward

variable (f : Forward a)

/-- Final physical state, just before any nonphysical correction. -/
def endpoint (U : State) (α k β : ℝ) : State :=
  f.wEnd (β,contact (zEnd a (α,U)) k)

/-- Any solver following the same small pressure branch is recovered
locally. This identity uses just the jump equations and smallness of β. -/
theorem accurate {F : RiemannSolver} (h : a.Solves F) :
    ∀ᶠ q : State × State in 𝓝 (base,base),
      f.endpoint q.1 (F.α q.1 q.2) (F.k q.1 q.2) (F.β q.1 q.2) = q.2 := by
  have hr := (h.small.prodMk_nhds (continuousAt_snd (p := (base,base))).tendsto).eventually
    f.recover
  filter_upwards [hr,h.pressure_jump,h.z_jump,h.w_jump] with q hi hp hz hw
  have hc : Jump (zEnd a (F.α q.1 q.2,q.1)) (wStart a (F.β q.1 q.2,q.2)) (F.k q.1 q.2) := by
    constructor
    · change velocity q.1 + F.α q.1 q.2 = velocity q.2 - F.β q.1 q.2
      rw [RiemannSolver.α, RiemannSolver.β, add_sub_cancel, sub_sub_cancel]
    · change pressure q.1 + a.z.dp (F.α q.1 q.2,q.1) =
        pressure q.2 - a.w.dp (F.β q.1 q.2,q.2)
      linarith only [hp]
    · change entropy q.2 - a.w.ds (F.β q.1 q.2) q.2 -
        (entropy q.1 + a.z.ds (F.α q.1 q.2) q.1) = F.k q.1 q.2
      rw [← hz, ← hw, RiemannSolver.sz, RiemannSolver.sw, add_sub_cancel, sub_sub_cancel]
      rfl
  rw [endpoint,contact_eq hc]
  exact hi

/-- The two contact traces and the endpoint, in order. -/
def path (q : Data) : State × State × State :=
  let A := zEnd a (q.2.1,q.1)
  (A,contact A q.2.2.1,f.endpoint q.1 q.2.1 q.2.2.1 q.2.2.2)

theorem path_base : f.path (base,0,0,0) = (base,base,base) := by
  have hz : zEnd a (0,base) = base := by
    simp [zEnd, a.z.zero.self_of_nhds, velocity, pressure, entropy]
  have hc : contact base 0 = base := by simp [contact, velocity, pressure, entropy]
  simp only [path, endpoint, hz, hc, f.at_base]

theorem path_smooth (hz : ContDiffAt ℝ 1 a.z.factor (0,base)) :
    ContDiffAt ℝ 1 f.path (base,0,0,0) := by
  let p : Data := (base,0,0,0)
  let A := fun q : Data => zEnd a (q.2.1,q.1)
  let B := fun q : Data => contact (A q) q.2.2.1
  have hs : ContDiffAt ℝ 1 (zEnd a) (0,base) :=
    (contDiffAt_snd.fst.add contDiffAt_fst).prodMk
      ((contDiffAt_snd.snd.fst.add a.z.smooth).prodMk
        (contDiffAt_snd.snd.snd.add (ds_smooth hz)))
  have hA : ContDiffAt ℝ 1 A p :=
    hs.comp p (f := fun q : Data => (q.2.1,q.1)) (contDiffAt_snd.fst.prodMk contDiffAt_fst)
  have hB : ContDiffAt ℝ 1 B p :=
    hA.fst.prodMk (hA.snd.fst.prodMk (hA.snd.snd.add contDiffAt_snd.snd.fst))
  have h0 : B p = base := congrArg (fun q => q.2.1) f.path_base
  have hw : ContDiffAt ℝ 1 f.wEnd (p.2.2.2,B p) := by rw [h0]; exact f.smooth
  exact hA.prodMk (hB.prodMk (hw.comp p (f := fun q : Data => (q.2.2.2,B q))
    (contDiffAt_snd.snd.snd.prodMk hB)))

end Forward

variable {p : PhysicalEvents.Box m}

/-- The larger input box takes arbitrary signed strengths. The smaller
state ball allows both the accurate fan and signed superposition to fit
in that box for every binary collision. -/
structure Box (p : PhysicalEvents.Box m) where
  f : Forward m.curves
  δ : ℝ
  pos : 0 < δ
  inside : δ ≤ p.radius
  unit : δ ≤ 1
  C : ℝ≥0
  lip : LipschitzOnWith C f.path (closedBall (base,0,0,0) δ)
  states : ∀ q ∈ closedBall ((base,0,0,0) : Data) δ,
    f.path q ∈ closedBall (base,base,base) p.radius ∧
    wStart m.curves (q.2.2.2,(f.path q).2.2) = (f.path q).2.1
  recover : ∀ q ∈ closedBall ((0 : ℝ),base) δ, f.wEnd (q.1,wStart m.curves q) = q.2
  radius : ℝ
  positive : 0 < radius
  size : 4 * radius ≤ δ
  fan : ∀ U ∈ closedBall base radius, ∀ R ∈ closedBall base radius,
    Fan m (closedBall base (δ / 2)) U R

/-- Shrink any joint physical chart. The gas solver supplies the
regularity of the two entropy factors. -/
theorem exists_box (p : PhysicalEvents.Box m) : Nonempty (Box p) := by
  obtain ⟨f⟩ := exists_forward (a := m.curves) (m.factorW.of_le (by simp))
  have hs := f.path_smooth (m.factorZ.of_le (by simp))
  obtain ⟨C,V,hV,hC⟩ := hs.exists_lipschitzOnWith
  have ht : Tendsto f.path (𝓝 (base,0,0,0)) (𝓝 (base,base,base)) := by
    rw [← f.path_base]
    exact hs.continuousAt
  have hw : Tendsto (fun q : Data => (q.2.2.2,(f.path q).2.1))
      (𝓝 (base,0,0,0)) (𝓝 (0,base)) :=
    continuousAt_snd.snd.snd.tendsto.prodMk_nhds (continuousAt_snd.fst.tendsto.comp ht)
  obtain ⟨s,hs',sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hV (inter_mem
    (ht (closedBall_mem_nhds _ p.positive)) (hw.eventually f.solve)))
  obtain ⟨t,ht',recov⟩ := nhds_basis_closedBall.mem_iff.mp f.recover
  let d := min s (min t (min p.radius 1))
  have hd : 0 < d := lt_min hs' (lt_min ht' (lt_min p.positive one_pos))
  have ⟨ds,dt,dp,du⟩ : d ≤ s ∧ d ≤ t ∧ d ≤ p.radius ∧ d ≤ 1 := by
    simp only [← le_min_iff]
    exact le_rfl
  obtain ⟨r,hr,hfan⟩ := fan_radius m (half_pos hd)
  have hsub := closedBall_subset_closedBall (x := ((base,0,0,0) : Data)) ds
  have hr' := closedBall_subset_closedBall (x := base) (min_le_left r (d / 4))
  refine ⟨⟨f,d,hd,dp,du,C,hC.mono (fun _ h => (sub (hsub h)).1),
    fun _ h => (sub (hsub h)).2, fun _ h => recov (closedBall_subset_closedBall dt h),
    min r (d / 4),lt_min hr.1 (by positivity),?_,
    fun _ hU _ hR => hfan _ (hr' hU) _ (hr' hR)⟩⟩
  linarith only [min_le_right r (d / 4)]

namespace Box

variable (b : Box p)

theorem subset : closedBall base b.radius ⊆ closedBall base b.δ :=
  closedBall_subset_closedBall (by linarith only [b.positive,b.size])

theorem physical : closedBall base b.radius ⊆ closedBall base p.radius :=
  b.subset.trans (closedBall_subset_closedBall b.inside)

abbrev endpoint (U : State) (α k β : ℝ) : State := b.f.endpoint U α k β

/-- All three physical outputs lie in the given interaction chart.
The velocity, pressure and signed entropy equations identify the contact. -/
theorem outgoing (hU : U ∈ closedBall base b.δ) (hs : Small b.δ α k β) :
    TwoSounds.Outgoing m (closedBall base p.radius) b.δ U (zEnd m.curves (α,U))
      (contact (zEnd m.curves (α,U)) k) (b.endpoint U α k β) α k β ∧
    b.endpoint U α k β ∈ closedBall base p.radius := by
  obtain ⟨h,hw⟩ := b.states _ (data_mem.mpr ⟨hU,hs⟩)
  rw [mem_closedBall, Prod.dist_eq, max_le_iff] at h
  have h' := h.2
  rw [Prod.dist_eq, max_le_iff] at h'
  exact ⟨⟨h.1,h'.1,hs.1,hs.2.2,rfl,hw.symm,rfl,rfl,add_sub_cancel_left _ _⟩,h'.2⟩

/-- Any such physical path ending in the local inverse chart has the
same endpoint. This also identifies paths with vanishing waves. -/
theorem reconstruct {Ω : Set State} (hR : R ∈ closedBall base b.δ)
    (out : TwoSounds.Outgoing m Ω b.δ U A B R α k β) :
    b.endpoint U α k β = R := by
  have hz : A = zEnd m.curves (α,U) := out.z
  have hw : B = wStart m.curves (β,R) := out.w
  have hc := contact_eq (show Jump A B k from
    ⟨out.velocity_eq,out.pressure_eq,out.entropy_eq⟩)
  rw [endpoint, Forward.endpoint, ← hz, hc, hw]
  apply b.recover (β,R)
  rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero]
  exact max_le out.smallW hR

/-- The solver on the outer pair supplies the exact comparison path.
All three strengths fit in the prescribed box, including the contact. -/
theorem accurate (hU : U ∈ closedBall base b.radius) (hR : R ∈ closedBall base b.radius) :
    Small b.δ (m.F.α U R) (m.F.k U R) (m.F.β U R) ∧
    b.endpoint U (m.F.α U R) (m.F.k U R) (m.F.β U R) = R := by
  have out := TwoSounds.Outgoing.of_fan (b.fan _ hU _ hR)
  have hc : Jump (zTrace m U R) (wTrace m U R) (m.F.k U R) :=
    ⟨out.velocity_eq,out.pressure_eq,out.entropy_eq⟩
  have hk := hc.small out.left out.right
  rw [show 2 * (b.δ / 2) = b.δ by ring] at out hk
  exact ⟨⟨out.smallZ,hk,out.smallW⟩,b.reconstruct (b.subset hR) out⟩

/-- The same constant works with both left states and all three
strengths varying in the closed box. -/
theorem lipschitz (hU : U ∈ closedBall base b.δ) (hP : P ∈ closedBall base b.δ)
    (hs : Small b.δ α k β) (ht : Small b.δ α' k' β') :
    dist (b.endpoint U α k β) (b.endpoint P α' k' β') ≤
      b.C * max (dist U P) (max |α-α'| (max |k-k'| |β-β'|)) := by
  have h := b.lip.dist_le_mul _ (data_mem.mpr ⟨hU,hs⟩) _ (data_mem.mpr ⟨hP,ht⟩)
  have hd : dist (U,α,k,β) (P,α',k',β') =
      max (dist U P) (max |α-α'| (max |k-k'| |β-β'|)) := by
    simp only [Prod.dist_eq, Real.dist_eq]
  rw [hd] at h
  exact (le_max_right _ _).trans ((le_max_right _ _).trans h)

/-- Keep every physical strength fixed when changing the left datum.
The previous physical path may have any zero slots. -/
theorem transport {Ω : Set State} (hU : U ∈ closedBall base b.δ)
    (hP : P ∈ closedBall base b.δ) (hR : R ∈ closedBall base b.δ)
    (out : TwoSounds.Outgoing m Ω b.δ P A B R α k β) (hk : |k| ≤ b.δ) :
    dist (b.endpoint U α k β) R ≤ b.C * dist U P := by
  have hs : Small b.δ α k β := ⟨out.smallZ,hk,out.smallW⟩
  simpa [b.reconstruct hR out] using b.lipschitz hU hP hs hs

/-- Sum of the three signed strength errors, in the order used in
the interaction estimates. -/
theorem strength_error (hU : U ∈ closedBall base b.δ)
    (hs : Small b.δ α k β) (ht : Small b.δ α' k' β') :
    dist (b.endpoint U α k β) (b.endpoint U α' k' β') ≤
      b.C * (|α-α'| + |β-β'| + |k-k'|) := by
  refine (b.lipschitz hU hU hs ht).trans (mul_le_mul_of_nonneg_left ?_ b.C.coe_nonneg)
  rw [dist_self]
  simp only [max_le_iff]
  exact ⟨by positivity, by linarith only [abs_nonneg (β-β'),abs_nonneg (k-k')],
    by linarith only [abs_nonneg (α-α'),abs_nonneg (β-β')],
    by linarith only [abs_nonneg (α-α'),abs_nonneg (k-k')]⟩

/-- Size in U of the nonphysical front left over after prescribing the
physical strengths. Only the original two states and new strengths need
smallness hypotheses. -/
theorem residual (hU : U ∈ closedBall base b.radius) (hR : R ∈ closedBall base b.radius)
    (hs : Small b.δ α k β) :
    dist (b.endpoint U α k β) R ≤
      b.C * (|m.F.α U R - α| + |m.F.β U R - β| + |m.F.k U R - k|) := by
  obtain ⟨ht,he⟩ := b.accurate hU hR
  have h := b.strength_error (b.subset hU) ht hs
  rwa [he,dist_comm] at h

end Box

/-- The x,y slots describe the primary family and z the other family.
When the primary family is fast, z goes out first. -/
def slowStrength (fast : Bool) (x y z : ℝ) : ℝ := if fast then z else x + y

def fastStrength (fast : Bool) (x y z : ℝ) : ℝ := if fast then x + y else z

def superposed (x y z k : ℝ) : Event := ⟨x,y,z,k,x+y,z,k⟩

def full (F : RiemannSolver) (U R : State) (fast : Bool) (x y z k : ℝ) : Event :=
  ⟨x,y,z,k,if fast then F.β U R else F.α U R,if fast then F.α U R else F.β U R,F.k U R⟩

/-- Actual incident waves, before the choice of resolution. Missing
slots are zero. The signed partner of x is y + z + k. -/
inductive Incoming (m : GasSolver G base) (U P R : State) :
    Bool → ℝ → ℝ → ℝ → ℝ → Prop where
  | w_contact {x k : ℝ} (hw : Wave m true x U P) (hk : Jump P R k) :
      Incoming m U P R true x 0 0 k
  | contact_z {x k : ℝ} (hk : Jump U P k) (hz : Wave m false x P R) :
      Incoming m U P R false x 0 0 k
  | sounds {fast : Bool} {x y z : ℝ} (h : TwoSounds.Incoming m U P R fast x y z) :
      Incoming m U P R fast x y z 0

variable {fast : Bool}

namespace Incoming

theorem accurate (h : Incoming m U P R fast x y z k) :
    PhysicalEvents.Box.Reads m U P R (full m.F U R fast x y z k) := by
  cases h with
  | w_contact hw hk => exact .contact (.w_contact hw hk)
  | contact_z hk hz => exact .contact (.contact_z hk hz)
  | sounds hs => exact .sound hs

theorem simplified (h : Incoming m U P R fast x y z k) :
    PhysicalEvents.Box.Reads m U P R (superposed x y z k) := by
  apply PhysicalEvents.Box.Reads.simplified _ rfl rfl rfl
  cases h with
  | w_contact | contact_z => exact .inl ⟨rfl,rfl⟩
  | sounds hs =>
    cases hs with
    | wz => exact .inr (.inl ⟨rfl,rfl⟩)
    | ww | zz => exact .inr (.inr ⟨rfl,rfl⟩)

private theorem wave_le {σ : ℝ} (h : Wave m fast σ U R)
    (hU : U ∈ closedBall base r) (hR : R ∈ closedBall base r) : |σ| ≤ 2 * r := by
  rw [← h.strength, ← Real.dist_eq, two_mul]
  exact ((le_max_left _ _ : dist (velocity R) (velocity U) ≤ dist R U).trans
    (dist_triangle_right R U base)).trans (add_le_add hR hU)

theorem size (h : Incoming m U P R fast x y z k)
    (hU : U ∈ closedBall base r) (hP : P ∈ closedBall base r) (hR : R ∈ closedBall base r) :
    |x| + |y| + |z| + |k| ≤ 4 * r := by
  cases h with
  | w_contact hw hk =>
    simp only [abs_zero,add_zero]
    linarith only [wave_le hw hU hP,hk.small hP hR]
  | contact_z hk hz =>
    simp only [abs_zero,add_zero]
    linarith only [hk.small hU hP,wave_le hz hP hR]
  | sounds hs =>
    cases hs with
    | wz i j | ww i j | zz i j =>
      simp only [abs_zero,add_zero]
      linarith only [wave_le i hU hP,wave_le j hP hR]

end Incoming

/-- Retain the two signed errors N and M of the accurate event. Its
three product slots reduce to a single product in every binary pattern. -/
theorem event_error {e : Event} {C : ℝ} (hs : Event.Solver C e) (hC : 0 ≤ C)
    (h : |e.x| + |e.y| + |e.z| ≤ 1) :
    e.N + e.M ≤ 2 * C * |e.x * (e.y + e.z + e.k)| := by
  obtain ⟨hn,hm,_⟩ := Event.bounds hC h hs
  simp only [one_pow,one_mul] at hn hm
  have hp : e.X₁ + e.X₂ + e.X₃ = |e.x * (e.y + e.z + e.k)| := by
    cases hs with
    | contact ha hb | different ha hb | same ha hb =>
      simp [Event.X₁, Event.X₂, Event.X₃, ha, hb, mul_comm]
  rw [← hp]
  linarith only [hn,hm]

namespace Box

variable (b : Box p)

theorem superposed_small (hU : U ∈ closedBall base b.radius)
    (hP : P ∈ closedBall base b.radius) (hR : R ∈ closedBall base b.radius)
    (hin : Incoming m U P R fast x y z k) :
    Small b.δ (slowStrength fast x y z) k (fastStrength fast x y z) := by
  have h := (hin.size hU hP hR).trans b.size
  have hxy : |x+y| ≤ b.δ := (abs_add_le _ _).trans
    (by linarith only [h,abs_nonneg z,abs_nonneg k])
  have hz : |z| ≤ b.δ := by linarith only [h,abs_nonneg x,abs_nonneg y,abs_nonneg k]
  have hk : |k| ≤ b.δ := by linarith only [h,abs_nonneg x,abs_nonneg y,abs_nonneg z]
  cases fast
  · exact ⟨hxy,hk,hz⟩
  · exact ⟨hz,hk,hxy⟩

/-- Compare the two resolutions of the same pair of incident waves. -/
theorem binary_error (hU : U ∈ closedBall base b.radius)
    (hP : P ∈ closedBall base b.radius) (hR : R ∈ closedBall base b.radius)
    (hin : Incoming m U P R fast x y z k) :
    |m.F.α U R - slowStrength fast x y z| + |m.F.β U R - fastStrength fast x y z| +
      |m.F.k U R - k| ≤ 2 * (44 * p.L ^ 2) * |x * (y + z + k)| := by
  have hs := (p.resolve (b.physical hU) (b.physical hP) (b.physical hR)
    hin.accurate).solver p.scale le_rfl
  have h : |x| + |y| + |z| ≤ 1 :=
    (le_add_of_nonneg_right (abs_nonneg k)).trans
      ((hin.size hU hP hR).trans (b.size.trans b.unit))
  have he := event_error hs (by positivity) h
  cases fast
  · exact he
  · rw [add_comm |m.F.α U R - slowStrength true x y z|]
    exact he

/-- Uniform constant for the birth of a nonphysical front. -/
def K : ℝ := b.C * (2 * (44 * p.L ^ 2))

theorem K_nonneg : 0 ≤ b.K := by
  unfold K
  positivity

/-- The residual is paid by the interaction product, also when the
incoming waves cancel. No independent smallness of any strength is needed. -/
theorem product (hU : U ∈ closedBall base b.radius)
    (hP : P ∈ closedBall base b.radius) (hR : R ∈ closedBall base b.radius)
    (hin : Incoming m U P R fast x y z k) :
    dist (b.endpoint U (slowStrength fast x y z) k (fastStrength fast x y z)) R ≤
      b.K * |x * (y + z + k)| := by
  rw [K,mul_assoc]
  exact (b.residual hU hR (b.superposed_small hU hP hR hin)).trans
    (mul_le_mul_of_nonneg_left (b.binary_error hU hP hR hin) b.C.coe_nonneg)

/-- Read off both contact traces and the last physical state T. The
extra front runs from T to R. For two same-family inputs the outgoing
strength is their signed sum, including complete cancellation. -/
theorem simplified (hU : U ∈ closedBall base b.radius)
    (hP : P ∈ closedBall base b.radius) (hR : R ∈ closedBall base b.radius)
    (hin : Incoming m U P R fast x y z k) :
    ∃ A B T : State, TwoSounds.Outgoing m (closedBall base p.radius) b.δ U A B T
        (slowStrength fast x y z) k (fastStrength fast x y z) ∧
      T ∈ closedBall base p.radius ∧ dist T R ≤ b.K * |x * (y + z + k)| := by
  obtain ⟨out,ht⟩ := b.outgoing (b.subset hU) (b.superposed_small hU hP hR hin)
  exact ⟨_,_,_,out,ht,b.product hU hP hR hin⟩

end Box

end SimpleFront
end PeriodicEuler
end
end
