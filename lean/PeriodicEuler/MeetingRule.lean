-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.BornTags
public import PeriodicEuler.LaunchSpeeds
public import PeriodicEuler.PhysicalEvents

@[expose] public section
noncomputable section
open Filter Metric Set
open scoped Topology
namespace PeriodicEuler
namespace MeetingRule

open PrefixLink.CrossingGeometry Family InitialFans LaunchSpeeds PhysicalTimes
open ContactInteraction UnitInteractions
open scoped Classical
set_option autoImplicit false

variable {G : Gas} {b l y r : State} {m : GasSolver G b} {p : PhysicalEvents.Box m}
  {ε : ℝ} {a c : Family × ℝ}

/-- At fixed entropy the signed pressure integral determines the other
endpoint, including when the fixed endpoint is on the right. -/
theorem pressure_injective (m : GasSolver G b) {x : State}
    (hx : x ∈ closedBall b m.radius) :
    InjOn (fun q => ∫ u in pressure x..q, (G.soundSpeed (velocity b,u,entropy x))⁻¹)
      (closedBall (pressure b) m.radius) := by
  let f := fun u : ℝ => (G.soundSpeed (velocity b,u,entropy x))⁻¹
  have coords : pressure x ∈ closedBall (pressure b) m.radius ∧
      entropy x ∈ closedBall (entropy b) m.radius := by
    simp only [mem_closedBall, Prod.dist_eq, max_le_iff] at hx
    exact hx.2
  have reg (u : ℝ) (hu : u ∈ closedBall (pressure b) m.radius) :
      G.Regular (velocity b,u,entropy x) := by
    apply m.estimates.regular
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le ((dist_self _).le.trans m.positive.le) (max_le hu coords.2)
  have cont : ContinuousOn f (closedBall (pressure b) m.radius) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have h := reg u hu
    exact (h.soundSpeed_smooth.continuousAt.inv₀ h.soundSpeed_pos.ne').comp
      (f := fun t => (velocity b,t,entropy x)) (by fun_prop)
  have pos (u : ℝ) (hu : u ∈ closedBall (pressure b) m.radius) : 0 < f u :=
    inv_pos.mpr (reg u hu).soundSpeed_pos
  have seg := (convex_closedBall (pressure b) m.radius).ordConnected
  apply StrictMonoOn.injOn
  intro u hu v hv lt
  have uv := seg.uIcc_subset hu hv
  have add := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume)
    (cont.mono (seg.uIcc_subset coords.1 hu)).intervalIntegrable
    (cont.mono uv).intervalIntegrable
  rw [uIcc_of_le lt.le] at uv
  have inc := intervalIntegral.integral_pos lt (cont.mono uv)
    (fun t ht => (pos t (uv (Ioc_subset_Icc_self ht))).le)
    ⟨u,left_mem_Icc.mpr lt.le,pos u hu⟩
  exact (lt_add_of_pos_right _ inc).trans_eq add

/-- Each sound is anchored on its upstream side. A contact is oriented
from left to right, just like the signed velocity jumps. -/
def Curve (m : GasSolver G b) (l : State) (a : Family × ℝ) (r : State) : Prop :=
  match a.1 with
  | fast => l = wStart m.curves (a.2,r)
  | slow => r = zEnd m.curves (a.2,l)
  | contact => Jump l r a.2

private theorem rare_near (m : GasSolver G b) :
    ∀ᶠ q : ℝ × State in 𝓝 (0,b), 0 ≤ q.1 →
      ∀ P ∈ closedBall (pressure b) m.radius,
      (∫ u in pressure q.2..P, (G.soundSpeed (velocity b,u,entropy q.2))⁻¹) = -q.1 →
      P = pressure q.2 + m.curves.z.dp q ∧ P = pressure q.2 - m.curves.w.dp q := by
  have hs := (continuousAt_snd (p := ((0 : ℝ),b))).tendsto
  have hp := (continuousAt_snd (p := ((0 : ℝ),b))).snd.fst.tendsto
  have hz : Tendsto (fun q => pressure q.2 + m.curves.z.dp q)
      (𝓝 (0,b)) (𝓝 (pressure b)) := by
    simpa [m.curves.z.zero.self_of_nhds] using! hp.add m.curves.z.smooth.continuousAt.tendsto
  have hw : Tendsto (fun q => pressure q.2 - m.curves.w.dp q)
      (𝓝 (0,b)) (𝓝 (pressure b)) := by
    simpa [m.curves.w.zero.self_of_nhds] using! hp.sub m.curves.w.smooth.continuousAt.tendsto
  have near := closedBall_mem_nhds (pressure b) m.positive
  filter_upwards [hs.eventually (closedBall_mem_nhds b m.positive),
    hz.eventually near,hw.eventually near,m.rare] with q hq z w rare
  intro sign P hP law
  obtain ⟨iz,iw⟩ := rare sign
  refine ⟨pressure_injective m hq hP z (law.trans iz.symm),
    pressure_injective m hq hP w (law.trans ?_)⟩
  dsimp only
  rw [intervalIntegral.integral_symm,iw]

/-- The physical definition of an edge determines the solver curve.
The neighbourhood works for all rarefaction mesh sizes at once. -/
theorem curves_near (m : GasSolver G b) :
    ∀ᶠ q : State × State in 𝓝 (b,b), ∀ ε a,
      Edge G b ε q.1 a q.2 → Curve m q.1 a q.2 := by
  have gas := m.estimates.regular b (mem_closedBall_self m.positive.le)
  have hl := (continuousAt_fst (p := (b,b))).tendsto
  have hr := (continuousAt_snd (p := (b,b))).tendsto
  have du : Tendsto (fun q : State × State => velocity q.2 - velocity q.1)
      (𝓝 (b,b)) (𝓝 0) := by
    have hu : ContinuousAt velocity b := continuousAt_fst
    simpa using (hu.tendsto.comp hr).sub (hu.tendsto.comp hl)
  have hp : ContinuousAt pressure b := continuousAt_snd.fst
  have near := closedBall_mem_nhds (pressure b) m.positive
  filter_upwards [m.hugoniot.exhaust gas, (du.prodMk_nhds hl).eventually (rare_near m),
    (du.prodMk_nhds hr).eventually (rare_near m), (hp.tendsto.comp hl).eventually near,
    (hp.tendsto.comp hr).eventually near] with q shock z w pl pr
  obtain ⟨l,r⟩ := q
  intro ε a edge
  cases edge with
  | shock drop strength speed jump =>
    have ex := shock _ jump (sub_neg.mp (strength.trans_lt drop))
    rcases speed with ⟨rfl,hn,_⟩ | ⟨rfl,hp,_⟩
    · exact strength ▸ (ex.resolve_right (fun h => hn.asymm h.1)).2
    · exact strength ▸ (ex.resolve_left (fun h => hp.asymm h.1)).2
  | rare rise _ strength he law =>
    subst_vars
    rcases law with ⟨rfl,_,hz⟩ | ⟨rfl,_,hw⟩
    · refine Prod.ext (show velocity r = velocity l + (velocity r - velocity l) by abel)
        (Prod.ext (z rise.le _ pr hz).1 ?_)
      change entropy r = entropy l + m.curves.z.ds _ _
      rw [m.curves.z.ds_rare rise.le, add_zero, he]
    · have hi : (∫ u in pressure r..pressure l, (G.soundSpeed (velocity b,u,entropy r))⁻¹) =
          -(velocity r - velocity l) := by rw [intervalIntegral.integral_symm,he,hw]
      refine Prod.ext (show velocity l = velocity r - (velocity r - velocity l) by abel)
        (Prod.ext (w rise.le _ pl hi).2 ?_)
      change entropy l = entropy r - m.curves.w.ds _ _
      rw [m.curves.w.ds_rare rise.le, sub_zero, he]
  | stationary _ hv hp hk => exact (⟨hv,hp,hk⟩ : Jump _ _ _)

/-- A single smaller input ball inside any given event box. -/
structure Box (p : PhysicalEvents.Box m) where
  radius : ℝ
  positive : 0 < radius
  le : radius ≤ p.radius
  curve : ∀ {l r : State} {ε : ℝ} {a : Family × ℝ},
    l ∈ closedBall b radius → r ∈ closedBall b radius → Edge G b ε l a r → Curve m l a r

theorem exists_box (p : PhysicalEvents.Box m) : Nonempty (Box p) := by
  obtain ⟨d,hd,sub⟩ := nhds_basis_closedBall.mem_iff.mp (curves_near m)
  refine ⟨⟨min d p.radius, lt_min hd p.positive, min_le_right _ _, ?_⟩⟩
  intro l r ε a hl hr
  apply sub (show (l,r) ∈ closedBall (b,b) d from ?_) ε a
  rw [mem_closedBall, Prod.dist_eq]
  exact (max_le hl hr).trans (min_le_left _ _)

theorem Box.subset (B : Box p) : closedBall b B.radius ⊆ closedBall b p.radius :=
  closedBall_subset_closedBall B.le

/-- Signed wave strength in the given family at the jump of the profile. -/
def strength (F : RiemannSolver) (l r : State) : Family → ℝ
  | fast => F.β l r
  | slow => F.α l r
  | contact => F.k l r

/-- In particular a shock's entropy production is not an additional
contact. All the other signed solver labels are zero. -/
theorem Curve.signed (curve : Curve m l a r) (recov : SingleSolver.Recovers m l r)
    (f : Family) : strength m.F l r f = if a.1 = f then a.2 else 0 := by
  obtain ⟨d,x⟩ := a
  cases d with
  | fast =>
    have hw : l = wStart m.curves (x,r) := curve
    obtain ⟨hz,hw,hk,_⟩ := recov.w hw.symm
    cases f <;> simp [strength,hz,hw,hk]
  | slow =>
    have hz : r = zEnd m.curves (x,l) := curve
    obtain ⟨hz,hw,hk,_⟩ := recov.z hz.symm
    cases f <;> simp [strength,hz,hw,hk]
  | contact =>
    have jump : Jump l r x := curve
    obtain ⟨hz,hw,hk,_⟩ := recov.contact jump.vel jump.press
    cases f <;> simp [strength,hz,hw,hk,jump.ent]

theorem Box.signed (B : Box p) (hl : l ∈ closedBall b B.radius)
    (hr : r ∈ closedBall b B.radius) (h : Edge G b ε l a r) (f : Family) :
    strength m.F l r f = if a.1 = f then a.2 else 0 :=
  (B.curve hl hr h).signed
    (p.recovers _ (p.toBox.subset (B.subset hl)) _ (p.toBox.subset (B.subset hr))) f

/-- The order and sign test proved by Launch.incoming. -/
def Allowed (a c : Family × ℝ) : Prop :=
  rank c.1 < rank a.1 ∨
    (a.1 = c.1 ∧ a.1 ≠ contact ∧ (a.2 < 0 ∨ c.2 < 0))

/-- In the contact-z order the primary sound is the second front. -/
def primaryFast (a : Family × ℝ) : Bool :=
  match a.1 with
  | fast => true
  | _ => false

def primary (a : Family × ℝ) := if primaryFast a then fast else slow
def secondary (a : Family × ℝ) := if primaryFast a then slow else fast

/-- The incoming slots are taken from the two labels in spatial order.
The outgoing slots are the accurate solver between the outer traces. -/
def event (F : RiemannSolver) (l r : State) (a c : Family × ℝ) : Event :=
  match a.1, c.1 with
  | contact, _ => zEvent F l r c.2 a.2
  | _, contact => wEvent F l r a.2 c.2
  | fast, slow => TwoSounds.solverEvent F l r true a.2 0 c.2
  | _, _ => TwoSounds.solverEvent F l r (primaryFast a) a.2 c.2 0

/-- This alternative never uses the simplified constructor of Reads. -/
def Classified (m : GasSolver G b) (l y r : State) (w : Bool) (e : Event) : Prop :=
  ContactInteraction.Incoming m l y r e ∨
    (TwoSounds.Incoming m l y r w e.x e.y e.z ∧
      e = TwoSounds.solverEvent m.F l r w e.x e.y e.z)

theorem classify (ha : Curve m l a y) (hc : Curve m y c r) (ok : Allowed a c) :
    Classified m l y r (primaryFast a) (event m.F l r a c) := by
  obtain ⟨f,x⟩ := a
  obtain ⟨g,z⟩ := c
  cases f <;> cases g <;> simp [Allowed,rank] at ok
  · exact .inr ⟨.ww ha hc,rfl⟩
  · exact .inl (.w_contact ha hc)
  · exact .inr ⟨.wz ha hc,rfl⟩
  · exact .inl (.contact_z ha hc)
  · exact .inr ⟨.zz ha hc,rfl⟩

theorem Classified.reads {w : Bool} {e : Event} (h : Classified m l y r w e) :
    PhysicalEvents.Box.Reads m l y r e := by
  rcases h with h | ⟨h,eq⟩
  · exact .contact h
  · exact eq.symm ▸ PhysicalEvents.Box.Reads.sound h

variable {F : RiemannSolver} {e : Event}

/-- Keep the two occurrences, including repeated signed strengths. -/
def input (a c : Family × ℝ) (f : Family) : Multiset ℝ :=
  (if a.1 = f then {a.2} else 0) + (if c.1 = f then {c.2} else 0)

/-- Signed spatial and solver labels. Only a left contact puts the
second front in slot x. The product refers to the actual two fronts. -/
structure Labels (F : RiemannSolver) (l r : State) (a c : Family × ℝ) (e : Event) : Prop where
  xy : input a c (primary a) = front e.x + front e.y
  z : input a c (secondary a) = front e.z
  k : input a c contact = front e.k
  u : e.u = strength F l r (primary a)
  v : e.v = strength F l r (secondary a)
  out : e.l = F.k l r
  first : e.x = if a.1 = contact then c.2 else a.2
  other : LocalGeneration.partner e = if a.1 = contact then a.2 else c.2
  live : LocalGeneration.Live e
  pair : front e.x + front e.y + front e.z + front e.k = {a.2} + ({c.2} : Multiset ℝ)
  product : e.X₁ + e.X₂ + e.X₃ = |a.2 * c.2|
  merge : LocalGeneration.merge e = true ↔ a.1 = c.1

theorem labels (F : RiemannSolver) (l r : State)
    (ha : a.2 ≠ 0) (hc : c.2 ≠ 0) (ok : Allowed a c) :
    Labels F l r a c (event F l r a c) := by
  obtain ⟨f,x⟩ := a
  obtain ⟨g,z⟩ := c
  change x ≠ 0 at ha
  change z ≠ 0 at hc
  cases f <;> cases g <;> simp [Allowed,rank] at ok
  all_goals
    constructor
    all_goals
      try apply LocalGeneration.Live.mk
    all_goals
      simp [event, wEvent, zEvent, TwoSounds.solverEvent, TwoSounds.event,
        primary, secondary, primaryFast, strength, input, LocalGeneration.partner,
        LocalGeneration.merge, Event.X₁, Event.X₂, Event.X₃, front, ha, hc, mul_comm, add_comm]

theorem Labels.binary (lab : Labels F l r a c e) : LocalGeneration.Binary e := by
  rw [LocalGeneration.Binary, lab.pair]
  simp

/-- The local outgoing packet uses the incoming mass of its own family.
Only births may split. The contact is always a single signed jump. -/
def output (F : RiemannSolver) (l r : State) (a c : Family × ℝ)
    (ε : ℝ) (f : Family) : Multiset ℝ :=
  if f = contact then front (F.k l r)
  else outgoing ε (mass (input a c f)) (strength F l r f)

theorem output_sum (F : RiemannSolver) (l r : State) (a c : Family × ℝ)
    (he : 0 < ε) (f : Family) : (output F l r a c ε f).sum = strength F l r f := by
  by_cases h : f = contact
  · subst f
    rw [output, ite_eq_left rfl, ← single_coe, Multiset.sum_coe, single_sum]
    rfl
  rw [output, ite_eq_right h]
  exact (outgoing_spec he _ _).2

theorem Labels.primary_out (lab : Labels F l r a c e) (ε : ℝ) :
    output F l r a c ε (primary a) = front e.u := by
  have ne : primary a ≠ contact := by unfold primary; split <;> simp
  have pos := add_pos_of_pos_of_nonneg (abs_pos.mpr lab.live.first) (abs_nonneg e.y)
  rw [output, ite_eq_right ne, lab.xy, mass_add, mass_front, mass_front, ← lab.u,
    outgoing, ite_eq_right pos.ne']

theorem Labels.secondary_out (lab : Labels F l r a c e) (ε : ℝ) :
    output F l r a c ε (secondary a) = outgoing ε |e.z| e.v := by
  have ne : secondary a ≠ contact := by unfold secondary; split <;> simp
  rw [output, ite_eq_right ne, lab.z, mass_front, ← lab.v]

theorem Labels.contact_out (lab : Labels F l r a c e) (ε : ℝ) :
    output F l r a c ε contact = front e.l := by
  rw [output, ite_eq_left rfl, lab.out]

/-- This replacement preserves the identical multiset of bystanders. -/
theorem Labels.signedStep (lab : Labels F l r a c e) (ε : ℝ) (rest : Multiset ℝ) :
    BornTags.History.SignedStep ε e ({a.2} + {c.2} + rest)
      (output F l r a c ε (primary a) + output F l r a c ε (secondary a) +
        output F l r a c ε contact + rest) := by
  refine ⟨rest, by rw [lab.pair], ?_⟩
  rw [lab.primary_out, lab.secondary_out, lab.contact_out]

/-- It suffices to identify the two incoming occurrences and the
replacement packets at the site. No mass or sign estimates are assumed. -/
theorem Labels.diagram (lab : Labels F l r a c e) (he : 0 < ε) {D : Diagram} {i : ℕ}
    (ev : D.event i = e) (fam : D.primaryFast i = primaryFast a)
    (pre : ∀ f, D.input i f = input a c f)
    (post : ∀ f, D.output i f = output F l r a c ε f) : D.Labels i := by
  have h₁ : D.primary i = primary a := by rw [Diagram.primary, fam, primary]
  have h₂ : D.secondary i = secondary a := by rw [Diagram.secondary, fam, secondary]
  constructor
  · rw [pre, h₁, ev, lab.xy]
  · rw [pre, h₂, ev, lab.z]
  · rw [pre, ev, lab.k]
  · rw [post, h₁, ev, lab.primary_out]
    exact ⟨mass_front _, fun _ => rfl⟩
  · rw [post, h₂, ev, lab.secondary_out]
    exact (outgoing_spec he _ _).1
  · rw [post, ev, lab.contact_out]

/-- The sign is retained even before taking the product used by
the threshold test. -/
theorem Labels.signed_product (lab : Labels F l r a c e) :
    e.x * LocalGeneration.partner e = a.2 * c.2 := by
  rw [lab.first, lab.other]
  split
  · exact mul_comm _ _
  · rfl

/-- Orient actual labels as primary and partner for the generation book. -/
def tags (a : Family × ℝ) (i j next : ℕ) : LocalGeneration.Tags :=
  if a.1 = contact then ⟨j,i,next⟩ else ⟨i,j,next⟩

theorem Labels.tagged (lab : Labels F l r a c e) (i j next : ℕ) :
    (tags a i j next).incoming e = {(i,a.2)} + ({(j,c.2)} : Finiteness.Roster) := by
  rw [LocalGeneration.Tags.incoming, Finiteness.Roster.one, ite_eq_right lab.live.first,
    Finiteness.Roster.one, ite_eq_right lab.live.other, lab.first, lab.other]
  by_cases h : a.1 = contact <;> simp [tags,h,add_comm]

/-- All data refer to the same two spatially consecutive edges, including
the middle trace and the signed input labels. -/
structure Accurate (p : PhysicalEvents.Box m) (l y r : State) (a c : Family × ℝ) : Prop where
  left : l ∈ closedBall b p.radius
  middle : y ∈ closedBall b p.radius
  right : r ∈ closedBall b p.radius
  first : Curve m l a y
  second : Curve m y c r
  allowed : Allowed a c
  labels : Labels m.F l r a c (event m.F l r a c)

theorem Accurate.classified (h : Accurate p l y r a c) :
    Classified m l y r (primaryFast a) (event m.F l r a c) :=
  classify h.first h.second h.allowed

/-- Pass the actual four signed slots to a rule expressed in the
primary-family convention, before deciding the solver threshold. -/
theorem Accurate.incoming (h : Accurate p l y r a c)
    {P : Bool → ℝ → ℝ → ℝ → ℝ → Prop}
    (wc : ∀ {x k}, FrozenFront.Wave m true x l y → Jump y r k → P true x 0 0 k)
    (cz : ∀ {x k}, Jump l y k → FrozenFront.Wave m false x y r → P false x 0 0 k)
    (sounds : ∀ {w x u z}, TwoSounds.Incoming m l y r w x u z → P w x u z 0) :
    let e := event m.F l r a c
    P (primaryFast a) e.x e.y e.z e.k := by
  obtain ⟨f,x⟩ := a
  obtain ⟨g,z⟩ := c
  have ok := h.allowed
  cases f <;> cases g <;> simp [Allowed,rank] at ok
  · exact sounds (.ww h.first h.second)
  · exact wc h.first h.second
  · exact sounds (.wz h.first h.second)
  · exact cz h.first h.second
  · exact sounds (.zz h.first h.second)

theorem Accurate.signed (h : Accurate p l y r a c) (f : Family) :
    strength m.F l y f = (if a.1 = f then a.2 else 0) ∧
    strength m.F y r f = (if c.1 = f then c.2 else 0) :=
  ⟨h.first.signed (p.recovers _ (p.toBox.subset h.left) _ (p.toBox.subset h.middle)) f,
   h.second.signed (p.recovers _ (p.toBox.subset h.middle) _ (p.toBox.subset h.right)) f⟩

theorem Accurate.reads (h : Accurate p l y r a c) :
    PhysicalEvents.Box.Reads m l y r (event m.F l r a c) :=
  h.classified.reads

theorem Accurate.resolution (h : Accurate p l y r a c) :
    PrefixLink.Resolution (closedBall b p.d) (2*p.d) p.L (event m.F l r a c) :=
  p.resolve h.left h.middle h.right h.reads

theorem Accurate.solver (h : Accurate p l y r a c) {C : ℝ} (hC : 44 * p.L ^ 2 ≤ C) :
    Event.Solver C (event m.F l r a c) :=
  h.resolution.solver p.scale hC

/-- The outgoing contact traces are those of the same Riemann problem. -/
theorem Accurate.fan (h : Accurate p l y r a c) : SingleSolver.Fan m (closedBall b p.d) l r :=
  p.fan l h.left r h.right

/-- Uniform in both incoming mesh bounds. -/
theorem Box.resolve (B : Box p) {η : ℝ} (hl : l ∈ closedBall b B.radius)
    (hy : y ∈ closedBall b B.radius) (hr : r ∈ closedBall b B.radius)
    (ha : Edge G b ε l a y) (hc : Edge G b η y c r) (ok : Allowed a c) :
    Accurate p l y r a c :=
  ⟨B.subset hl, B.subset hy, B.subset hr, B.curve hl hy ha, B.curve hy hr hc, ok,
    labels m.F l r (strength_ne ha) (strength_ne hc) ok⟩

/-- Choose the initial launch inside a prescribed open neighbourhood.
Taking R = B.radius makes every initial path eligible for B.arrival. -/
theorem initial_radius_below (m : GasSolver G b) {R : ℝ} (hR : 0 < R) :
    ∃ d ∈ Ioo 0 R, ∃ ρ ∈ Ioc 0 d, ∀ {U : Profile},
      (∀ x, U x ∈ closedBall b ρ) → ∀ (q : Sampling.Plan m.F U) (n : ℕ)
      (ε : ℝ), 0 < ε → ∃ s, Initial m q n ε d s := by
  let D := min R m.radius
  have sub : closedBall b D ⊆ closedBall b m.radius :=
    closedBall_subset_closedBall (min_le_right _ _)
  have restrict {f : State × State → ℝ} (h : Sampling.Solver (closedBall b m.radius) f m.L) :
      Sampling.Solver (closedBall b D) f m.L :=
    ⟨h.nonneg, convex_closedBall _ _, fun u hu => h.diagonal _ (sub hu),
      fun u hu => h.diff u ⟨sub hu.1,sub hu.2⟩,
      fun u hu v hv => h.lip u ⟨sub hu.1,sub hu.2⟩ v ⟨sub hv.1,sub hv.2⟩⟩
  have chart := m.sampling
  let reduced : GasSolver G b := { m with
    radius := D
    positive := lt_min hR m.positive
    inside := (min_le_right _ _).trans m.inside
    speed := fun u hu => m.speed u (sub hu)
    sampling := ⟨restrict chart.w, restrict chart.z, restrict chart.contact,
      fun u hu => chart.dw u (sub hu), fun u hu => chart.dz u (sub hu),
      fun u hu => chart.dc u (sub hu), chart.nonneg,
      fun u hu v hv => chart.inverse u (sub hu) v (sub hv)⟩
    estimates := m.estimates.restrict (zero_lt_one.trans_le m.one) isClosed_closedBall sub }
  obtain ⟨d,hd,ρ,hρ,init⟩ := LaunchSpeeds.initial_radius reduced
  refine ⟨d,⟨hd.1,hd.2.trans_le (min_le_left _ _)⟩,ρ,hρ,?_⟩
  intro U inside q n ε he
  obtain ⟨s,h⟩ := init inside q n ε he
  exact ⟨s,h.bounds,h.path,h.layout,h.waves,h.nodes⟩

variable {s : List LaunchSpeeds.Front} {J v δ z t : ℝ} {V : ℕ → ℝ} {i j : ℕ}

/-- Each pair in the first group, also across the seam. The launch
and path supply adjacency, trace agreement and the interaction order. -/
theorem Box.arrival (B : Box p) {Ω : Set State} (small : Ω ⊆ closedBall b B.radius)
    (launch : Launch G s J v δ V) (layout : LaunchSpeeds.Layout G s z)
    (path : LaunchSpeeds.Path G b Ω ε l s l) (first : ((scene G s).withSpeeds V).First t)
    (pair : (i,j) ∈ ((scene G s).withSpeeds V).arrivals t) :
    let f := entry s i
    let g := entry s j
    Next s i j ∧ f.right = g.left ∧ Accurate p f.left f.right g.right f.wave g.wave := by
  obtain ⟨next,link,ok⟩ := launch.incoming layout path first pair
  obtain ⟨hi,hj,_⟩ := FreeFlight.Scene.mem_arrivals.mp pair
  obtain ⟨hl,hy,ha⟩ := path.member (entry_mem (G := G) (s := s) hi)
  obtain ⟨_,hr,hc⟩ := path.member (entry_mem (G := G) (s := s) hj)
  rw [← link] at hc
  exact ⟨next,link,B.resolve (small hl) (small hy) (small hr) ha hc ok⟩

variable {x : ℝ}

/-- Identify the two occurrences before projecting to strengths. This
keeps the labels distinct at a merger and allows any lift of the site. -/
theorem site_indices (launch : Launch G s J v δ V)
    (first : ((scene G s).withSpeeds V).First t)
    (pair : (i,j) ∈ ((scene G s).withSpeeds V).arrivals t)
    (site : ((scene G s).withSpeeds V).site i t = Int.fract x) :
    ((List.range s.length).filter fun k =>
      decide (((scene G s).withSpeeds V).site k t = Int.fract x)).Perm [i,j] := by
  let A := (scene G s).withSpeeds V
  obtain ⟨hi,hj,hv,eq⟩ := FreeFlight.Scene.mem_arrivals.mp pair
  have ne : i ≠ j := fun h => hv.ne (congrArg A.speed h.symm)
  have two := launch.adjustment.regular.binary t first.pos
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (by simp [ne])).mpr
  intro k
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨hk,atX⟩
    by_contra! h
    exact two i hi j hj k (Finset.mem_range.mpr hk) ne h.1.symm h.2.symm eq.symm
      (site.trans atX.symm)
  · rintro (rfl | rfl)
    · exact ⟨Finset.mem_range.mp hi,site⟩
    · exact ⟨Finset.mem_range.mp hj,eq.trans site⟩

/-- The generation book sees the signed labels of the actual two
tracks. Only their order may change at the cut. -/
theorem packetAt (launch : Launch G s J v δ V)
    (first : ((scene G s).withSpeeds V).First t)
    (pair : (i,j) ∈ ((scene G s).withSpeeds V).arrivals t)
    (site : ((scene G s).withSpeeds V).site i t = Int.fract x)
    (lab : Labels F l r (entry s i).wave (entry s j).wave e) (next : ℕ) :
    let A := (scene G s).withSpeeds V
    BornTags.History.packetAt x t ((List.range s.length).map fun k => (k,A.track k)) =
      (tags (entry s i).wave i j next).incoming e := by
  intro A
  have h := site_indices launch first pair site
  have h' := (h.map fun k => (k,A.track k)).map fun z => (z.1,z.2.σ)
  rw [BornTags.History.packetAt, List.filter_map, BornTags.History.signedRow, lab.tagged]
  exact Multiset.coe_eq_coe.mpr h'

/-- Actual family paths, before selecting the local site. -/
def paths (G : Gas) (s : List LaunchSpeeds.Front) (V : ℕ → ℝ) (f : Family) :=
  ((List.range s.length).filter fun k => decide ((entry s k).wave.1 = f)).map
    ((scene G s).withSpeeds V).track

theorem site_input (launch : Launch G s J v δ V)
    (first : ((scene G s).withSpeeds V).First t)
    (pair : (i,j) ∈ ((scene G s).withSpeeds V).arrivals t)
    (site : ((scene G s).withSpeeds V).site i t = Int.fract x) (f : Family) :
    (↑(localSigns x ((paths G s V f).map (Crossings.snapshot t))) : Multiset ℝ) =
      input (entry s i).wave (entry s j).wave f := by
  let A := (scene G s).withSpeeds V
  let fam := fun k => decide ((entry s k).wave.1 = f)
  let hit := fun k => decide (A.site k t = Int.fract x)
  have h := ((site_indices launch first pair site).filter fam).map A.σ
  have reorder : (((List.range s.length).filter fam).filter hit) =
      (((List.range s.length).filter hit).filter fam) := by
    simp only [List.filter_filter, Bool.and_comm]
  simp only [paths, localSigns, List.filter_map, List.map_map]
  change (↑((((List.range s.length).filter fam).filter hit).map A.σ) : Multiset ℝ) = _
  rw [reorder, Multiset.coe_eq_coe.mpr h]
  by_cases h₁ : (entry s i).wave.1 = f <;> by_cases h₂ : (entry s j).wave.1 = f <;>
    simp [fam, input, h₁, h₂, A, scene, FreeFlight.Scene.withSpeeds]
  rfl

/-- Read a diagram directly from the flight and the local replacement.
The diagram may use any representative of the meeting site. -/
theorem Box.diagram (B : Box p) {Ω : Set State} (small : Ω ⊆ closedBall b B.radius)
    (launch : Launch G s J v δ V) (layout : LaunchSpeeds.Layout G s z)
    (path : LaunchSpeeds.Path G b Ω ε l s l)
    {D : Diagram} {n : ℕ} {η : ℝ} (he : 0 < η)
    (first : ((scene G s).withSpeeds V).First (D.dt n))
    (pair : (i,j) ∈ ((scene G s).withSpeeds V).arrivals (D.dt n))
    (site : ((scene G s).withSpeeds V).site i (D.dt n) = Int.fract (D.site n))
    (tracks : ∀ f, D.paths n f = paths G s V f)
    (ev : D.event n = event m.F (entry s i).left (entry s j).right (entry s i).wave (entry s j).wave)
    (fam : D.primaryFast n = primaryFast (entry s i).wave)
    (post : ∀ f, D.output n f =
      output m.F (entry s i).left (entry s j).right (entry s i).wave (entry s j).wave η f) :
    D.Labels n ∧ LocalGeneration.Binary (D.event n) ∧
    PhysicalEvents.Box.Reads m (entry s i).left (entry s i).right (entry s j).right (D.event n) ∧
    PrefixLink.Resolution (closedBall b p.d) (2*p.d) p.L (D.event n) := by
  obtain ⟨_,_,h⟩ := B.arrival small launch layout path first pair
  refine ⟨h.labels.diagram he ev fam ?_ post, ?_⟩
  · intro f
    change (↑(localSigns (D.site n) (D.finish n f)) : Multiset ℝ) = _
    rw [Diagram.finish,tracks]
    exact site_input launch first pair site f
  · rw [ev]
    exact ⟨h.labels.binary,h.reads,h.resolution⟩

end MeetingRule
end PeriodicEuler
end
end
