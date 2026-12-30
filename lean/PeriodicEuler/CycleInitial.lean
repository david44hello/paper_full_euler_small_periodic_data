-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleFlight

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Classical Topology
namespace PeriodicEuler
namespace Cycle

open FreeFlight PrefixLink.CrossingGeometry Family
open LaunchSpeeds (Front Initial entry scene entry_mem entry_eq)
set_option autoImplicit false

variable {G : Gas} {b l r : State} {m : GasSolver G b} {U : Profile}
  {plan : Sampling.Plan m.F U} {k i j : ℕ} {ε d c : ℝ} {s : List Front}
  {Ω : Set State}

/-! At launch the labels enumerate the lifted period in spatial order.
The states and signed waves use exactly the same occurrence indices. -/

def launchData (s : List Front) : Data := fun i =>
  ⟨(entry s i).left, (entry s i).right, some (entry s i).wave⟩

theorem launch_nominal (G : Gas) (c : ℝ) (s : List Front) :
    nominal G c (launchData s) = (scene G s).speed := rfl

theorem launch_entries (s : List Front) :
    (List.range s.length).map (entry s) = s := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp only [List.getElem_map,List.getElem_range,entry_eq hi]

private theorem chain_of_path {ids : List ℕ}
    (path : LaunchSpeeds.Path G b Ω ε l (ids.map (entry s)) r) :
    Chain (launchData s) l ids r := by
  induction ids generalizing l with
  | nil =>
    cases path
    exact .nil _
  | cons i ids ih =>
    cases path with
    | cons _ _ tail => exact .cons (ih tail)

theorem initial_chain (h : Initial m plan k ε d s) :
    Chain (launchData s) (U ((plan.grid k).grid.cut 0)) (List.range s.length)
      (U ((plan.grid k).grid.cut 0)) := by
  apply chain_of_path (G := G) (b := b) (Ω := closedBall b d) (ε := ε)
  rw [launch_entries]
  exact h.path

/-- The same trace is used on the two sides of the cut. -/
theorem initial_link (h : Initial m plan k ε d s) (hi : i ∈ (scene G s).labels)
    (hj : j ∈ (scene G s).labels) (next : LaunchSpeeds.Next s i j) :
    (launchData s i).right = (launchData s j).left :=
  h.path.link (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) next

theorem initial_inside (h : Initial m plan k ε d s) :
    Inside (closedBall b d) (scene G s) (launchData s) := by
  intro i hi
  obtain ⟨hl,hr,_⟩ := h.path.member (entry_mem hi)
  exact ⟨hl,hr⟩

theorem initial_nonzero (h : Initial m plan k ε d s) (hi : i ∈ (scene G s).labels) :
    (scene G s).σ i ≠ 0 :=
  LaunchSpeeds.strength_ne (h.path.member (entry_mem hi)).2.2

theorem initial_empty (h : Initial m plan k ε d s) :
    (scene G s).labels = ∅ ↔ plan.periodFronts k ε = [] := by
  rw [← h.waves]
  simp [scene]

/-- The half-open choice of lifts precludes an additional tie at the seam. -/
theorem initial_order (h : Initial m plan k ε d s) (c : ℝ) :
    Order (scene G s) (nominal G c (launchData s)) ∅ (scene G s).x
      (List.range s.length) := by
  refine ⟨List.nodup_range,?_,fun i _ => (Scene.site_zero _ i).symm,?_⟩
  · exact List.toFinset_range _
  rw [launch_nominal]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  rw [List.getElem_range,List.getElem_range]
  have ai : i ∈ (scene G s).labels := Finset.mem_range.mpr (by simpa using hi)
  have aj : j ∈ (scene G s).labels := Finset.mem_range.mpr (by simpa using hj)
  have lo := (h.layout.inside _ (entry_mem ai)).1
  have up := (h.layout.inside _ (entry_mem aj)).2
  have span : (scene G s).x j < (scene G s).x i + 1 := up.trans_le (add_le_add_left lo _)
  have ord := h.layout.order ai aj lt
  refine ⟨ord.elim (·.le) (·.1.le),span.le,?_,fun e => (span.ne e).elim⟩
  exact fun e => .inr ⟨by simp,(ord.resolve_left e.not_lt).2⟩

private theorem double_mesh {a : Family × ℝ} (e : InitialFans.Edge G b ε l a r) :
    InitialFans.Edge G b (2*ε) l a r := by
  cases e with
  | shock drop strength speed jump => exact .shock drop strength speed jump
  | rare rise size strength iso law => exact .rare rise (by linarith) strength iso law
  | stationary nz vel press strength => exact .stationary nz vel press strength

/-- This includes the constant sampled profile, with the empty cyclic word. -/
theorem initial_stateRow (h : Initial m plan k ε d s) (c : ℝ) :
    StateRow G b c ε (scene G s) ∅ (launchData s) := by
  refine ⟨⟨_,_,_,initial_order h c,initial_chain h⟩,?_,fun _ _ => rfl⟩
  intro i hi
  exact double_mesh (h.path.member (entry_mem hi)).2.2

private theorem read_kinds (s : List Front) (ids : List ℕ) :
    ids.map (fun i => (launchData s i).kind) =
      ((ids.map (entry s)).map Front.wave).map some := by
  simp only [List.map_map]
  rfl

theorem initial_waves (h : Initial m plan k ε d s) :
    (List.range s.length).map (fun i => (launchData s i).kind) =
      (plan.periodFronts k ε).map some := by
  rw [read_kinds,launch_entries,h.waves]

private theorem read_physical {ids : List ℕ} {waves : List (Family × ℝ)}
    (eq : ids.map (fun i => (launchData s i).kind) = waves.map some) :
    (ids.map (launchData s)).filterMap Entry.kind = waves := by
  have read := congrArg (List.filterMap id) eq
  simpa [List.filterMap_map,Function.comp_def] using read

theorem initial_physical (h : Initial m plan k ε d s) :
    ((List.range s.length).map (launchData s)).filterMap Entry.kind = plan.periodFronts k ε :=
  read_physical (initial_waves h)

theorem launch_no_extra (s : List Front) (ids : List ℕ) :
    ((ids.map (launchData s)).filter fun e => e.kind.isNone) = [] := by
  simp [List.filter_map,launchData]

/-- Split a list of occurrences without identifying repetitions or dropping empty blocks. -/
private theorem index_packets {nodes ids : List ℕ} {pack : ℕ → List Front}
    (nd : nodes.Nodup) (eq : ids.map (entry s) = nodes.flatMap pack) :
    ∃ blocks : ℕ → List ℕ, ids = nodes.flatMap blocks ∧
      ∀ n ∈ nodes, (blocks n).map (entry s) = pack n := by
  induction nodes generalizing ids with
  | nil =>
    simp only [List.flatMap_nil,List.map_eq_nil_iff] at eq
    exact ⟨fun _ => [],eq,by simp⟩
  | cons i nodes ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons] at eq
    obtain ⟨a,b,rfl,head,tail⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨blocks,rfl,read⟩ := ih rest tail
    let out := Function.update blocks i a
    have keep (j) (hj : j ∈ nodes) : out j = blocks j :=
      Function.update_of_ne (show j ≠ i from fun e => fresh (e ▸ hj)) _ _
    have first : out i = a := Function.update_self ..
    refine ⟨out,?_,?_⟩
    · rw [List.flatMap_cons,first,List.flatMap_congr keep]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rwa [first]
      · rw [keep _ hj,read _ hj]

/-- The block of natural labels at one sampling node. The site test uses the
circle coordinate, so it applies also to the translate across the cut. -/
structure LaunchPacket (plan : Sampling.Plan m.F U) (k : ℕ) (ε d : ℝ)
    (s : List Front) (i : ℕ) (ids : List ℕ) : Prop where
  unique : ids.Nodup
  site : ∀ j, j ∈ ids ↔ j ∈ (scene G s).labels ∧
    (scene G s).site j 0 = Int.fract ((plan.grid k).lift i)
  lift : ∀ j ∈ ids, (scene G s).x j = (plan.grid k).lift i
  path : LaunchSpeeds.Path G b (closedBall b d) ε (U ((plan.grid k).grid.cut i))
    (ids.map (entry s)) (U ((plan.grid k).grid.cut (i+1)))
  waves : ids.map (fun j => (launchData s j).kind) =
    (plan.nodeFronts k ε ((plan.grid k).node i)).map some
  ordered : ids.Pairwise (fun a b => (scene G s).speed a < (scene G s).speed b)

theorem LaunchPacket.chain {ids : List ℕ} (h : LaunchPacket plan k ε d s i ids) :
    Chain (launchData s) (U ((plan.grid k).grid.cut i)) ids
      (U ((plan.grid k).grid.cut (i+1))) :=
  chain_of_path h.path

theorem LaunchPacket.empty {ids : List ℕ} (h : LaunchPacket plan k ε d s i ids) :
    ids = [] ↔ plan.nodeFronts k ε ((plan.grid k).node i) = [] := by
  simpa using congrArg (fun a => a = []) h.waves

theorem LaunchPacket.seam {ids : List ℕ} (h : LaunchPacket plan k ε d s i ids)
    (last : i+1 = (plan.grid k).grid.n) :
    Chain (launchData s) (U ((plan.grid k).grid.cut i)) ids (U ((plan.grid k).grid.cut 0)) := by
  have close := h.chain
  rw [last,plan.seam k] at close
  exact close

theorem LaunchPacket.physical {ids : List ℕ} (h : LaunchPacket plan k ε d s i ids) :
    (ids.map (launchData s)).filterMap Entry.kind =
      plan.nodeFronts k ε ((plan.grid k).node i) :=
  read_physical h.waves

theorem LaunchPacket.family {ids : List ℕ} (h : LaunchPacket plan k ε d s i ids) (a : Family) :
    (((ids.map (launchData s)).filterMap Entry.kind).filterMap fun w =>
      if w.1 = a then some w.2 else none) = plan.pieces k ε a ((plan.grid k).node i) := by
  rw [h.physical,Sampling.Plan.nodeFronts]
  cases a <;> simp [List.filterMap_map]

private theorem node_eq {x y : ℝ} (e : Int.fract x = Int.fract y) :
    (x : Circle) = (y : Circle) := by
  obtain ⟨a,ha⟩ := Int.fract_eq_fract.mp e.symm
  apply QuotientAddGroup.eq.mpr
  apply AddSubgroup.mem_zmultiples_iff.mpr
  exact ⟨a,by simpa only [zsmul_eq_mul,mul_one,sub_eq_add_neg,add_comm] using ha.symm⟩

theorem initial_packets (h : Initial m plan k ε d s) :
    ∃ blocks : ℕ → List ℕ,
      List.range s.length = (List.range (plan.grid k).grid.n).flatMap blocks ∧
      ∀ i ∈ (plan.grid k).grid.I, LaunchPacket plan k ε d s i (blocks i) := by
  let q := plan.grid k
  obtain ⟨pack,eq,step⟩ := h.nodes
  obtain ⟨blocks,all,read⟩ := index_packets List.nodup_range ((launch_entries s).trans eq)
  have loc (i) (hi : i ∈ q.grid.I) (j) (hj : j ∈ blocks i) :
      (scene G s).x j = q.lift i := by
    apply (step i hi).2.2.1 (entry s j)
    rw [← read i (List.mem_range.mpr (q.grid.mem_I.mp hi))]
    exact List.mem_map_of_mem hj
  refine ⟨blocks,all,?_⟩
  intro i hi
  have mem := List.mem_range.mpr (q.grid.mem_I.mp hi)
  obtain ⟨path,waves,_,speeds⟩ := step i hi
  rw [← read i mem] at path waves speeds
  have ord : (blocks i).Pairwise (fun a b => (scene G s).speed a < (scene G s).speed b) :=
    by rw [List.pairwise_map] at speeds; exact speeds
  refine ⟨ord.imp (fun hlt e => hlt.ne (congrArg (scene G s).speed e)),?_,
    loc i hi,path,by rw [read_kinds,waves],ord⟩
  intro j
  have active : j ∈ (scene G s).labels ↔ j ∈ (List.range q.grid.n).flatMap blocks := by
    rw [← all,List.mem_range]
    exact Finset.mem_range
  rw [active,List.mem_flatMap,Scene.site_zero]
  constructor
  · exact fun hj => ⟨⟨i,mem,hj⟩,congrArg Int.fract (loc i hi j hj)⟩
  · rintro ⟨⟨a,ha,hj⟩,site⟩
    have ha' := q.grid.mem_I.mpr (List.mem_range.mp ha)
    rw [loc a ha' j hj] at site
    have same : a = i := q.node_inj ha' hi (node_eq site)
    exact same ▸ hj

/-- The scene enumerates by position. The signed multiset agrees with
the diagram even though the latter enumerates by family. -/
theorem initial_signed (h : Initial m plan k ε d s) :
    (scene G s).labels.val.map (scene G s).σ =
      (plan.initialDiagram k ε).history.sounds 0 +
      (plan.initialDiagram k ε).history.contacts 0 := by
  rw [← plan.period_values,← h.waves]
  change (Finset.range s.length).val.map _ = _
  rw [Finset.range_val,← Multiset.coe_range,Multiset.map_coe,Multiset.map_coe]
  have read := congrArg (fun t => (t.map Front.wave).map Prod.snd) (launch_entries s)
  simp only [List.map_map] at read ⊢
  exact congrArg (fun a : List ℝ => (a : Multiset ℝ)) read

def launchRoster (G : Gas) (s : List Front) : Finiteness.Roster :=
  (scene G s).labels.val.map fun i => (i,(scene G s).σ i)

theorem launchRoster_tracks (G : Gas) (s : List Front) (v : Speed) :
    BornTags.History.signedRow ((List.range s.length).map fun i =>
      (i,((scene G s).withSpeeds v).track i)) = launchRoster G s := by
  rw [BornTags.History.signedRow,List.map_map,launchRoster]
  change _ = (Finset.range s.length).val.map _
  rw [Finset.range_val,← Multiset.coe_range,Multiset.map_coe]
  rfl

theorem initial_signedRoster (h : Initial m plan k ε d s) :
    Finiteness.Roster.ids (launchRoster G s) = Finiteness.Roster.ids (plan.initialRoster k ε) ∧
    ((launchRoster G s).map Prod.fst).Nodup ∧
    Finiteness.Roster.values (launchRoster G s) =
      Finiteness.Roster.values (BornTags.History.firstRow (plan.initialDiagram k ε)) := by
  have ids : (launchRoster G s).map Prod.fst = (scene G s).labels.val := by
    simp [launchRoster]
  refine ⟨?_,ids.symm ▸ (scene G s).labels.nodup,?_⟩
  · rw [Finiteness.Roster.ids,ids,← h.labels]
    simp
  · rw [BornTags.History.firstRow_values,Finiteness.Roster.values,launchRoster,Multiset.map_map]
    exact initial_signed h

/-- The family paths of the scene at time zero retain the original
ordered list of lifted, signed fronts for any subsequent speed choice. -/
theorem initial_stage (h : Initial m plan k ε d s) (v : Speed) (a : Family) :
    (MeetingRule.paths G s v a).map (Crossings.snapshot 0) = plan.initialStage k ε a := by
  have proj (ids : List ℕ) :
      ((ids.filter fun i => decide ((entry s i).wave.1 = a)).map
        ((scene G s).withSpeeds v).track).map (Crossings.snapshot 0) =
        LaunchSpeeds.stage (ids.map (entry s)) a := by
    induction ids with
    | nil => rfl
    | cons i ids ih =>
      simp only [LaunchSpeeds.stage,List.map_cons,List.filterMap_cons] at ih ⊢
      by_cases eq : (entry s i).wave.1 = a
      · simp only [eq,decide_true,List.filter_cons_of_pos,List.map_cons,ite_true,ih]
        simp [Crossings.snapshot,Scene.track,Scene.withSpeeds,scene]
      · simp [eq,ih]
  rw [MeetingRule.paths,proj,launch_entries,h.stage]

/-! A new flight starts at the nominal velocities recomputed from the
current traces. A residual keeps its speed c, and a contact stays at zero. -/

variable {f : Data} {F : Scene ℕ} {J γ δ v w : ℝ} {e : Entry}

theorem Entry.Legal.fits_nominal (h : e.Legal G b ε)
    (strict : ShockSpeed.Strict G e.left e.right) (c : ℝ) :
    e.Fits G c (e.nominal G c) := by
  cases kind : e.kind with
  | none => simp [Fits,nominal,kind]
  | some a =>
    rw [Legal,kind] at h
    rw [Fits,nominal,kind]
    exact LaunchSpeeds.nominal_fits (f := ⟨0,e.left,e.right,a⟩) h strict

private theorem fits_sign (B : LaunchSpeeds.Bounds G Ω J)
    (hl : e.left ∈ Ω) (hr : e.right ∈ Ω) (hv : e.Fits G c v) (hw : e.Fits G c w) :
    (0 < v → 0 < w) ∧ (v < 0 → w < 0) := by
  cases kind : e.kind with
  | none =>
    simp only [Entry.Fits,kind] at hv hw
    simp [hv,hw]
  | some a =>
    simp only [Entry.Fits,kind] at hv hw
    exact (hv.band B hl hr).sign (hw.band B hl hr)

private theorem fits_open (h : e.Fits G c v) (moving : ¬ (v = 0 ∨ v = c)) :
    ∀ᶠ w in 𝓝 v, e.Fits G c w := by
  cases kind : e.kind with
  | none =>
    rw [Entry.Fits,kind] at h
    exact (moving (.inr h)).elim
  | some a =>
    simp only [Entry.Fits,kind,Front.Fits] at h ⊢
    by_cases hc : a.1 = contact
    · simp only [hc,ite_true] at h
      exact (moving (.inl h)).elim
    simp only [hc,ite_false] at h ⊢
    have op : IsOpen (Front.interval G ⟨0,e.left,e.right,a⟩) := by
      simp only [Front.interval]
      split <;> exact isOpen_Ioo
    exact op.mem_nhds h

/-- Extra open requirements can be imposed simultaneously with regularity
and the strict shock and rarefaction inequalities. -/
theorem StateRow.perturb_in (h : StateRow G b c ε F ∅ f)
    (B : LaunchSpeeds.Bounds G Ω J) (inside : Inside Ω F f) (hδ : 0 < δ)
    {P : Speed → Prop} (near : ∀ᶠ v in 𝓝 (nominal G c f), P v) :
    ∃ v, P v ∧ (F.withSpeeds (nominal G c f)).Adjustment
      ((F.withSpeeds (nominal G c f)).rigid c) δ v ∧
      ∀ i ∈ F.labels, (f i).Fits G c (v i) := by
  let A := F.withSpeeds (nominal G c f)
  have base : (A.restrict (A.rigid c)).Regular :=
    Scene.regular_of_two_speeds (a := 0) (b := c) h.rigid_separated
      (fun _ hi => (Finset.mem_filter.mp hi).2)
  have fit (i) (hi : i ∈ A.labels) : (f i).Fits G c (A.speed i) :=
    (h.legal i hi).fits_nominal (B.strict _ (inside i hi).1 _ (inside i hi).2) c
  have small : ∀ᶠ v in 𝓝 A.speed, ∀ i ∈ A.labels, |v i - A.speed i| < δ := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    have cont : Continuous (fun v : Speed => |v i - A.speed i|) := by fun_prop
    exact cont.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  have order : ∀ᶠ v in 𝓝 A.speed, ∀ i ∈ A.labels, ∀ j ∈ A.labels,
      A.speed i < A.speed j → v i < v j := by
    refine (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun j _ => ?_
    by_cases lt : A.speed i < A.speed j
    · exact ((continuous_apply i).continuousAt.eventually_lt
        (continuous_apply j).continuousAt lt).mono fun _ hv _ => hv
    · exact Eventually.of_forall fun _ e => (lt e).elim
  have moving : ∀ᶠ v in 𝓝 A.speed, ∀ i ∈ A.labels, i ∉ A.rigid c → (f i).Fits G c (v i) := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    by_cases hr : i ∈ A.rigid c
    · exact Eventually.of_forall fun _ ne => (ne hr).elim
    have op := fits_open (fit i hi) (fun e => hr (Finset.mem_filter.mpr ⟨hi,e⟩))
    exact ((continuous_apply i).continuousAt.eventually op).mono fun _ hv _ => hv
  obtain ⟨v,⟨hp,hs,ho,hm⟩,fixed,reg⟩ := Scene.perturb_in (F := A)
    (Finset.filter_subset _ _) base (near.and (small.and (order.and moving)))
  have fits (i) (hi : i ∈ A.labels) : (f i).Fits G c (v i) := by
    by_cases hr : i ∈ A.rigid c
    · rw [fixed i hr]
      exact fit i hi
    exact hm i hi hr
  exact ⟨v,hp,⟨fixed,hs,ho,fun i hi =>
    fits_sign B (inside i hi).1 (inside i hi).2 (fit i hi) (fits i hi),reg⟩,fits⟩

/-- Uniform separation from zero for sound fronts and from the residual
speed for every physical front. The same margin works after reflection. -/
def Entry.SpeedGap (c γ v : ℝ) (e : Entry) : Prop :=
  match e.kind with
  | none => v = c
  | some a => |v| + γ < c ∧
    match a.1 with
    | slow => v < -γ
    | contact => v = 0
    | fast => γ < v

theorem Entry.Fits.speedGap (fits : e.Fits G c v) (hγ : 0 < γ)
    (hl : G.soundSpeed e.left ∈ Icc γ (c-γ))
    (hr : G.soundSpeed e.right ∈ Icc γ (c-γ)) :
    e.SpeedGap c γ v := by
  obtain ⟨pl,ul⟩ := hl
  obtain ⟨pr,ur⟩ := hr
  cases kind : e.kind with
  | none => simpa only [SpeedGap,Fits,kind] using fits
  | some a =>
    obtain ⟨a,t⟩ := a
    cases a with
    | contact =>
      have eq : v = 0 := by simpa [Fits,kind,Front.Fits] using fits
      simp only [SpeedGap,kind]
      exact ⟨by rw [eq,abs_zero]; linarith,eq⟩
    | slow | fast =>
      simp only [Fits,kind,Front.Fits,Front.interval,LaunchSpeeds.characteristic,
        reduceCtorEq,ite_false] at fits
      simp only [SpeedGap,kind]
      rw [← lt_sub_iff_add_lt,abs_lt]
      split at fits <;> obtain ⟨lo,up⟩ := fits <;> exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

/-- The residual is the fourth speed class, above the three physical ones. -/
def Entry.speedRank (e : Entry) : ℕ :=
  match e.kind with
  | none => 3
  | some a => LaunchSpeeds.rank a.1

theorem Entry.SpeedGap.between {g : Entry} (hv : e.SpeedGap c γ v)
    (hw : g.SpeedGap c γ w) (hγ : 0 < γ) (ord : e.speedRank < g.speedRank) :
    v + γ < w := by
  cases he : e.kind with
  | none =>
    cases hg : g.kind with
    | none => simp [speedRank,he,hg] at ord
    | some a => cases ha : a.1 <;> simp [speedRank,he,hg,ha,LaunchSpeeds.rank] at ord
  | some a =>
    simp only [SpeedGap,he] at hv
    cases hg : g.kind with
    | none =>
      simp only [SpeedGap,hg] at hw
      exact ((add_le_add_left (le_abs_self v) γ).trans_lt hv.1).trans_eq hw.symm
    | some a' =>
      simp only [SpeedGap,hg] at hw
      have vl := hv.2
      have wr := hw.2
      cases ha : a.1 <;> cases hb : a'.1 <;>
        simp [speedRank,he,hg,ha,hb,LaunchSpeeds.rank] at ord
      all_goals simp only [ha,hb] at vl wr
      all_goals linarith

structure SafeAdjustment (G : Gas) (c γ δ : ℝ) (F : Scene ℕ) (f : Data) (v : Speed) : Prop where
  positive : 0 < γ
  adjustment : (F.withSpeeds (nominal G c f)).Adjustment
    ((F.withSpeeds (nominal G c f)).rigid c) δ v
  fits : ∀ i ∈ F.labels, (f i).Fits G c (v i)
  gap : ∀ i ∈ F.labels, (f i).SpeedGap c γ (v i)

theorem SafeAdjustment.between {v : Speed} (h : SafeAdjustment G c γ δ F f v)
    (hi : i ∈ F.labels) (hj : j ∈ F.labels) (ord : (f i).speedRank < (f j).speedRank) :
    v i + γ < v j :=
  (h.gap i hi).between (h.gap j hj) h.positive ord

/-- The margin is chosen before the row and the perturbation. Closed bounds
on sound speeds suffice because Fits uses open characteristic intervals. -/
theorem StateRow.safe_adjustment (h : StateRow G b c ε F ∅ f)
    (B : LaunchSpeeds.Bounds G Ω J) (inside : Inside Ω F f)
    (hγ : 0 < γ) (sound : ∀ y ∈ Ω, G.soundSpeed y ∈ Icc γ (c-γ)) (hδ : 0 < δ) :
    ∃ v, SafeAdjustment G c γ δ F f v := by
  obtain ⟨v,_,adj,fits⟩ := h.perturb_in B inside hδ
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  refine ⟨v,hγ,adj,fits,?_⟩
  intro i hi
  exact (fits i hi).speedGap hγ (sound _ (inside i hi).1) (sound _ (inside i hi).2)

/-- On the solver ball a single choice of margin and residual speed works
for all the small mixed rows and every positive adjustment tolerance. -/
theorem StateRow.safe_adjustment_box (h : StateRow G b c ε F ∅ f) (D : FirstStep.Box m)
    (inside : Inside (closedBall b D.d) F f)
    (hγ : 0 < γ) (floor : γ ≤ m.M⁻¹) (hc : m.J + γ ≤ c) (hδ : 0 < δ) :
    ∃ v, SafeAdjustment G c γ δ F f v := by
  refine h.safe_adjustment D.bounds inside hγ ?_ hδ
  intro y hy
  exact ⟨floor.trans (FanReadout.sound_floor m (closedBall_subset_closedBall D.inside hy)),
    (D.bounds.sound y hy).2.trans (le_sub_iff_add_le.mpr hc)⟩

end Cycle
end PeriodicEuler
end
end
