-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleSigned

@[expose] public section
noncomputable section
open Metric
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Finiteness
set_option autoImplicit false

/-! The running radius for Lemma 2.5 remembers both sides of every fresh
front, including fronts that disappear later in the same group. A residual
ends at the old right trace, so the physical edges alone suffice to reach
each new state from one of the two exterior traces. -/

variable {G : Gas} {base l r : State} {m : GasSolver G base} {A : Clock m}
  {ε θ D R t : ℝ} {n i : ℕ} {F : Scene ℕ} {s : Pending} {p : ℕ × ℕ}
  {f g : Data} {new : List ℕ} {x y : Memory} {b : Finiteness.Book}

namespace Extrema
open UnitInteractions

/-- Uniform even at the provisional tolerance used by the last splice. -/
theorem edge_dist (m : GasSolver G base) {a : Family × ℝ}
    (hl : l ∈ closedBall base m.radius) (hr : r ∈ closedBall base m.radius)
    (edge : InitialFans.Edge G base ε l a r) :
    dist l r ≤ max m.J m.K * |a.2| := by
  cases edge with
  | shock drop strength _ jump =>
    have dec := sub_neg.mp (strength.trans_lt drop)
    have size := m.sampling.inverse _ hl _ hr
    refine size.trans (mul_le_mul (le_max_right _ _) ?_ (by positivity)
      (m.sampling.nonneg.trans (le_max_right _ _)))
    cases m.estimates.classify _ hl _ hr _ jump dec.le with
    | zero eq => exact (dec.ne (congrArg velocity eq.symm)).elim
    | contact _ eq => exact (dec.ne eq).elim
    | z _ _ hz hk hw | w _ _ hz hk hw => simp [hz,hk,hw,strength]
  | rare rise _ strength iso law =>
    refine (FanReadout.rare_dist m hl hr rise strength iso ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    rcases law with ⟨_,_,eq⟩ | ⟨_,_,eq⟩ <;> simp [eq]
  | stationary _ vel pres ent =>
    rw [(show ContactInteraction.Jump _ _ _ from ⟨vel,pres,ent⟩).dist_eq]
    exact le_mul_of_one_le_left (abs_nonneg _) (m.one.trans (le_max_left _ _))

/-- The strengths of physical labels only, before projection to magnitudes. -/
def signs (g : Data) (new : List ℕ) : Multiset ℝ :=
  ↑((Physical.waves g new).map Prod.snd)

private theorem gain {e : Event} {C : ℝ} (solver : Event.Solver C e)
    (hc : 0 ≤ C) (small : LocalGeneration.size e ≤ 1) :
    |e.u| + |e.v| + |e.l| ≤ LocalGeneration.size e + 2*C*(e.X₁ + e.X₂ + e.X₃) := by
  have h := LocalGeneration.gain_bound solver hc small
  unfold LocalGeneration.gain Event.increase at h
  unfold LocalGeneration.size
  linarith only [h,le_max_left (|e.u| - (|e.x| + |e.y|)) 0,
    le_max_left (|e.v| - |e.z|) 0,le_max_left (|e.l| - |e.k|) 0]

/-- The joint chart makes the quadratic gain at most one incident
strength. The signed step counts all the pieces of a split fan. -/
theorem binary_mass {B : FirstStep.Box m} (a : FirstStep.Pair B ε) (he : 0 < ε)
    (θ : ℝ) : mass ↑((a.waves θ).map Prod.snd) ≤ 2 * (|a.first.2| + |a.next.2|) := by
  have sub := closedBall_subset_closedBall (x := base) (min_le_left B.u.radius B.q.radius)
  have small := (a.input.size (sub a.start) (sub a.center) (sub a.finish)).trans
    (B.u.size.trans B.u.unit)
  have unit : LocalGeneration.size (a.choose θ) ≤ 1 := by
    unfold BinaryChoice.Meeting.choose
    split <;> exact small
  have fst := (Mixed.physical_iff.mpr a.initial.first).size (sub a.start) (sub a.center)
  let C := 44 * B.p.L ^ 2
  have short : 2*C*|a.first.2| ≤ 1 := by
    have h : 2 * |a.first.2| ≤ B.p.radius := by
      linarith only [fst,B.u.size,B.u.inside]
    unfold C
    linarith only [B.p.scale.small,
      mul_le_mul_of_nonneg_left h (sq_nonneg B.p.L),
      mul_le_mul_of_nonneg_left B.p.size (sq_nonneg B.p.L),
      mul_nonneg (sq_nonneg B.p.L) (abs_nonneg a.first.2)]
  have solver : Event.Solver C (a.choose θ) :=
    (B.p.resolve a.initial.left a.initial.middle a.initial.right
      (a.reads θ)).solver B.p.scale le_rfl
  have bound := gain solver (by unfold C; positivity) unit
  rw [a.threshold,BinaryChoice.Meeting.product,abs_mul,← mul_assoc] at bound
  obtain ⟨rest,pre,post⟩ := a.signed θ 0
  have before := congrArg mass pre
  have after := congrArg mass post
  simp only [add_zero,mass_add,mass_front,(InitialFans.outgoing_spec he _ _).1.total] at before after
  have single (x : ℝ) : mass {x} = |x| := by simp [mass]
  simp only [single] at before
  unfold LocalGeneration.size at bound
  linarith only [before,after,bound,mul_le_mul_of_nonneg_right short (abs_nonneg a.next.2),
    abs_nonneg a.first.2]

theorem packet_mass (h : A.Solves F f p g new) :
    mass (signs g new) ≤ 2 * mass (signs f [p.1,p.2]) := by
  cases h with
  | binary a left right out =>
    rw [signs,out.roster.physical]
    simpa [signs,Physical.waves,left,right,mass] using binary_mass a A.pos A.θ
  | mixed a jump wave =>
    simp [signs,Physical.waves,Mixed.output,Mixed.names,jump,wave,mass]
    linarith only [abs_nonneg a.2]

/-- A residual leads directly back to an exterior state in both branches. -/
theorem end_of_residual (h : A.Solves F f p g new) (hi : i ∈ new)
    (extra : (g i).kind = none) : (g i).right = (f p.2).right := by
  cases h with
  | binary a _ right out =>
    have mem : g i ∈ Physical.extras g new := List.mem_filter.mpr
      ⟨List.mem_map_of_mem hi,by simp [extra]⟩
    rw [out.roster.extra,Physical.residual] at mem
    split at mem
    · contradiction
    rw [List.mem_singleton.mp mem,right]
  | mixed a _ _ _ =>
    rcases List.mem_cons.mp hi with rfl|last
    · simp [Mixed.output] at extra
    rw [List.mem_singleton.mp last]
    simp [Mixed.output]

private theorem head_mass (g : Data) (i : ℕ) (is : List ℕ) :
    mass (signs g (i :: is)) =
      (if (g i).kind = none then 0 else |(g i).strength|) + mass (signs g is) := by
  cases eq : (g i).kind <;> simp [signs,Physical.waves,mass,Entry.strength,eq]

/-- Follow the chain from the left trace. After an extra edge we can
start again at the right trace at zero cost. -/
theorem reach {J : ℝ} (pos : 0 ≤ J) (chain : Chain g l new r)
    (jump : ∀ i ∈ new, (g i).kind ≠ none →
      dist (g i).left (g i).right ≤ J * |(g i).strength|)
    (reset : ∀ i ∈ new, (g i).kind = none → (g i).right = r) :
    ∀ i ∈ new, ∀ W, W = (g i).left ∨ W = (g i).right →
      ∃ U, (U = l ∨ U = r) ∧ dist U W ≤ J * mass (signs g new) := by
  induction chain with
  | nil => simp
  | @cons i is r _ ih =>
    let d := if (g i).kind = none then 0 else |(g i).strength|
    have hd : 0 ≤ d := by unfold d; split <;> positivity
    have step : ∃ U, (U = (g i).left ∨ U = r) ∧ dist U (g i).right ≤ J * d := by
      by_cases extra : (g i).kind = none
      · exact ⟨_,.inr (reset _ List.mem_cons_self extra),
          (dist_self _).trans_le (mul_nonneg pos hd)⟩
      exact ⟨_,.inl rfl,by simpa only [d,ite_eq_right extra] using jump _ List.mem_cons_self extra⟩
    obtain ⟨U,hu,le⟩ := step
    intro j hj W hw
    rw [head_mass,mul_add]
    have tail := mul_nonneg pos (mass_nonneg (signs g is))
    rcases List.mem_cons.mp hj with rfl|mem
    · rcases hw with rfl|rfl
      · exact ⟨_,.inl rfl,(dist_self _).trans_le (add_nonneg (mul_nonneg pos hd) tail)⟩
      exact ⟨U,hu,le.trans (le_add_of_nonneg_right tail)⟩
    obtain ⟨V,hv,bound⟩ := ih (fun _ hk => jump _ (List.mem_cons_of_mem _ hk))
      (fun _ hk => reset _ (List.mem_cons_of_mem _ hk)) _ mem W hw
    rcases hv with rfl|rfl
    · exact ⟨U,hu,(dist_triangle _ _ _).trans (add_le_add le bound)⟩
    exact ⟨_,.inr rfl,bound.trans (le_add_of_nonneg_left (mul_nonneg pos hd))⟩

/-- This bound uses only the input mass. In particular it needs no mesh
allowance, bound on the previous residual, or safety assumption. -/
theorem packet_dist (h : A.Solves F f p g new) (hi : i ∈ new)
    {W : State} (side : W = (g i).left ∨ W = (g i).right) :
    ∃ U, (U = (f p.1).left ∨ U = (f p.2).right) ∧
      dist U W ≤ 2 * max m.J m.K * mass (signs f [p.1,p.2]) := by
  obtain ⟨η,_,packet⟩ := h.packet
  have nn := m.sampling.nonneg.trans (le_max_right m.J m.K)
  have jump (j : ℕ) (hj : j ∈ new) (phys : (g j).kind ≠ none) :
      dist (g j).left (g j).right ≤ max m.J m.K * |(g j).strength| := by
    obtain ⟨hl,hr⟩ := h.after j hj
    have sub := closedBall_subset_closedBall (x := base) A.D.inside
    obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp phys
    have edge := packet.legal j hj
    rw [Entry.Legal,hw] at edge
    rw [Entry.strength,hw]
    exact edge_dist m (sub hl) (sub hr) edge
  obtain ⟨U,hu,le⟩ := reach nn packet.chain jump
    (fun _ hj => end_of_residual h hj) _ hi W side
  refine ⟨U,hu,le.trans ?_⟩
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (packet_mass h) nn

/-- Both occurrences are retained when the strengths coincide.
A mixed pair has only one physical occurrence. -/
def incident (f : Data) (p : ℕ × ℕ) : Multiset ℝ :=
  (signs f [p.1,p.2]).map abs

private theorem lift_values {w : Multiset ℝ} {z : Roster} (le : w ≤ Roster.values z) :
    ∃ u ≤ z, Roster.values u = w := by
  induction w using Multiset.induction_on generalizing z with
  | empty => exact ⟨0,Multiset.zero_le _,by simp [Roster.values]⟩
  | @cons a w ih =>
    obtain ⟨rest,eq⟩ := Multiset.le_iff_exists_add.mp le
    rw [Roster.values,Multiset.cons_add] at eq
    obtain ⟨v,hv,ha,tail⟩ := (Multiset.map_eq_cons Prod.snd z (w + rest) a).mpr eq
    obtain ⟨u,hu,rfl⟩ := ih (z := z.erase v) (Multiset.le_iff_exists_add.mpr ⟨rest,tail⟩)
    refine ⟨v ::ₘ u,(Multiset.cons_le_cons _ hu).trans_eq (Multiset.cons_erase hv),?_⟩
    rw [Roster.values,Multiset.map_cons,ha]
    rfl

theorem packet_of_incident (live : incident f p ≤ Roster.values (b.live b.n)) :
    ∃ packet ≤ b.live b.n, Roster.values packet = incident f p ∧
      mass (Roster.values packet) = mass (signs f [p.1,p.2]) := by
  obtain ⟨packet,le,eq⟩ := lift_values live
  exact ⟨packet,le,eq,by simp [eq,incident,mass]⟩

def peak (base : State) : List Entry → ℝ
  | [] => 0
  | e :: es => max (max (dist e.left base) (dist e.right base)) (peak base es)

theorem peak_le {es : List Entry} : peak base es ≤ R ↔ 0 ≤ R ∧
    ∀ e ∈ es, e.left ∈ closedBall base R ∧ e.right ∈ closedBall base R := by
  induction es with
  | nil => simp [peak]
  | cons _ _ ih => simp only [peak,max_le_iff,ih,List.forall_mem_cons,mem_closedBall]; tauto

end Extrema

namespace Clock
open Extrema

/-- The empty scene starts at radius zero. Only labels actually allocated
at launch or by one of the recorded packets contribute. -/
def radius (A : Clock m) (x : Memory) :=
  Extrema.peak base (A.scene.labels.toList.map A.entries ++
    x.log.flatMap fun e => e.names.map e.packet)

/-- Equip any memory book with the running maximum on its own history. -/
def extrema (A : Clock m) (book : Memory → Finiteness.Book) : PrefixBook.Read Memory :=
  ⟨book,A.radius⟩

theorem radius_le : A.radius x ≤ R ↔
    (0 ≤ R ∧ Inside (closedBall base R) A.scene A.entries) ∧
    ∀ e ∈ x.log, ∀ i ∈ e.names, (e.packet i).left ∈ closedBall base R ∧
      (e.packet i).right ∈ closedBall base R := by
  simp only [radius,Extrema.peak_le,List.forall_mem_append,List.forall_mem_map,
    List.forall_mem_flatMap,Finset.mem_toList,Inside,and_assoc]

theorem radius_initial : A.radius A.tracker.data ≤ R ↔
    0 ≤ R ∧ Inside (closedBall base R) A.scene A.entries := by
  simp [radius_le,tracker]

theorem radius_append : A.radius (x.append t F p g new) ≤ R ↔ A.radius x ≤ R ∧
    ∀ i ∈ new, (g i).left ∈ closedBall base R ∧ (g i).right ∈ closedBall base R := by
  simp only [radius_le,Memory.append,List.forall_mem_append,List.forall_mem_singleton,and_assoc]

theorem radius_mono (h : x.log ⊆ y.log) : A.radius x ≤ A.radius y := by
  obtain ⟨start,all⟩ := radius_le.mp (le_refl (A.radius y))
  exact radius_le.mpr ⟨start,fun e he => all e (h he)⟩

/-- In particular the state part of Clock.Current holds for every
prefix, even during a group of simultaneous meetings. -/
theorem inside_radius (prev : A.tracker.Prefix 1 n t x F s) :
    Inside (closedBall base (A.radius x)) F x.entries := by
  induction prev with
  | start => exact (radius_initial.mp (le_refl (A.radius A.tracker.data))).2
  | fly _ _ _ _ ih => exact ih
  | @replace n t x y F H s p prev hp rule loc ih =>
    obtain ⟨g,new,_,rfl,rfl⟩ := rule
    have spec := radius_append.mp (le_refl (A.radius (x.append t F p g new)))
    intro i hi
    change (splice x.entries g new i).left ∈ _ ∧ (splice x.entries g new i).right ∈ _
    by_cases fresh : i ∈ new
    · simpa only [splice,ite_eq_left fresh] using spec.2 i fresh
    have old := (Finset.mem_union.mp hi).resolve_right
      (fun h => fresh (List.mem_toFinset.mp h))
    have states := ih i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase old))
    have sub := closedBall_subset_closedBall (x := base) spec.1
    simp only [splice,ite_eq_right fresh]
    exact ⟨sub states.1,sub states.2⟩

/-- Any strict improvement comes from one of the two traces of a
fresh label, including when the old maximum has ceased to be live. -/
theorem radius_new {ρ : ℝ} (h : ρ < A.radius (x.append t F p g new))
    (old : A.radius x ≤ ρ) :
    ∃ i ∈ new, ∃ W, (W = (g i).left ∨ W = (g i).right) ∧ ρ < dist W base := by
  by_contra no
  refine h.not_ge (radius_append.mpr ⟨old,?_⟩)
  intro i hi
  exact ⟨mem_closedBall.mpr (le_of_not_gt fun gt => no ⟨i,hi,_,.inl rfl,gt⟩),
    mem_closedBall.mpr (le_of_not_gt fun gt => no ⟨i,hi,_,.inr rfl,gt⟩)⟩

/-- Local state control for one solver call. The two (or one) physical
occurrences are taken with multiplicity from the last live row. -/
theorem localState (prev : A.tracker.Prefix 1 n t x F s) (hp : p ∈ s)
    (sol : A.Solves F x.entries p g new) (coeff : 2 * max m.J m.K ≤ D)
    (live : incident x.entries p ≤ Roster.values (b.live b.n)) :
    PathLedger.LocalState base b D A.ε (A.radius x) (A.radius (x.append t F p g new)) := by
  intro ρ lt
  rcases lt_or_ge ρ (A.radius x) with old|ge
  · exact .inl old
  obtain ⟨i,hi,W,side,far⟩ := radius_new lt ge
  obtain ⟨U,exterior,jump⟩ := packet_dist sol hi side
  obtain ⟨packet,sub,_,eq⟩ := packet_of_incident live
  have hit := prev.pending.incoming p hp
  have inside := inside_radius prev
  refine .inr ⟨U,W,packet,?_,far,sub,?_⟩
  · rcases exterior with rfl|rfl
    · exact (inside _ hit.left).1
    exact (inside _ hit.right).2
  rw [eq]
  have nn := m.sampling.nonneg.trans (le_max_right m.J m.K)
  exact jump.trans (mul_le_mul coeff (le_add_of_nonneg_right A.pos.le)
    (UnitInteractions.mass_nonneg _) ((mul_nonneg (by norm_num) nn).trans coeff))

/-- The LocalState component of PathLedger.Script.step with a fixed
book function. Only the source prefix is tested for safety. -/
theorem localState_step {book : Memory → Finiteness.Book} (coeff : 2 * max m.J m.K ≤ D)
    (live : ∀ {n t x F s p}, A.tracker.Prefix 1 n t x F s →
      (A.extrema book).Safe R A.ε x → p ∈ s →
        incident x.entries p ≤ Roster.values ((book x).live (book x).n))
    (step : PrefixBook.Replaces A.tracker n x y) (safe : (A.extrema book).Safe R A.ε x) :
    PathLedger.LocalState base ((A.extrema book).book x) D A.ε
      ((A.extrema book).radius x) ((A.extrema book).radius y) := by
  obtain ⟨t,F,s,p,H,prev,hp,⟨g,new,sol,rfl,rfl⟩,_⟩ := step
  exact localState prev hp sol coeff (live prev safe hp)

/-- At a pending site the two labels are distinct by strict speed order.
Filter before mapping to strengths so equal strengths keep both copies. -/
theorem signed_incident (prev : A.tracker.Prefix 1 n t x F s) (hp : p ∈ s) :
    incident x.entries p ≤
      (Ticket.signedRows A (Ticket.steps x) (Ticket.steps x).length).map abs := by
  obtain ⟨_,row⟩ := (invariant prev).2.2
  have hit := prev.pending.incoming _ hp
  have ne : p.1 ≠ p.2 := fun eq => hit.faster.ne (congrArg F.speed eq.symm)
  have sub : ({p.1,p.2} : Finset ℕ) ⊆ F.labels :=
    Finset.insert_subset_iff.mpr ⟨hit.left,Finset.singleton_subset_iff.mpr hit.right⟩
  have members := Finset.val_le_iff.mpr
    (Finset.filter_subset_filter (fun i => (x.entries i).kind.isSome) sub)
  rw [incident,(prefix_signed_path prev).last,signedRoster]
  apply Multiset.map_le_map
  refine le_of_eq_of_le ?_ (Multiset.map_le_map (f := F.σ) members)
  rw [Finset.filter_val,Finset.insert_val_of_notMem (by simpa using ne)]
  cases one : (x.entries p.1).kind <;> cases two : (x.entries p.2).kind <;>
    simp [signs,Physical.waves,row.strength _ hit.left,row.strength _ hit.right,
      Entry.strength,one,two,Multiset.filter_singleton]
  rfl

/-- A book obtained by labelling the signed rows already supplies the
incidence hypothesis, even after any final mixed edits. -/
theorem book_incident {h : BornTags.History} {k : ℕ} (z : BornTags.Extras)
    (prev : A.tracker.Prefix 1 n t x F s) (hp : p ∈ s)
    (last : Roster.values (h.row k) =
      Ticket.signedRows A (Ticket.steps x) (Ticket.steps x).length) :
    incident x.entries p ≤ Roster.values ((h.book k z).live (h.book k z).n) := by
  have le := signed_incident prev hp
  rw [← last] at le
  simpa only [BornTags.History.book,LocalGeneration.magnitudes,Roster.values,
    Multiset.map_map,Function.comp_def] using le

variable {u : Profile} {plan : Sampling.Plan m.F u} {j : ℕ} {δ Δ : ℝ}

/-- Identify the terminal row from the launch and the sequence of
physical events. The marked diagram may choose different names. -/
theorem physical_incident (a : PathLedger.Physical plan j A.D.p D Δ) (z : BornTags.Extras)
    (prev : A.tracker.Prefix 1 n t x F s) (hp : p ∈ s)
    (launch : ∃ l, LaunchSpeeds.Initial m plan j A.ε δ l ∧
      A.scene = LaunchSpeeds.scene G l ∧ A.entries = launchData l)
    (mesh : a.log.ε = A.ε) (len : a.n = (Ticket.steps x).length)
    (events : ∀ i (hi : i < (Ticket.steps x).length),
      ∃ pair, Ticket.PairRead A (Ticket.steps x)[i] pair ∧ a.d.event i = pair.choose A.θ) :
    incident x.entries p ≤ Roster.values ((a.book z).live (a.book z).n) := by
  apply book_incident (h := a.history) (k := a.n) z prev hp
  rw [← len]
  suffices ∀ k ≤ a.n, Roster.values (a.history.row k) = Ticket.signedRows A (Ticket.steps x) k
    from this _ le_rfl
  intro k hk
  rw [a.values hk]
  induction k with
  | zero =>
    obtain ⟨l,init,scene,entries⟩ := launch
    rw [Ticket.signedRows_zero,scene,entries,signedRoster_launch,
      (initial_signedRoster init).2.2,BornTags.History.firstRow_values]
    simp only [Diagram.history,a.start,mesh,Sampling.Plan.initialDiagram]
  | succ k ih =>
    have lt : k < (Ticket.steps x).length := hk.trans_eq len
    obtain ⟨pair,read,event⟩ := events k lt
    have step := BornTags.History.SignedStep.of_layout a.layout hk (a.log.labels k hk)
      (a.updates.live hk) (a.log.fan k hk)
    rw [event,mesh,ih (Nat.le_of_succ_le hk)] at step
    obtain ⟨w,before,after⟩ := step
    obtain ⟨w',pre,post⟩ := ((prefix_signed_path prev).step k lt).2 pair read
    rw [after,post,add_left_cancel (before.symm.trans pre)]

/-- For a book built from the physical subsequence, no separate
membership or safety hypothesis is needed at this replacement. -/
theorem localState_of_physical (a : PathLedger.Physical plan j A.D.p D Δ)
    (z : BornTags.Extras) (step : PrefixBook.Replaces A.tracker n x y)
    (coeff : 2 * max m.J m.K ≤ D)
    (launch : ∃ l, LaunchSpeeds.Initial m plan j A.ε δ l ∧
      A.scene = LaunchSpeeds.scene G l ∧ A.entries = launchData l)
    (mesh : a.log.ε = A.ε) (len : a.n = (Ticket.steps x).length)
    (events : ∀ i (hi : i < (Ticket.steps x).length),
      ∃ pair, Ticket.PairRead A (Ticket.steps x)[i] pair ∧ a.d.event i = pair.choose A.θ) :
    PathLedger.LocalState base (a.book z) D A.ε (A.radius x) (A.radius y) := by
  obtain ⟨t,F,s,p,H,prev,hp,⟨g,new,sol,rfl,rfl⟩,_⟩ := step
  exact localState prev hp sol coeff (physical_incident a z prev hp launch mesh len events)

end Clock
end Cycle
end PeriodicEuler
end
end
