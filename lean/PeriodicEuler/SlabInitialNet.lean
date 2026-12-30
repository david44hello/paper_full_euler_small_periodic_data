-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.InitialLaunch
public import PeriodicEuler.BoundaryOffset
public import PeriodicEuler.ShortGeometry

@[expose] public section
noncomputable section
open Set Filter
open scoped Classical Topology
namespace PeriodicEuler
set_option autoImplicit false

namespace Backward

variable {c T : ℝ} {fs : List Front} {g : Front}

private theorem line_lt {x y : ℝ} (h : x < y) (v w : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x + v*t < y + w*t := by
  have a : ContinuousAt (fun t : ℝ => x + v*t) 0 := by fun_prop
  have b : ContinuousAt (fun t : ℝ => y + w*t) 0 := by fun_prop
  exact (a.eventually_lt b (by simpa using h)).filter_mono nhdsWithin_le_nhds

private theorem line_cases (x y v w : ℝ) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), x + v*t ≤ y + w*t) ∨
    (∀ᶠ t in 𝓝[>] (0 : ℝ), y + w*t < x + v*t) := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact .inl ((line_lt h v w).mono fun _ ht => ht.le)
  · rcases le_or_gt v w with l | l
    · left
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_le_add_right (mul_le_mul_of_nonneg_right l (le_of_lt ht)) _
    right
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_lt_add_right (mul_lt_mul_of_pos_right l ht) _
  exact .inr (line_lt h w v)

private theorem pos_sub (g : Front) (T t : ℝ) :
    g.pos (T-t) = g.pos T + g.v*t := by unfold Front.pos; ring

private theorem trace_at {p : Cut} {a v : ℝ}
    (line : ∀ᶠ t in 𝓝[>] (0 : ℝ), trace c fs p (T-t) = a + v*t) :
    trace c fs p T = a := by
  have cont : Continuous (fun t => trace c fs p (T-t)) :=
    (trace_lip c fs p).continuous.comp (by fun_prop)
  have h : Continuous (fun t : ℝ => a + v*t) := by fun_prop
  simpa using tendsto_nhds_unique_of_eventuallyEq
    ((cont.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((h.tendsto 0).mono_left nhdsWithin_le_nhds) line

/-- The last part of the backward trace is a genuine straight segment.
Its forward speed is positive, including when attached to a fan piece. -/
theorem Diagram.initial_line (h : Diagram c T fs) (hT : 0 < T) (hc : 0 < c)
    (speeds : ∀ f ∈ fs, 0 < f.right ∧ (f.W → 0 < f.v)) (p : Cut) :
    ∃ v > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      trace c fs p (T-t) = trace c fs p T + v*t := by
  induction h generalizing p with
  | empty =>
    refine ⟨c,hc,Eventually.of_forall fun t => ?_⟩
    simp only [trace]
    ring
  | @add f fs hd adj hv ha hb hu ih =>
    have H := Diagram.add hd adj hv ha hb hu
    have tail := ih (fun g hg => speeds g (List.mem_cons_of_mem f hg))
    obtain ⟨hr,hv'⟩ := speeds f (by simp)
    suffices ∃ a v : ℝ, 0 < v ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
        trace c (f :: fs) p (T-t) = a + v*t by
      obtain ⟨a,v,hv,line⟩ := this
      exact ⟨v,hv,by rw [trace_at line]; exact line⟩
    by_cases hw : f.kind = .transverse
    · obtain ⟨v,hv₀,line⟩ := tail (f.pull p)
      rcases line_cases (trace c fs (f.pull p) T) (f.pos T) v f.v with l | r
      · refine ⟨trace c fs (f.pull p) T,v,hv₀,?_⟩
        filter_upwards [line,l] with t eq le
        rw [trace, ite_eq_left hw, bend_left (by rw [pos_sub,eq]; exact le), eq]
      refine ⟨f.x + f.ratio * (intercept fs (f.pull p) - f.x) - f.right*T, f.right, hr, ?_⟩
      filter_upwards [line,r,Ioo_mem_nhdsGT hT] with t eq lt ht
      have time : T-t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1.le⟩
      have above : f.pos (T-t) < trace c fs (f.pull p) (T-t) := by rw [pos_sub,eq]; exact lt
      have outer := hd.outer time (p := f.pull p)
        (fun g hg => (H.separation hg time).1.trans_lt above)
      rw [adj] at outer
      rw [trace, ite_eq_left hw, outer, Front.bend_line hv (above.trans_eq outer).le]
      ring
    by_cases hp : p.passed f.x
    · rcases line_cases (f.pos T) (p.x - f.right*T) f.v f.right with l | r
      · refine ⟨p.x - f.right*T,f.right,hr,?_⟩
        filter_upwards [l] with t ht
        rw [trace, ite_eq_right hw, ite_eq_left hp, pos_sub, mul_sub, sub_sub_eq_add_sub,
          add_sub_right_comm, max_eq_right ht]
      refine ⟨f.pos T,f.v,hv' hw,?_⟩
      filter_upwards [r] with t ht
      rw [trace, ite_eq_right hw, ite_eq_left hp, pos_sub, mul_sub, sub_sub_eq_add_sub,
        add_sub_right_comm, max_eq_left ht.le]
    obtain ⟨v,hv₀,line⟩ := tail p
    rcases line_cases (f.pos T) (trace c fs p T) f.v v with l | r
    · refine ⟨f.pos T,f.v,hv' hw,?_⟩
      filter_upwards [l,line] with t ht eq
      rw [trace, ite_eq_right hw, ite_eq_right hp, pos_sub, eq, min_eq_left ht]
    refine ⟨trace c fs p T,v,hv₀,?_⟩
    filter_upwards [r,line] with t ht eq
    rw [trace, ite_eq_right hw, ite_eq_right hp, pos_sub, eq, min_eq_right ht.le]

/-- At launch a transverse front may share the position of the rightmost
state. Its nonpositive speed puts it strictly behind a positive ray in
the open flight. Thus the free line still gives the limiting value. -/
private theorem outer_at_launch (h : Diagram c T fs) (hT : 0 < T) (hc : 0 < c)
    (speeds : ∀ f ∈ fs, 0 < f.right ∧ (f.W ↔ 0 < f.v)) (p : Cut)
    (below : ∀ f ∈ fs, f.pos T ≤ trace c fs p T)
    (strict : ∀ f ∈ fs, f.W → f.pos T < trace c fs p T) :
    trace c fs p T = intercept fs p - far c fs * T := by
  obtain ⟨v,hv,line⟩ := h.initial_line hT hc
    (fun f hf => ⟨(speeds f hf).1,(speeds f hf).2.mp⟩) p
  have one (g : Front) (hg : g ∈ fs.toFinset) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), g.pos T + g.v*t < trace c fs p T + v*t := by
    have mem := List.mem_toFinset.mp hg
    rcases (below g mem).eq_or_lt with eq | lt
    · have le := le_of_not_gt (mt (speeds g mem).2.mpr (fun hw => (strict g mem hw).ne eq))
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [eq]
      exact add_lt_add_right (mul_lt_mul_of_pos_right (le.trans_lt hv) ht) _
    exact line_lt lt _ _
  apply trace_at (v := far c fs)
  filter_upwards [line, (eventually_all_finset fs.toFinset).mpr one,
    Ioo_mem_nhdsGT hT] with t eq all ht
  have time : T-t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1.le⟩
  have above (g : Front) (hg : g ∈ fs) : g.pos (T-t) < trace c fs p (T-t) := by
    rw [pos_sub, eq]
    exact all g (List.mem_toFinset.mpr hg)
  rw [h.outer time above]
  ring

/-- Shock avoidance at the bottom only needs isolation among fronts of
the selected family. Contacts and opposite sounds may leave the same node. -/
theorem Diagram.avoid_initial_shock (h : Diagram c T fs) (hT : 0 < T) (hc : 0 < c)
    (speeds : ∀ f ∈ fs, 0 < f.right ∧ (f.W ↔ 0 < f.v))
    (hg : g ∈ fs) (shock : g.kind = .shock)
    (alone : ∀ f ∈ fs, f.W → f.pos T = g.pos T → f = g) (p : Cut) :
    trace c fs p T ≠ g.pos T := by
  induction h generalizing p with
  | empty => simp at hg
  | @add f fs hd adj hv ha hb hu ih =>
    have tail := fun a (mem : a ∈ fs) => speeds a (List.mem_cons_of_mem f mem)
    rw [trace]
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [Front.Speeds,shock] at hv
      rw [ite_eq_right (show g.kind ≠ .transverse by simp [shock])]
      by_cases hp : p.passed g.x
      · rw [ite_eq_left hp]
        have lt := mul_lt_mul_of_pos_right hv.1 hT
        exact (lt_max_of_lt_right (show g.pos T < p.x - g.right*T by
          unfold Front.pos; linarith only [lt,Cut.le_of_passed hp])).ne'
      rw [ite_eq_right hp]
      intro eq
      have le : g.pos T ≤ trace c fs p T := eq ▸ min_le_right _ _
      have strict (a : Front) (mem : a ∈ fs) (hw : a.W) : a.pos T < trace c fs p T := by
        apply lt_of_lt_of_le _ le
        apply (hb a mem).lt_of_ne
        intro he
        have same := alone a (List.mem_cons_of_mem _ mem) hw he
        exact ((hu a mem).resolve_right (not_not.mpr he)) (congrArg Front.x same)
      have e := outer_at_launch hd hT hc tail p (fun a mem => (hb a mem).trans le) strict
      rw [adj] at e
      unfold Front.pos at le
      linarith only [le,e,hd.intercept_le (Cut.le_of_not_passed hp) ha,
        mul_lt_mul_of_pos_right hv.2 hT]
    have avoid := ih tail hg (fun a mem => alone a (List.mem_cons_of_mem f mem))
    by_cases hw : f.kind = .transverse
    · rw [ite_eq_left hw]
      intro eq
      exact avoid (f.pull p) ((bend_strict (a := f.pos T) (f.ratio_pos hv hw)).injective
        (eq.trans (bend_left (k := f.ratio) (hb g hg)).symm))
    have lt := (hb g hg).lt_of_ne (fun e =>
      ((hu g hg).resolve_right (not_not.mpr e))
        (congrArg Front.x (alone f (by simp) hw e.symm).symm))
    rw [ite_eq_right hw]
    split
    · exact (lt.trans_le (le_max_left _ _)).ne'
    intro eq
    exact avoid p ((min_eq_right_of_lt (lt_of_not_ge fun le =>
      lt.ne' ((min_eq_left le).symm.trans eq))).symm.trans eq)

end Backward

namespace LaunchSpeeds
variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {s : List Front} {R : ℝ}

/-- A shock exhausts its family at a sample node, even for a node
represented across the cut. -/
theorem Initial.shock_unique (h : Initial m p j (p.η j) R s) (i k : Fin s.length)
    (site : ((s.get i).x : Circle) = ((s.get k).x : Circle))
    (same : (s.get i).wave.1 = (s.get k).wave.1) (shock : (s.get i).wave.2 < 0) :
    i = k := by
  have pair : s.Pairwise fun f g => (f.x : Circle) = (g.x : Circle) → Before f.wave g.wave := by
    obtain ⟨packet,eq,nodes⟩ := h.nodes
    rw [eq, List.pairwise_flatMap]
    constructor
    · intro n hn
      have hit := (p.grid j).grid.mem_I.mpr (List.mem_range.mp hn)
      have row : ((packet n).map Front.wave).Pairwise Before := by
        rw [(nodes n hit).2.1]
        exact ordered_before (p.grid j).grid.positive _ _ _
      apply (List.pairwise_map.mp row).imp
      exact fun h _ => h
    apply (List.nodup_range).imp_of_mem
    intro a b ha hb ne f hf g hg e
    have ia := (p.grid j).grid.mem_I.mpr (List.mem_range.mp ha)
    have ib := (p.grid j).grid.mem_I.mpr (List.mem_range.mp hb)
    rw [(nodes a ia).2.2.1 f hf,(nodes b ib).2.2.1 g hg] at e
    exact (ne ((p.grid j).node_inj ia ib e)).elim
  have pos (a b : Fin s.length) (lt : a < b)
      (e : ((s.get a).x : Circle) = ((s.get b).x : Circle))
      (ha : (s.get a).wave.1 = (s.get b).wave.1) :
      0 < (s.get a).wave.2 ∧ 0 < (s.get b).wave.2 := by
    have before : Before (s.get a).wave (s.get b).wave :=
      List.pairwise_iff_getElem.mp pair _ _ a.isLt b.isLt lt e
    exact (before.resolve_left (by rw [ha]; exact lt_irrefl _)).2.2
  rcases lt_trichotomy i k with lt | eq | lt
  · exact (shock.not_gt (pos i k lt site same).1).elim
  · exact eq
  exact (shock.not_gt (pos k i lt site.symm same.symm).2).elim

end LaunchSpeeds

namespace Cycle.Driver.End
open InitialBoundary (orient)
open StripSampling (family)
open Sound.SliceLink (project)
open Backward
open AssignedStrips (lo)

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b r : ℝ} {w : Bool} {row : List LaunchSpeeds.Front}

namespace Cell.InitialRow
variable {c : z.Cell 0 r} (h : c.InitialRow row) (Q : c.Lift w)
include h

theorem oriented_pos (i : Fin row.length) :
    0 < orient w (c.f.v i) ↔ (row.get i).wave.1 = family w := by
  have band := h.launch.band i (Finset.mem_range.mpr i.isLt)
  rw [LaunchSpeeds.entry_eq i.isLt] at band
  change LaunchSpeeds.Band m.J (row.get i).wave.1 (c.f.v i) at band
  cases a : (row.get i).wave.1 <;> cases w <;>
    rw [a] at band <;> simp [LaunchSpeeds.Band,orient,family] at band ⊢ <;> linarith

theorem front_family (i : Fin row.length) (k : ℤ) :
    ((c.front w i).offset k).W ↔ (row.get i).wave.1 = family w := by
  rw [h.front_eq]
  by_cases ha : (row.get i).wave.1 = family w <;> by_cases hn : (row.get i).wave.2 < 0 <;>
    simp only [Front.W, Front.offset,ha,hn,ite_true,ite_false] <;> simp

theorem sound_pos : 0 < Q.slab.c := by
  rw [Q.speed]
  cases word : c.cut.word with
  | nil =>
    rw [c.initial_empty_state word]
    exact (h.first.bounds.sound _ h.first.path.left).1
  | cons n rest =>
    have path := c.cut.chain
    rw [word] at path
    rw [path.head_eq]
    exact (c.f.live_sound n ((c.live n).mp (by simp [word]))).1.1.1

private theorem origin (g : Front) (hg : g ∈ Q.slab.fs) :
    ∃ i : Fin row.length, ∃ k : ℤ, g = (c.front w i).offset (c.initialOffset w i + k) := by
  obtain ⟨n,hn,l,rfl⟩ := Q.origin g hg
  rw [h.labels,Finset.mem_range] at hn
  exact ⟨⟨n,hn⟩,l-c.initialOffset w n,by simp⟩

theorem speeds (g : Front) (hg : g ∈ Q.slab.fs) : 0 < g.right ∧ (g.W ↔ 0 < g.v) := by
  obtain ⟨i,k,rfl⟩ := h.origin Q g hg
  rw [h.front_family, h.front_eq]
  obtain ⟨hl,hr,_⟩ := h.first.path.member (List.get_mem row i)
  refine ⟨?_,(h.oriented_pos (w := w) i).symm⟩
  apply (h.first.bounds.sound _ _).1
  split <;> assumption

theorem shock_alone (i : Fin row.length) (k : ℤ)
    (ha : (row.get i).wave.1 = family w) (hn : (row.get i).wave.2 < 0)
    (g : Front) (hg : g ∈ Q.slab.fs) (hw : g.W)
    (eq : g.pos r = orient w (row.get i).x + k) :
    g = (c.front w i).offset (c.initialOffset w i + k) := by
  obtain ⟨a,l,rfl⟩ := h.origin Q g hg
  rw [h.front_pos] at eq
  have site := (InitialBoundary.project_iff w (row.get a).x _).mpr ⟨l,eq⟩
  have same := (InitialBoundary.project_iff w (row.get i).x _).mpr ⟨k,rfl⟩
  have ia := h.first.shock_unique i a (same.symm.trans site)
    (ha.trans ((h.front_family a _).mp hw).symm) hn
  subst a
  rw [show l = k from Int.cast_injective (α := ℝ) (add_left_cancel eq)]

/-- The window bound is required only for this one finite lift. -/
theorem avoid_shock (i : Fin row.length) (k : ℤ)
    (ha : (row.get i).wave.1 = family w) (hn : (row.get i).wave.2 < 0)
    (inWindow : orient w (row.get i).x + k ∈ Icc (-m.J-1) (m.J+2)) (a : Cut) :
    (Q.slab.exit a).x ≠ orient w (row.get i).x + k := by
  let g := (c.front w i).offset (c.initialOffset w i + k)
  have len : Q.slab.T = r := by rw [Q.length, sub_zero]
  have pos : g.pos Q.slab.T = orient w (row.get i).x + k := by rw [len]; exact h.front_pos w i k
  have mem : g ∈ Q.slab.fs := Q.cover i (h.occurrence i).1 _ 0 ⟨le_rfl,c.time.le⟩
    (by rw [sub_zero,h.front_pos]; exact inWindow)
  have shock : g.kind = .shock := by simp only [g,h.front_eq,Front.offset,ha,hn,ite_true]
  rw [← pos]
  apply Q.slab.diagram.avoid_initial_shock Q.slab.duration (h.sound_pos Q) (h.speeds Q) mem shock _ a
  intro f hf hw eq
  exact h.shock_alone Q i k ha hn f hf hw (by rw [← len,eq,pos])

end Cell.InitialRow

namespace Division
variable (q : z.Division 0 b) (hb : 0 < b) (w : Bool)

/-- Forward index zero exists whenever the observation is strictly later. -/
def initialIndex (hb : 0 < b) : Fin q.grid.size := by
  refine ⟨0,Nat.pos_of_ne_zero fun eq => ?_⟩
  have last := q.grid.last
  rw [eq,q.grid.first] at last
  exact hb.ne last

def atLaunch {a : ℝ} (c : z.Cell a r) (e : a = 0) : z.Cell 0 r := e ▸ c

def atLaunchLift {a : ℝ} {c : z.Cell a r} {w : Bool} (Q : c.Lift w) (e : a = 0) :
    (atLaunch c e).Lift w := by subst a; exact Q

private theorem atLaunch_slab {a : ℝ} {c : z.Cell a r} {w : Bool} (Q : c.Lift w) (e : a = 0) :
    (atLaunchLift Q e).slab = Q.slab := by subst a; rfl

def initialCell (hb : 0 < b) : z.Cell 0 (q.grid.cut 1) :=
  atLaunch (q.cell (q.initialIndex hb)) q.grid.first

def initialLift (hb : 0 < b) (w : Bool) : (q.initialCell hb).Lift w :=
  atLaunchLift (q.lifts (q.initialIndex hb) w) q.grid.first

theorem initialLift_eq : (q.initialLift hb w).slab = (q.lifts (q.initialIndex hb) w).slab :=
  atLaunch_slab _ _

theorem initialCell_velocity :
    (q.initialCell hb).f.v = (q.cell (q.initialIndex hb)).f.v := by
  suffices ∀ {a r : ℝ} (c : z.Cell a r) (e : a = 0), (atLaunch c e).f.v = c.f.v from
    this _ q.grid.first
  rintro _ _ c rfl
  rfl

theorem initialCell_front (i : ℕ) :
    (q.initialCell hb).front w i = (q.cell (q.initialIndex hb)).front w i := by
  suffices ∀ {a r : ℝ} (c : z.Cell a r) (e : a = 0),
      (atLaunch c e).front w i = c.front w i from this _ q.grid.first
  rintro _ _ c rfl
  rfl

def initialPrefix (hb : 0 < b) (w : Bool) :=
  (q.slabs w).take (q.initialIndex hb).rev.val

theorem initial_slabs : q.slabs w = q.initialPrefix hb w ++ [(q.initialLift hb w).slab] := by
  let i := q.initialIndex hb
  have h : i.rev.val < (q.slabs w).length := by simpa only [length_slabs] using i.rev.isLt
  have len : (q.slabs w).length = i.rev.val + 1 := by
    have z : i.val = 0 := rfl
    have hi := i.isLt
    rw [length_slabs,Fin.val_rev]
    omega
  have e := List.take_of_length_le (l := q.slabs w) len.le
  rw [List.take_succ_eq_append_getElem h,q.getElem_slabs_rev w i] at e
  rw [q.initialLift_eq]
  exact e.symm

theorem initial_elapsed : elapsed (q.initialPrefix hb w) = b - q.grid.cut 1 :=
  q.elapsed_take_rev w (q.initialIndex hb)

/-- The split point at elapsed backward time b-t. Its flag is the actual
one in the open flight, which need not equal the flag at the node. -/
def initialPoint (w : Bool) (x t : ℝ) : Cut :=
  PeriodicLift.split (q.slabs w) (b-t) (lo x)

theorem initialPoint_x (s x t : ℝ) :
    (q.initialPoint w x t).x = q.curve w s (s+t) x := by
  simp only [curve, PeriodicLift.curve, initialPoint,zero_add,sub_zero,add_sub_add_left_eq_sub]

theorem initialPoint_zero (s x : ℝ) :
    (q.initialPoint w x 0).x = q.curve w s s x := by
  rw [q.initialPoint_x w s,add_zero]

private def entryCut (hb : 0 < b) (w : Bool) (x : ℝ) : Cut :=
  land (q.initialPrefix hb w) (lo (Int.fract x))

private theorem initialPoint_eq (x : ℝ) {t : ℝ} (ht : t ∈ Ico 0 (q.grid.cut 1)) :
    q.initialPoint w x t =
      AssignedStrips.shift ((q.initialLift hb w).slab.back (q.entryCut hb w x)
        ((q.initialLift hb w).slab.T-t)) ⌊x⌋ := by
  have len : (q.initialLift hb w).slab.T = q.grid.cut 1 := by
    rw [(q.initialLift hb w).length,sub_zero]
  have time : (q.initialLift hb w).slab.T-t ∈ Ioc 0 (q.initialLift hb w).slab.T :=
    ⟨sub_pos.mpr (ht.2.trans_eq len.symm),sub_le_self _ ht.1⟩
  have sum : b-t = elapsed (q.initialPrefix hb w) + ((q.initialLift hb w).slab.T-t) := by
    rw [q.initial_elapsed,len]; ring
  unfold initialPoint PeriodicLift.split
  rw [q.initial_slabs hb,sum,PeriodicLift.walk_slab _ _ _ time]
  rfl

private theorem travel {ds : List Backward.Slab} {J : ℝ}
    (hw : ∀ e ∈ ds, Window e (-J-1) (J+2) J) (a : Cut) :
    |(land ds a).x - a.x| ≤ J * elapsed ds := by
  induction ds generalizing a with
  | nil => simp [land, elapsed]
  | cons e ds ih =>
    have h := e.diagram.travel (hw e (by simp)).speed a (right_mem_Icc.mpr e.duration.le)
    change |(e.exit a).x - a.x| ≤ _ at h
    rw [land, elapsed, mul_add, add_comm (J * e.T)]
    exact (abs_sub_le _ (e.exit a).x _).trans
      (add_le_add (ih (fun f hf => hw f (List.mem_cons_of_mem _ hf)) _) h)

private theorem initial_window (x : ℝ) :
    ((q.initialLift hb w).slab.exit (q.entryCut hb w x)).x ∈ Icc (-m.J-1) (m.J+2) := by
  let D := (q.initialLift hb w).slab
  let a := q.entryCut hb w x
  have h := q.lifted w
  rw [q.initial_slabs hb] at h
  have pre := travel (J := m.J) (PeriodicLift.margin_prefix (pre := q.initialPrefix hb w)
    (rest := [(q.initialLift hb w).slab]) h).windows (lo (Int.fract x))
  change |a.x - Int.fract x| ≤ _ at pre
  have last := D.diagram.travel (q.initialLift hb w).window.speed a (right_mem_Icc.mpr D.duration.le)
  change |(D.exit a).x - a.x| ≤ m.J * D.T at last
  have upper := h.upper
  rw [PeriodicLift.elapsed_append,elapsed,elapsed,add_zero] at upper
  change 0 + 1 + m.J * (elapsed (q.initialPrefix hb w) + D.T) ≤ m.J+2 at upper
  change (D.exit a).x ∈ Icc _ _
  constructor <;> linarith only [upper,abs_le.mp pre,abs_le.mp last,
    Int.fract_nonneg x,Int.fract_lt_one x]

variable (h : (q.initialCell hb).InitialRow row)
include h

/-- No initial shock of the selected family is met, for any real terminal
coordinate. The projection includes all integer copies and reflection. -/
theorem initial_no_shock (s x : ℝ) (i : Fin row.length)
    (ha : (row.get i).wave.1 = family w) (hn : (row.get i).wave.2 < 0) :
    project w (q.curve w s s x) ≠ ((row.get i).x : Circle) := by
  intro hit
  obtain ⟨k,eq⟩ := (InitialBoundary.project_iff w (row.get i).x _).mp hit
  rw [← q.initialPoint_zero, q.initialPoint_eq hb w x ⟨le_rfl,(q.initialCell hb).time⟩,
    sub_zero] at eq
  change orient w (row.get i).x + k =
    ((q.initialLift hb w).slab.exit (q.entryCut hb w x)).x + ⌊x⌋ at eq
  have e : ((q.initialLift hb w).slab.exit (q.entryCut hb w x)).x =
      orient w (row.get i).x + ↑(k - ⌊x⌋) := by rw [Int.cast_sub]; linarith only [eq]
  exact h.avoid_shock (q.initialLift hb w) i _ ha hn
    (e ▸ q.initial_window hb w x) _ e

theorem initial_noStraddle (s x : ℝ) (cut : Cut) :
    InitialBoundary.NoStraddle w row (q.initialCell hb).f.v (q.curve w s s x) cut :=
  fun i hit ha hn => (q.initial_no_shock hb w h s x i ha hn hit).elim

omit h in
include hb in
theorem initial_line (x : ℝ) :
    ∃ v > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (q.initialPoint w x t).x = (q.initialPoint w x 0).x + v*t := by
  obtain ⟨row,h⟩ := (q.initialCell hb).initial_row
  let Q := q.initialLift hb w
  obtain ⟨v,hv,line⟩ := Q.slab.diagram.initial_line Q.slab.duration (h.sound_pos Q)
    (fun g hg => ⟨(h.speeds Q g hg).1,(h.speeds Q g hg).2.mp⟩) (q.entryCut hb w x)
  refine ⟨v,hv,?_⟩
  filter_upwards [line,Ioo_mem_nhdsGT (q.initialCell hb).time] with t ht time
  rw [q.initialPoint_eq hb w x (Ioo_subset_Ico_self time),
    q.initialPoint_eq hb w x ⟨le_rfl,(q.initialCell hb).time⟩,sub_zero]
  change trace Q.slab.c Q.slab.fs _ (Q.slab.T-t) + (⌊x⌋ : ℝ) =
    trace Q.slab.c Q.slab.fs _ Q.slab.T + (⌊x⌋ : ℝ) + v*t
  rw [ht,add_right_comm]

omit h

/-- Speed cut of the departing ray. At a tie use the side carried
on the open flight, before assigning a single flag at its bottom. -/
def initialCut (hb : 0 < b) (w : Bool) (x : ℝ) : Cut :=
  ⟨(q.initial_line hb w x).choose, ∀ᶠ t in 𝓝[>] (0 : ℝ), (q.initialPoint w x t).right⟩

theorem initialCut_pos (x : ℝ) : 0 < (q.initialCut hb w x).x :=
  (q.initial_line hb w x).choose_spec.1

theorem initialCut_line (s x : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      q.curve w s (s+t) x = q.curve w s s x + (q.initialCut hb w x).x*t := by
  filter_upwards [(q.initial_line hb w x).choose_spec.2] with t ht
  rw [← q.initialPoint_x,← q.initialPoint_zero]
  exact ht

theorem initialPoint_add (x t : ℝ) (k : ℤ) :
    q.initialPoint w (x+k) t = AssignedStrips.shift (q.initialPoint w x t) k :=
  PeriodicLift.split_shift (q.slabs w) (b-t) (lo x) k

/-- The cut of velocities, including its side, is independent of the
representative of the terminal coordinate. -/
theorem initialCut_add (x : ℝ) (k : ℤ) :
    q.initialCut hb w (x+k) = q.initialCut hb w x := by
  apply Cut.ext
  · obtain ⟨t,ht,h₁,h₂⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
      ((q.initialCut_line hb w 0 (x+k)).and (q.initialCut_line hb w 0 x))).exists
    rw [(q.lift w 0 _).translate,(q.lift w 0 0).translate] at h₁
    apply mul_right_cancel₀ ht.ne'
    linarith only [h₁,h₂]
  apply propext
  apply eventually_congr
  exact Eventually.of_forall fun t => by rw [q.initialPoint_add]; rfl

private theorem affine_tie (a b u v : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a + u*t = b + v*t ↔ a = b ∧ u = v := by
  rcases lt_trichotomy a b with lt | rfl | lt
  · filter_upwards [Backward.line_lt lt u v] with t ht
    exact iff_of_false ht.ne (fun h => lt.ne h.1)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [add_right_inj, and_iff_right rfl]
    exact ⟨mul_right_cancel₀ (ne_of_gt ht),fun e => by rw [e]⟩
  filter_upwards [Backward.line_lt lt v u] with t ht
  exact iff_of_false ht.ne' (fun h => lt.ne' h.1)

/-- On the final backward segment the split flag itself stabilizes.
The finite diagram rules out infinitely many isolated coincidences. -/
theorem initialCut_flag (x : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (q.initialPoint w x t).right ↔ (q.initialCut hb w x).right := by
  let D := (q.initialLift hb w).slab
  let a := q.entryCut hb w x
  let y := (q.initialPoint w x 0).x
  let v := (q.initialCut hb w x).x
  let P := ∃ g ∈ D.fs, g.W ∧ (g.pos D.T + (⌊x⌋ : ℝ) = y ∧ g.v = v) ∧ a.passed g.x
  have stable : ∀ᶠ t in 𝓝[>] (0 : ℝ), (q.initialPoint w x t).right ↔ P := by
    filter_upwards [Ioo_mem_nhdsGT (q.initialCell hb).time,
      (q.initial_line hb w x).choose_spec.2,
      (eventually_all_finset D.fs.toFinset).mpr (fun g _ =>
        affine_tie (g.pos D.T + (⌊x⌋ : ℝ)) y g.v v)] with t ht line ties
    rw [q.initialPoint_eq hb w x (Ioo_subset_Ico_self ht)] at line ⊢
    change trace D.c D.fs a (D.T-t) + (⌊x⌋ : ℝ) = y + v*t at line
    have tie (g : Front) (hg : g ∈ D.fs) :
        g.pos (D.T-t) = trace D.c D.fs a (D.T-t) ↔
          g.pos D.T + (⌊x⌋ : ℝ) = y ∧ g.v = v := by
      rw [← add_left_inj (⌊x⌋ : ℝ),line,Backward.pos_sub,add_right_comm]
      exact ties g (List.mem_toFinset.mpr hg)
    change (∃ g ∈ D.fs, g.W ∧ g.pos (D.T-t) = trace D.c D.fs a (D.T-t) ∧ a.passed g.x) ↔ P
    exact exists_congr fun g => and_congr_right fun hg =>
      and_congr_right fun _ => and_congr_left fun _ => tie g hg
  have flag : (q.initialCut hb w x).right ↔ P :=
    (eventually_congr stable).trans eventually_const
  exact stable.mono fun _ h => h.trans flag.symm

/-- The complete split point just after launch, including ties. -/
theorem initialCut_flight (s x : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), q.initialPoint w x t =
      ⟨q.curve w s s x + (q.initialCut hb w x).x*t, (q.initialCut hb w x).right⟩ := by
  filter_upwards [q.initialCut_line hb w s x,q.initialCut_flag hb w x] with t ht flag
  exact Cut.ext ((q.initialPoint_x w s x t).trans ht) (propext flag)

/-- Comparison with any affine track stabilizes in the open flight. -/
theorem initial_passed_flight (s x y v : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (q.initialPoint w x t).passed (y+v*t) ↔
      y < q.curve w s s x ∨
        (y = q.curve w s s x ∧ (q.initialCut hb w x).passed v) := by
  let a := q.initialCut hb w x
  rcases lt_trichotomy y (q.curve w s s x) with l | e | l
  · filter_upwards [q.initialCut_flight hb w s x,Backward.line_lt l v a.x] with t eq lt
    rw [eq]
    exact iff_of_true (Or.inl lt) (Or.inl l)
  · filter_upwards [q.initialCut_flight hb w s x,self_mem_nhdsWithin] with t eq ht
    have pos : 0 < t := ht
    rw [eq,e,or_iff_right (lt_irrefl _),and_iff_right rfl,Cut.passed,Cut.passed]
    simp only [add_lt_add_iff_left,add_right_inj,mul_lt_mul_iff_of_pos_right pos,
      mul_left_inj' pos.ne']
  filter_upwards [q.initialCut_flight hb w s x,Backward.line_lt l a.x v] with t eq lt
  rw [eq]
  exact iff_of_false (fun h => lt.not_ge (Cut.le_of_passed h))
    (fun h => h.elim l.not_gt (fun e => l.ne' e.1))

theorem initial_passed (s x y v : ℝ) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), (q.initialPoint w x t).passed (y+v*t)) ↔
      y < q.curve w s s x ∨
        (y = q.curve w s s x ∧ (q.initialCut hb w x).passed v) :=
  (eventually_congr (q.initial_passed_flight hb w s x y v)).trans eventually_const

theorem initial_right (s x y v : ℝ) :
    (¬∀ᶠ t in 𝓝[>] (0 : ℝ), (q.initialPoint w x t).passed (y+v*t)) ↔
      q.curve w s s x < y ∨
        (y = q.curve w s s x ∧ ¬(q.initialCut hb w x).passed v) := by
  rw [q.initial_passed hb w s]
  rcases lt_trichotomy y (q.curve w s s x) with l | e | l
  · simp [l,l.ne,l.not_gt]
  · simp [e]
  · simp [l,l.ne',l.not_gt]

/-- Upper anchor of a launch occurrence, using its original lift. -/
def initialAnchor (hb : 0 < b) (w : Bool) (row : List LaunchSpeeds.Front)
    (i : ℕ) : PeriodicLift.Anchor :=
  ⟨b-q.grid.cut 1, orient w (LaunchSpeeds.entry row i).x +
    orient w ((q.initialCell hb).f.v i) * q.grid.cut 1⟩

include h

/-- Even a simultaneous interaction at the top uses this same test.
Transport from the interior uses the central representative and then
restores the integer offset belonging to the launch occurrence. -/
theorem initial_anchor_passed (i : Fin row.length) (ha : (row.get i).wave.1 = family w)
    (x : ℝ) (k : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 (q.grid.cut 1)) :
    (q.initialPoint w x t).passed
        (orient w (row.get i).x + k + orient w ((q.initialCell hb).f.v i)*t) ↔
      ((q.initialAnchor hb w row i).add k).passed (q.slabs w) (lo x) := by
  let c := q.initialCell hb
  let Q := q.initialLift hb w
  let g := c.front w i
  let l := c.initialOffset w i + k
  have mem : g ∈ Q.slab.fs := Q.central i (h.occurrence i).1
  have hw : g.W := (h.front_family (w := w) i 0).mpr ha
  have len : Q.slab.T = q.grid.cut 1 := by rw [Q.length,sub_zero]
  have time : q.grid.cut 1 - t ∈ Ioo 0 Q.slab.T :=
    ⟨sub_pos.mpr ht.2, (sub_lt_self _ ht.1).trans_eq len.symm⟩
  have pos (v : ℝ) : g.pos (q.grid.cut 1-v) + l =
      orient w (row.get i).x + k + orient w (c.f.v i)*v := by
    have e := h.position w i k v
    change (g.x + l) - g.v * (q.grid.cut 1-v) =
      orient w ((row.get i).x + c.f.v i*v) + k at e
    rw [Front.pos]
    cases w <;> simp only [orient,Bool.false_eq_true,ite_false,ite_true] at e ⊢ <;>
      linarith only [e]
  have top : g.x + l = (q.initialAnchor hb w row i).pos + k := by
    have e := pos (q.grid.cut 1)
    rw [sub_self,Front.pos,mul_zero,sub_zero,add_right_comm] at e
    rw [initialAnchor,LaunchSpeeds.entry_eq i.isLt]
    exact e
  have test (p : Cut) :
      (PeriodicLift.split (q.slabs w) (b-t) p).passed (g.pos (q.grid.cut 1-t)) ↔
      (PeriodicLift.split (q.slabs w) (b-q.grid.cut 1) p).passed g.x := by
    have lift := q.lifted w
    rw [q.initial_slabs hb] at lift ⊢
    rw [show b-t = elapsed (q.initialPrefix hb w) + (q.grid.cut 1-t) by
          rw [q.initial_elapsed]; ring, ← q.initial_elapsed hb w]
    exact PeriodicLift.passed_interior lift mem hw time p
  change (PeriodicLift.split (q.slabs w) (b-t) (lo x)).passed _ ↔
    (PeriodicLift.split (q.slabs w) (b-q.grid.cut 1) (lo x)).passed
      ((q.initialAnchor hb w row i).pos + k)
  rw [← top,← pos t]
  have e : lo x = AssignedStrips.shift (lo (x-l)) l := by simp [lo,AssignedStrips.shift]
  rw [e,PeriodicLift.passed_shift,PeriodicLift.passed_shift]
  exact test _

theorem initial_anchor_side (s x : ℝ) (i : Fin row.length)
    (ha : (row.get i).wave.1 = family w) (k : ℤ) :
    PeriodicLift.side (q.slabs w) 0 (q.initialAnchor hb w row i) (x-k) ↔
      q.curve w s s x < orient w (row.get i).x + k ∨
        (orient w (row.get i).x + k = q.curve w s s x ∧
          ¬(q.initialCut hb w x).passed (orient w ((q.initialCell hb).f.v i))) := by
  rw [← PeriodicLift.side_add, PeriodicLift.side, sub_zero, ← q.initial_right hb w s]
  apply not_congr
  symm
  refine Iff.trans (eventually_congr ?_) eventually_const
  filter_upwards [Ioo_mem_nhdsGT (q.initialCell hb).time] with t ht
  exact q.initial_anchor_passed hb w h i ha x k ht

/-- At a coincident launch all contacts and opposite-family fronts fall
strictly behind the ray as soon as the flight opens. -/
theorem initial_transverse_lt (s x : ℝ) (i : Fin row.length)
    (ha : (row.get i).wave.1 ≠ family w) (k : ℤ)
    (hit : orient w (row.get i).x + k = q.curve w s s x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), orient w (row.get i).x + k +
      orient w ((q.initialCell hb).f.v i)*t < q.curve w s (s+t) x := by
  have le := le_of_not_gt (mt (h.oriented_pos (w := w) i).mp ha)
  filter_upwards [q.initialCut_line hb w s x,self_mem_nhdsWithin] with t eq ht
  rw [eq,hit]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (le.trans_lt (q.initialCut_pos hb w x)) ht) _

theorem initial_transverse_side (s x : ℝ) (i : Fin row.length)
    (ha : (row.get i).wave.1 ≠ family w) (k : ℤ) :
    (¬∀ᶠ t in 𝓝[>] (0 : ℝ), (q.initialPoint w x t).passed
      (orient w (row.get i).x + k + orient w ((q.initialCell hb).f.v i)*t)) ↔
      q.curve w s s x < orient w (row.get i).x + k := by
  rw [q.initial_right hb w s]
  exact or_iff_left fun e => ha ((h.oriented_pos (w := w) i).mp
    ((q.initialCut_pos hb w x).trans_le (Cut.le_of_not_passed e.2)))

omit h

/-- Principal labels use the anchor at the top of the first cell.
For the other labels equality at birth already counts as passed. -/
def initialSide (hb : 0 < b) (w : Bool) (row : List LaunchSpeeds.Front)
    (i : ℕ) (x : ℝ) : Prop :=
  if (LaunchSpeeds.entry row i).wave.1 = family w then
    PeriodicLift.side (q.slabs w) 0 (q.initialAnchor hb w row i) x
  else (q.initialPoint w x 0).x < orient w (LaunchSpeeds.entry row i).x

theorem initialSide_antitone (row : List LaunchSpeeds.Front) (i : ℕ) :
    Antitone (q.initialSide hb w row i) := by
  intro x y hxy
  unfold initialSide
  split
  · exact PeriodicLift.side_mono (q.lifted w) _ _ hxy
  rw [q.initialPoint_zero w 0,q.initialPoint_zero w 0]
  exact fun hy => ((q.lift w 0 0).mono hxy).trans_lt hy

private theorem initial_copy (s x y : ℝ) (k : ℤ) :
    (q.initialPoint w (x-k) 0).x < y ↔ q.curve w s s x < y + k := by
  rw [q.initialPoint_zero w s,sub_eq_add_neg,← Int.cast_neg,(q.lift w s s).translate,
    Int.cast_neg,← sub_eq_add_neg,sub_lt_iff_lt_add]

include h

/-- Read one initial label on every copy, without any restriction on x. -/
theorem initialSide_iff (s x : ℝ) (i : Fin row.length) (k : ℤ) :
    q.initialSide hb w row i (x-k) ↔
      q.curve w s s x < orient w (row.get i).x + k ∨
        (orient w (row.get i).x + k = q.curve w s s x ∧
          ¬(q.initialCut hb w x).passed (orient w ((q.initialCell hb).f.v i))) := by
  rw [initialSide,LaunchSpeeds.entry_eq i.isLt]
  split
  · rename_i ha
    exact q.initial_anchor_side hb w h s x i ha k
  rename_i ha
  rw [q.initial_copy w s, ← q.initial_right hb w s]
  exact (q.initial_transverse_side hb w h s x i ha k).symm

/-- The raw test stabilizes along the true forward track. This includes
contacts, opposite sounds, and a principal piece carrying the ray. -/
theorem initialSide_flight (x : ℝ) (i : Fin row.length) (k : ℤ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), q.initialSide hb w row i (x-k) ↔
      ¬(q.initialPoint w x t).passed
        (orient w (row.get i).x + k + orient w ((q.initialCell hb).f.v i)*t) := by
  let y := orient w (row.get i).x + k
  let v := orient w ((q.initialCell hb).f.v i)
  filter_upwards [q.initial_passed_flight hb w 0 x y v] with t ht
  exact (q.initialSide_iff hb w h 0 x i k).trans
    ((q.initial_right hb w 0 x y v).symm.trans
      (not_congr ((q.initial_passed hb w 0 x y v).trans ht.symm)))

open FiniteStrips (Run Short Ends)

variable {R : Run} {s : ℝ} {label : Fin row.length → ℕ}

/-- Only the time-s fields of the run are read. Labels can be any
numbering of the original occurrences. -/
theorem initial_split (curve : R.curve s = q.curve w s s)
    (side : ∀ i : Fin row.length, R.right s (label i) = q.initialSide hb w row i)
    (x : ℝ) :
    InitialBoundary.Split w row (q.initialCell hb).f.v R s x label (q.initialCut hb w x) := by
  refine ⟨q.initialCut_pos hb w x,?_⟩
  intro i k
  rw [side i,curve]
  exact q.initialSide_iff hb w h s x i k

theorem initial_endpoint (curve : R.curve s = q.curve w s s)
    (side : ∀ i : Fin row.length, R.right s (label i) = q.initialSide hb w row i)
    (x : ℝ) :
    InitialBoundary.Endpoint w row (q.initialCell hb).f.v R s x label := by
  refine ⟨_,q.initial_split hb w h curve side x,?_⟩
  rw [curve]
  exact q.initial_noStraddle hb w h s x _

omit h

/-! A frame uses canonical anchors for *every* label. For a transverse
label the strict launch inequality is an initial interval of terminal
coordinates. Its supremum gives a terminal anchor, up to the single
endpoint of that interval. -/

def initialThreshold (w : Bool) (y : ℝ) : ℝ :=
  sSup {x | (q.initialPoint w x 0).x < y}

theorem initialThreshold_iff {x y : ℝ} (ne : x ≠ q.initialThreshold w y) :
    x ≤ q.initialThreshold w y ↔ (q.initialPoint w x 0).x < y := by
  let f := q.curve w 0 0
  let A := {x | f x < y}
  have eq : q.initialThreshold w y = sSup A := by
    simp only [initialThreshold, q.initialPoint_zero w 0, A, f]
  have lift : FiniteStrips.Lift f := q.lift w 0 0
  obtain ⟨n,hn⟩ := exists_nat_gt |y-f 0|
  have hi : y < f n := by
    have h := lift.translate 0 n
    rw [zero_add,Int.cast_natCast] at h
    linarith only [h,(abs_lt.mp hn).2]
  have lo : f (-(n : ℝ)) < y := by
    have h := lift.translate 0 (-(n : ℤ))
    rw [zero_add,Int.cast_neg,Int.cast_natCast] at h
    linarith only [h,(abs_lt.mp hn).1]
  rw [eq] at ne ⊢
  rw [q.initialPoint_zero w 0]
  constructor
  · intro le
    obtain ⟨a,ha,lt⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨_,lo⟩) (le.lt_of_ne ne)
    exact (lift.mono lt.le).trans_lt ha
  intro hx
  apply le_csSup _ (show x ∈ A from hx)
  exact ⟨n,fun a ha => le_of_not_gt fun h => (hi.trans_le (lift.mono h.le)).not_gt ha⟩

def initialNetAnchor (hb : 0 < b) (w : Bool) (row : List LaunchSpeeds.Front)
    (i : ℕ) : PeriodicLift.Anchor :=
  if (LaunchSpeeds.entry row i).wave.1 = family w then q.initialAnchor hb w row i
  else ⟨0,q.initialThreshold w (orient w (LaunchSpeeds.entry row i).x)⟩

def initialGood (w : Bool) (row : List LaunchSpeeds.Front) (x : ℝ) : Prop :=
  ∀ i : Fin row.length, (row.get i).wave.1 ≠ family w → ∀ k : ℤ,
    x-k ≠ q.initialThreshold w (orient w (row.get i).x)

theorem initial_exceptions (row : List LaunchSpeeds.Front) :
    {x | ¬q.initialGood w row x}.Countable := by
  refine (countable_iUnion fun i : Fin row.length => countable_range fun k : ℤ =>
    q.initialThreshold w (orient w (row.get i).x) + (k : ℝ)).mono ?_
  intro x hx
  change ¬q.initialGood w row x at hx
  unfold initialGood at hx
  push Not at hx
  obtain ⟨i,_,k,he⟩ := hx
  exact mem_iUnion.mpr ⟨i,k,(sub_eq_iff_eq_add.mp he).symm⟩

open MeasureTheory in
theorem ae_initialGood (row : List LaunchSpeeds.Front) :
    ∀ᵐ x : ℝ, q.initialGood w row x :=
  (q.initial_exceptions w row).measure_zero volume

theorem initialNetAnchor_side {x : ℝ} (hx : q.initialGood w row x)
    (i : Fin row.length) (k : ℤ) :
    PeriodicLift.side (q.slabs w) 0 (q.initialNetAnchor hb w row i) (x-k) ↔
      q.initialSide hb w row i (x-k) := by
  rw [initialNetAnchor,initialSide,LaunchSpeeds.entry_eq i.isLt]
  split
  · rfl
  rename_i ha
  rw [PeriodicLift.side,PeriodicLift.Anchor.passed,sub_zero,PeriodicLift.split_terminal]
  simp only [lo,Cut.passed,and_false,or_false,not_lt]
  exact q.initialThreshold_iff w (hx i ha k)

include h

/-- In the family of the strip, the original anchor and any segment
representative differ by the known launch translation. -/
theorem initialNetAnchor_eq (i : Fin row.length) (ha : (row.get i).wave.1 = family w) :
    q.initialNetAnchor hb w row i =
      PeriodicLift.Anchor.add
        ⟨elapsed (q.initialPrefix hb w), ((q.cell (q.initialIndex hb)).front w i).x⟩
        ((q.initialCell hb).initialOffset w i) := by
  let c := q.initialCell hb
  have e := h.position w i 0 (q.grid.cut 1)
  rw [add_zero,sub_self,Front.pos,mul_zero,sub_zero,Int.cast_zero,add_zero] at e
  have pos : orient w (row.get i).x + orient w (c.f.v i)*q.grid.cut 1 =
      (c.front w i).x + c.initialOffset w i := by
    change _ = ((c.front w i).offset (c.initialOffset w i)).x
    rw [e]
    cases w <;> simp [orient,c,add_comm]
  change row[i.val].wave.1 = family w at ha
  rw [initialNetAnchor,LaunchSpeeds.entry_eq i.isLt,ite_eq_left ha,
    initialAnchor,LaunchSpeeds.entry_eq i.isLt,← q.initialCell_front hb w,q.initial_elapsed]
  exact congrArg (PeriodicLift.Anchor.mk _) pos

theorem initialNetAnchor_link (i : Fin row.length) (ha : (row.get i).wave.1 = family w)
    {f : Front} {k : ℤ} (eq : f = ((q.cell (q.initialIndex hb)).front w i).offset k) :
    PeriodicLift.Link (q.slabs w) (q.initialNetAnchor hb w row i)
      ⟨elapsed (q.initialPrefix hb w), f.x⟩ := by
  rw [q.initialNetAnchor_eq hb w h i ha,eq]
  exact .trans (.symm (.copy _ _)) (.copy _ k)

/-- Read the original occurrence lifts from canonical anchors by applying
one fixed integer per label, as in BoundaryOffset. -/
theorem initial_canonical_endpoint (distinct : Function.Injective label)
    (curve : R.curve s = q.curve w s s)
    (side : ∀ i : Fin row.length, R.right s (label i) =
      PeriodicLift.canonical (q.slabs w) 0 (q.initialNetAnchor hb w row i))
    {x : ℝ} (hx : q.initialGood w row x) :
    InitialBoundary.Endpoint w row (q.initialCell hb).f.v
      (R.withOffsets (Function.extend label
        (fun i => PeriodicLift.index (q.slabs w) (q.initialNetAnchor hb w row i)) (fun _ => 0)))
      s x label := by
  refine ⟨q.initialCut hb w x,⟨q.initialCut_pos hb w x,?_⟩,?_⟩
  · intro i k
    simp only [FiniteStrips.Run.withOffsets,distinct.extend_apply,side i,curve]
    rw [PeriodicLift.canonical_index,q.initialNetAnchor_side hb w hx]
    exact q.initialSide_iff hb w h s x i k
  change InitialBoundary.NoStraddle _ _ _ (R.curve s x) _
  rw [curve]
  exact q.initial_noStraddle hb w h s x _

/-- The only additional input about waves is the readout on the launch
row. No side or wave estimates on other strips are used here. -/
def initialIndexedIncidence (h : (q.initialCell hb).InitialRow row)
    {good : ℝ → Prop} (ok : ∀ x, good x → q.initialGood w row x)
    (distinct : Function.Injective label) (curve : R.curve s = q.curve w s s)
    (side : ∀ i : Fin row.length, R.right s (label i) =
      PeriodicLift.canonical (q.slabs w) 0 (q.initialNetAnchor hb w row i))
    (observed : ∀ I, Short I → Ends good I →
      R.waves I s = InitialBoundary.readout w row (fun i => label i ∈ R.fronts I s)) :
    InitialBoundary.IndexedIncidence w row (q.initialCell hb).f.v R s good where
  label := label
  distinct := distinct
  offset := Function.extend label
    (fun i => PeriodicLift.index (q.slabs w) (q.initialNetAnchor hb w row i)) (fun _ => 0)
  endpoint x hx := q.initial_canonical_endpoint hb w h distinct curve side (ok x hx)
  observed := observed

end Division
end Cycle.Driver.End
end PeriodicEuler
end
end
