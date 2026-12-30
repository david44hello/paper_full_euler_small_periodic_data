-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleRecord
public import PeriodicEuler.CycleLinks

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m}
  {γ c t d : ℝ} {F : Scene ℕ} {data : Data} {v : Speed}
  {i j f n : ℕ} {x : Memory} {s : Pending} {l r : List Ticket} {e : Ticket}

/-- Only live scene names carry a residual. A deleted name may still have
an entry in the total function used for the splice. -/
def Residual (F : Scene ℕ) (data : Data) (i : ℕ) :=
  i ∈ F.labels ∧ (data i).kind = none

namespace Ticket

def emits (e : Ticket) (i : ℕ) := i ∈ e.names ∧ (e.packet i).kind = none

def Birth (e : Ticket) := e.physical = true ∧ ∃ i, e.emits i

def ray (e : Ticket) (c t : ℝ) := e.before.x e.pair.1 + c * (t - e.time)

/-- The first component counts physical edits. At a mixed edit the new
residual inherits the tag of the first incoming name. The value on
physical or absent names is immaterial. -/
def advance (z : ℕ × (ℕ → ℕ)) (e : Ticket) : ℕ × (ℕ → ℕ) :=
  (if e.physical then z.1 + 1 else z.1, fun i =>
    if i ∈ e.names then (if e.physical then z.1 else z.2 e.pair.1) else z.2 i)

def tag (l : List Ticket) : ℕ → ℕ := (l.foldl advance (0,fun _ => 0)).2

private theorem count (l : List Ticket) (z : ℕ × (ℕ → ℕ)) :
    (l.foldl advance z).1 = z.1 + (l.filter physical).length := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih]
    cases h : a.physical <;> simp [advance,h,Nat.add_comm,Nat.add_left_comm]

theorem tag_append (l : List Ticket) (e : Ticket) (i : ℕ) :
    tag (l ++ [e]) i =
      if i ∈ e.names then
        (if e.physical then (l.filter physical).length else tag l e.pair.1)
      else tag l i := by
  simp only [tag,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [advance,count,Nat.zero_add]

theorem Valid.mixed_emit (h : e.Valid A) (hp : e.physical = false) :
    e.emits i ↔ i = Mixed.first e.before + 1 := by
  obtain ⟨y,_,_,names,packet,_⟩ := h.extra hp
  rw [emits,names,packet,Mixed.names]
  constructor
  · rintro ⟨hi,kind⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · simp [Mixed.output] at kind
    exact List.mem_singleton.mp hi
  rintro rfl
  simp [Mixed.output]

/-- At a physical birth the actual outgoing name has the nonzero
simplified-solver jump. In particular an exact solve cannot be its origin. -/
theorem Birth.read (b : e.Birth) {a : FirstStep.Pair A.D A.ε} (p : PairRead A e a) :
    a.product < A.θ ∧ a.point A.θ ≠ a.right ∧
      ∀ i, e.emits i → e.packet i = ⟨a.point A.θ,a.right,none⟩ := by
  have mem (i : ℕ) (hi : e.emits i) : e.packet i ∈ Physical.extras e.packet e.names :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i,hi.1,rfl⟩,by simp [hi.2]⟩
  obtain ⟨j,hj⟩ := b.2
  have ne : Physical.extras e.packet e.names ≠ [] :=
    fun eq => List.not_mem_nil (eq ▸ mem j hj)
  have diff := mt p.result.roster.no_extra.mpr ne
  refine ⟨lt_of_not_ge fun ge => ne (p.result.roster.accurate ge).1,diff,?_⟩
  intro i hi
  simpa only [p.result.roster.extra,Physical.residual,ite_eq_right diff,
    List.mem_singleton] using mem i hi

theorem Valid.one_emit (h : e.Valid A) (hi : e.emits i) (hj : e.emits j) : i = j := by
  cases hp : e.physical with
  | false => exact ((h.mixed_emit hp).mp hi).trans ((h.mixed_emit hp).mp hj).symm
  | true =>
    obtain ⟨a,p⟩ := h.pair hp
    let ids := e.names.filter fun k => (e.packet k).kind.isNone
    have single : ids.map e.packet = [⟨a.point A.θ,a.right,none⟩] := by
      have ne := (Birth.read ⟨hp,i,hi⟩ p).2.1
      simpa only [Physical.extras,List.filter_map,Function.comp_def,Physical.residual,
        ite_eq_right ne] using p.result.roster.extra
    have len : ids.length = 1 := by simpa using congrArg List.length single
    have mem (k : ℕ) (hk : e.emits k) : k ∈ ids := List.mem_filter.mpr ⟨hk.1,by simp [hk.2]⟩
    obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp len
    have first := mem i hi
    have second := mem j hj
    rw [hk,List.mem_singleton] at first second
    exact first.trans second.symm

theorem emitted (hi : e.emits i) (A : Clock m) :
    Residual (e.after A) e.next i ∧ (e.after A).x i = e.before.x e.pair.1 := by
  refine ⟨⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hi.1),?_⟩,?_⟩
  · simpa only [next,splice,ite_eq_left hi.1] using hi.2
  exact ite_eq_left hi.1

/-- The initial name is an actual output of the physical packet. -/
theorem Birth.label (b : e.Birth) (h : e.Valid A) (l : List Ticket) :
    ∃! i, e.emits i ∧ Residual (e.after A) e.next i ∧
      tag (l ++ [e]) i = (l.filter physical).length := by
  obtain ⟨i,hi⟩ := b.2
  refine ⟨i,⟨hi,(emitted hi A).1,?_⟩,fun j hj => h.one_emit hj.1 hi⟩
  rw [tag_append,ite_eq_left hi.1,ite_eq_left b.1]

theorem Valid.retained (h : e.Valid A) (hi : Residual e.before e.trace i)
    (one : i ≠ e.pair.1) (two : i ≠ e.pair.2) :
    Residual (e.after A) e.next i ∧ (e.after A).x i = e.before.x i ∧
      tag (l ++ [e]) i = tag l i := by
  obtain ⟨_,_,pack⟩ := h.solver.packet
  have old := pack.old hi.1
  refine ⟨⟨Finset.mem_union_left _ (Finset.mem_erase.mpr
    ⟨two,Finset.mem_erase.mpr ⟨one,hi.1⟩⟩),?_⟩,ite_eq_right old,?_⟩
  · simpa only [next,splice,ite_eq_right old] using hi.2
  rw [tag_append,ite_eq_right old]

theorem Valid.source (h : e.Valid A) (hi : Residual (e.after A) e.next i) :
    e.emits i ∨ (Residual e.before e.trace i ∧ i ≠ e.pair.1 ∧ i ≠ e.pair.2) := by
  obtain ⟨_,_,pack⟩ := h.solver.packet
  obtain ⟨mem,kind⟩ := hi
  rcases Finset.mem_union.mp mem with old | add
  · obtain ⟨two,rest⟩ := Finset.mem_erase.mp old
    obtain ⟨one,live⟩ := Finset.mem_erase.mp rest
    rw [next,splice,ite_eq_right (pack.old live)] at kind
    exact .inr ⟨⟨live,kind⟩,one,two⟩
  have added := List.mem_toFinset.mp add
  rw [next,splice,ite_eq_left added] at kind
  exact .inl ⟨added,kind⟩

/-- Every incoming residual survives. Only the mixed participant
changes its scene name. -/
theorem Valid.carry (h : e.Valid A) (hi : Residual e.before e.trace i) (l : List Ticket) :
    ∃ j, Residual (e.after A) e.next j ∧ tag (l ++ [e]) j = tag l i ∧
      (e.after A).x j = e.before.x i := by
  by_cases one : i = e.pair.1
  · subst i
    have hp : e.physical = false := by simp [physical,hi.2]
    have out := (h.mixed_emit hp).mpr rfl
    exact ⟨_,(emitted out A).1,by rw [tag_append,ite_eq_left out.1,hp]; rfl,
      (emitted out A).2⟩
  have two : i ≠ e.pair.2 := by
    rintro rfl
    cases hp : e.physical with
    | false =>
      obtain ⟨_,_,wave,_⟩ := h.extra hp
      simp [hi.2] at wave
    | true =>
      obtain ⟨a,p⟩ := h.pair hp
      have kind := hi.2
      simp [p.right] at kind
  obtain ⟨live,pos,eq⟩ := h.retained (l := l) hi one two
  exact ⟨i,live,eq,pos⟩

/-- The index is in the physical subsequence, even when the log also
contains mixed crossings. The position is compared on the circle. -/
def Origin (ps : List Ticket) (c t z : ℝ) (f : ℕ) :=
  ∃ hf : f < ps.length, ps[f].Birth ∧ ps[f].time ≤ t ∧
    Int.fract z = Int.fract (ps[f].ray c t)

theorem Origin.append {z : ℝ} (o : Origin l c t z f) (r : List Ticket) :
    Origin (l ++ r) c t z f := by
  obtain ⟨hf,b,le,pos⟩ := o
  refine ⟨by simp only [List.length_append]; omega,?_⟩
  rw [List.getElem_append_left hf]
  exact ⟨b,le,pos⟩

theorem Origin.move {z : ℝ} (o : Origin l c t z f) (hd : 0 ≤ d) :
    Origin l c (t+d) (z + c*d) f := by
  obtain ⟨hf,b,le,pos⟩ := o
  refine ⟨hf,b,le.trans (le_add_of_nonneg_right hd),?_⟩
  have eq : l[f].ray c (t+d) = l[f].ray c t + c*d := by unfold ray; ring
  rw [eq,Int.fract_eq_fract,add_sub_add_right_eq_sub]
  exact Int.fract_eq_fract.mp pos

end Ticket

open Ticket

/-- All residuals have their recorded origins, every birth is still
represented and two residuals cannot occupy the same site. -/
structure Rays (c t : ℝ) (l : List Ticket) (F : Scene ℕ) (data : Data) : Prop where
  read : ∀ i, Residual F data i → Origin (l.filter physical) c t (F.x i) (tag l i)
  cover : ∀ f (hf : f < (l.filter physical).length), (l.filter physical)[f].Birth →
    ∃ i, Residual F data i ∧ tag l i = f
  separate : ∀ i, Residual F data i → ∀ j, Residual F data j →
    Int.fract (F.x i) = Int.fract (F.x j) → i = j

namespace Rays

theorem injective (h : Rays c t l F data) (hi : Residual F data i)
    (hj : Residual F data j) (eq : tag l i = tag l j) : i = j := by
  have o := h.read i hi
  rw [eq] at o
  exact h.separate i hi j hj (o.choose_spec.2.2.trans (h.read j hj).choose_spec.2.2.symm)

/-- Geometric incidence with an actual past birth already identifies the tag. -/
theorem origin_iff (h : Rays c t l F data) (hi : Residual F data i) :
    Origin (l.filter physical) c t (F.x i) f ↔ tag l i = f := by
  constructor
  · rintro ⟨hf,b,_,pos⟩
    obtain ⟨j,hj,eq⟩ := h.cover f hf b
    have o := h.read j hj
    rw [eq] at o
    rw [h.separate i hi j hj (pos.trans o.choose_spec.2.2.symm),eq]
  rintro rfl
  exact h.read i hi

theorem unique (h : Rays c t l F data) (hi : Residual F data i) :
    ∃! f, Origin (l.filter physical) c t (F.x i) f :=
  ⟨_,h.read i hi,fun _ hf => ((h.origin_iff hi).mp hf).symm⟩

theorem label (h : Rays c t l F data) (hf : f < (l.filter physical).length)
    (b : (l.filter physical)[f].Birth) : ∃! i, Residual F data i ∧ tag l i = f := by
  obtain ⟨i,hi,eq⟩ := h.cover f hf b
  exact ⟨i,⟨hi,eq⟩,fun _ hj => h.injective hj.1 hi (hj.2.trans eq.symm)⟩

def embedding (h : Rays c t l F data) :
    {i // Residual F data i} ↪ Fin (l.filter physical).length where
  toFun i := ⟨tag l i.val,(h.read _ i.property).choose⟩
  inj' i j eq := Subtype.ext (h.injective i.property j.property (congrArg Fin.val eq))

theorem fly (h : Rays A.c t l F data)
    (tune : (F.withSpeeds (nominal G A.c data)).Adjustment
      ((F.withSpeeds (nominal G A.c data)).rigid A.c) A.ε v) (hd : 0 ≤ d) :
    Rays A.c (t+d) l ((F.withSpeeds v).move d) data := by
  have speed (i : ℕ) (hi : Residual F data i) : v i = A.c :=
    (fixed_speeds tune hi.1).1 hi.2
  refine ⟨?_,h.cover,?_⟩
  · intro i hi
    change Origin _ _ _ (F.x i + v i * d) _
    rw [speed i hi]
    exact (h.read i hi).move hd
  intro i hi j hj pos
  change Int.fract (F.x i + v i * d) = Int.fract (F.x j + v j * d) at pos
  rw [speed i hi,speed j hj,Int.fract_eq_fract,add_sub_add_right_eq_sub] at pos
  exact h.separate i hi j hj (Int.fract_eq_fract.mpr pos)

private theorem post_separate (h : Rays A.c e.time l e.before e.trace) (valid : e.Valid A)
    (hi : Residual (e.after A) e.next i) (hj : Residual (e.after A) e.next j)
    (pos : Int.fract ((e.after A).x i) = Int.fract ((e.after A).x j)) : i = j := by
  have away (k : ℕ) (hk : Residual e.before e.trace k) (one : k ≠ e.pair.1)
      (two : k ≠ e.pair.2) :
      Int.fract ((e.after A).x k) ≠ Int.fract (e.before.x e.pair.1) := by
    rw [(valid.retained (l := l) hk one two).2.1,← Scene.site_zero,← Scene.site_zero]
    exact fun eq => (valid.incoming.only k hk.1 eq).elim one two
  rcases valid.source hi with add | ⟨old,one,two⟩ <;>
    rcases valid.source hj with add' | ⟨old',one',two'⟩
  · exact valid.one_emit add add'
  · rw [(emitted add A).2] at pos
    exact (away j old' one' two' pos.symm).elim
  · rw [(emitted add' A).2] at pos
    exact (away i old one two pos).elim
  rw [(valid.retained (l := l) old one two).2.1,
    (valid.retained (l := l) old' one' two').2.1] at pos
  exact h.separate i old j old' pos

theorem replace (h : Rays A.c e.time l e.before e.trace) (valid : e.Valid A) :
    Rays A.c e.time (l ++ [e]) (e.after A) e.next := by
  refine ⟨?_,?_,fun _ hi _ hj => h.post_separate valid hi hj⟩
  · intro i hi
    rw [List.filter_append]
    rcases valid.source hi with add | ⟨old,one,two⟩
    · rw [(emitted add A).2,tag_append,ite_eq_left add.1]
      cases hp : e.physical with
      | false =>
        obtain ⟨_,jump,_⟩ := valid.extra hp
        rw [ite_eq_right (by decide : ¬ false = true)]
        exact (h.read _ ⟨valid.incoming.left,jump⟩).append _
      | true =>
        simp only [ite_true,List.filter_cons,hp,List.filter_nil]
        refine ⟨by simp,?_⟩
        simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero,
          ray,sub_self,mul_zero,add_zero]
        exact ⟨⟨hp,i,add⟩,le_rfl,trivial⟩
    obtain ⟨_,pos,eq⟩ := valid.retained (l := l) old one two
    rw [pos,eq]
    exact (h.read i old).append _
  rw [List.filter_append]
  intro f hf b
  by_cases lt : f < (l.filter physical).length
  · rw [List.getElem_append_left lt] at b
    obtain ⟨i,hi,eq⟩ := h.cover f lt b
    obtain ⟨j,hj,keep,_⟩ := valid.carry hi l
    exact ⟨j,hj,keep.trans eq⟩
  cases hp : e.physical with
  | false => simp [hp,lt] at hf
  | true =>
    simp only [List.filter_cons,hp,ite_true,List.filter_nil] at hf b
    have eq : f = (l.filter physical).length := by
      simp only [List.length_append,List.length_singleton] at hf
      omega
    subst f
    rw [List.getElem_append_right le_rfl] at b
    simp only [Nat.sub_self,List.getElem_cons_zero] at b
    obtain ⟨i,hi⟩ := b.2
    exact ⟨i,(emitted hi A).1,by rw [tag_append,ite_eq_left hi.1,ite_eq_left hp]⟩

end Rays

/-- This is automatic for the sampled launch, including the empty scene. -/
def Clock.NoResidual (A : Clock m) :=
  ∀ i ∈ A.scene.labels, (A.entries i).kind ≠ none

theorem Clock.noResidual {z : List LaunchSpeeds.Front} (init : A.entries = launchData z) :
    A.NoResidual := by
  intro i _
  simp [init,launchData]

theorem Clock.prefix_rays (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual) :
    Rays A.c t x.log F x.entries := by
  induction p with
  | start =>
    change Rays A.c 0 [] A.scene A.entries
    have empty (i : ℕ) (hi : Residual A.scene A.entries i) := init i hi.1 hi.2
    exact ⟨fun i hi => (empty i hi).elim,by simp,fun i hi => (empty i hi).elim⟩
  | fly _ tune first _ ih => exact ih.fly (A := A) tune first.pos.le
  | @replace n t x y F H s p prev hp rule loc ih =>
    obtain ⟨g,new,sol,rfl,rfl⟩ := rule
    let e : Ticket := ⟨t,F,p,x.entries,g,new⟩
    have valid : e.Valid A :=
      ⟨⟨(prefix_history prev).started ⟨p,hp⟩,(prev.clock zero_le_one).2⟩,
        prev.pending.incoming p hp,sol,loc⟩
    exact Rays.replace (l := x.log) ih valid

theorem Clock.Chosen.rays (p : A.Chosen γ n t x F s) (init : A.NoResidual) :
    Rays A.c t x.log F x.entries :=
  prefix_rays p.forget init

/-- The last clear flight of a completed execution transports exactly
the same tags as the preceding closed prefix. -/
theorem Clock.Ends.rays (p : A.Ends γ n x F) (init : A.NoResidual) :
    Rays A.c 1 x.log F x.entries := by
  obtain ⟨u,H,h,⟨rfl,rfl⟩|⟨lt,v,tune,_,rfl⟩⟩ := p
  · exact h.rays init
  simpa only [add_sub_cancel] using
    (h.rays init).fly (A := A) tune.adjustment (sub_nonneg.mpr lt.le)

/-- Recover the actual prefix just before a specified ticket. In particular
the scene, trace and pending pair belong to the same execution step. -/
theorem Clock.prefix_at_ticket (p : A.tracker.Prefix 1 n t x F s)
    (split : x.log = l ++ e :: r) :
    ∃ k q, A.tracker.Prefix 1 k e.time ⟨e.trace,l⟩ e.before q ∧ e.pair ∈ q := by
  induction p generalizing r with
  | start => simp [tracker] at split
  | fly _ _ _ _ ih => exact ih split
  | @replace n t x y F H s pair prev hp rule _ ih =>
    obtain ⟨g,new,_,rfl,rfl⟩ := rule
    let a : Ticket := ⟨t,F,pair,x.entries,g,new⟩
    change x.log ++ [a] = l ++ e :: r at split
    have rev := congrArg List.reverse split
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append] at rev
    cases hr : r.reverse with
    | nil =>
      simp only [hr,List.nil_append,List.cons_append,List.cons.injEq,List.reverse_inj] at rev
      obtain ⟨rfl,eq⟩ := rev
      subst l
      exact ⟨n,s,prev,hp⟩
    | cons b rest =>
      simp only [hr,List.cons_append,List.cons.injEq] at rev
      apply ih (r := rest.reverse)
      simpa using congrArg List.reverse rev.2

theorem Clock.rays_at (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (split : x.log = l ++ e :: r) :
    Rays A.c e.time l e.before e.trace ∧
    Rays A.c e.time (l ++ [e]) (e.after A) e.next := by
  obtain ⟨_,_,prev,_⟩ := prefix_at_ticket p split
  have h : Rays A.c e.time l e.before e.trace := prefix_rays prev init
  exact ⟨h,h.replace ((prefix_history p).valid e (by simp [split]))⟩

/-- At each splice the continuing label is determined, even when names
from much earlier scenes have been reused. -/
theorem Clock.carry_label (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (split : x.log = l ++ e :: r) (hi : Residual e.before e.trace i) :
    ∃! j, Residual (e.after A) e.next j ∧ tag (l ++ [e]) j = tag l i ∧
      (e.after A).x j = e.before.x i := by
  have valid := (prefix_history p).valid e (by simp [split])
  obtain ⟨j,hj,eq,pos⟩ := valid.carry hi l
  exact ⟨j,⟨hj,eq,pos⟩,fun _ hk =>
    (rays_at p init split).2.injective hk.1 hj (hk.2.1.trans eq.symm)⟩

namespace Ticket

/-- At a ticket the fold must stop just before its own edit. The history
distinguishes simultaneous tickets by site. -/
def prior (x : Memory) (e : Ticket) : List Ticket :=
  x.log.takeWhile fun a => decide (a.point ≠ e.point)

def mixedTag (x : Memory) (e : Ticket) := tag (prior x e) e.pair.1

private theorem prior_aux (before : ∀ a ∈ l, a.point ≠ e.point) (r : List Ticket) :
    (l ++ e :: r).takeWhile (fun a => decide (a.point ≠ e.point)) = l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ne := before a List.mem_cons_self
    simpa [ne] using ih (fun b hb => before b (List.mem_cons_of_mem _ hb))

theorem prior_eq (hist : History A t x F s) (split : x.log = l ++ e :: r) :
    prior x e = l := by
  have ord := hist.order
  rw [split,List.pairwise_append] at ord
  rw [prior,split]
  exact prior_aux (fun a ha => (ord.2.2 a ha e List.mem_cons_self).2) r

theorem split_prior (hist : History A t x F s) (he : e ∈ mixed x) :
    ∃ r, x.log = prior x e ++ e :: r := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem (List.mem_filter.mp he).1
  have split : x.log = l ++ e :: r := by simpa [List.append_assoc] using eq
  exact ⟨r,by rw [prior_eq hist split,split]⟩

/-- The first participant's old name and the new residual name read
the very same physical index. -/
theorem mixed_labels (hist : History A t x F s) (he : e ∈ mixed x)
    (split : x.log = l ++ e :: r) :
    Residual e.before e.trace e.pair.1 ∧
    Residual (e.after A) e.next (Mixed.first e.before + 1) ∧
    tag l e.pair.1 = mixedTag x e ∧
    tag (l ++ [e]) (Mixed.first e.before + 1) = mixedTag x e := by
  obtain ⟨mem,hm⟩ := List.mem_filter.mp he
  have hp : e.physical = false := by simpa using hm
  have valid := hist.valid e mem
  obtain ⟨_,jump,_⟩ := valid.extra hp
  have out := (valid.mixed_emit hp).mpr rfl
  rw [mixedTag,prior_eq hist split]
  exact ⟨⟨valid.incoming.left,jump⟩,(emitted out A).1,rfl,
    by rw [tag_append,ite_eq_left out.1,hp]; rfl⟩

/-- A mixed crossing is observed after just the physical edits to its left
in the log. This specifies a row even when several edits have the same time. -/
def mixedRow (x : Memory) (e : Ticket) := ((prior x e).filter physical).length

private theorem steps_prior (hist : History A t x F s) (he : e ∈ mixed x) :
    ∃ post, steps x = (prior x e).filter physical ++ post ∧
      (∀ a ∈ (prior x e).filter physical, Ordered a e) ∧ (∀ a ∈ post, Ordered e a) := by
  obtain ⟨r,split⟩ := split_prior hist he
  have hp : e.physical = false := by simpa using (List.mem_filter.mp he).2
  have ord := hist.order
  rw [split,List.pairwise_append,List.pairwise_cons] at ord
  refine ⟨r.filter physical,?_,fun a ha =>
    ord.2.2 a (List.mem_filter.mp ha).1 e List.mem_cons_self,fun a ha =>
    ord.2.1.1 a (List.mem_filter.mp ha).1⟩
  simp [steps,split,List.filter_append,hp]

theorem row_le (hist : History A t x F s) (he : e ∈ mixed x) : mixedRow x e ≤ x.size := by
  obtain ⟨post,eq,_⟩ := steps_prior hist he
  rw [Memory.size,eq,List.length_append]
  exact Nat.le_add_right _ _

theorem before_row (hist : History A t x F s) (he : e ∈ mixed x) (hf : f < x.size)
    (lt : f < mixedRow x e) :
    x.atStep f hf = ((prior x e).filter physical)[f]'lt ∧ Ordered (x.atStep f hf) e := by
  obtain ⟨post,eq,before,_⟩ := steps_prior hist he
  have same : x.atStep f hf = ((prior x e).filter physical)[f]'lt := by
    simp only [Memory.atStep,List.get_eq_getElem,eq,List.getElem_append_left lt]
  exact ⟨same,same.symm ▸ before _ (List.getElem_mem lt)⟩

theorem after_row (hist : History A t x F s) (he : e ∈ mixed x) (hf : f < x.size)
    (le : mixedRow x e ≤ f) : Ordered e (x.atStep f hf) := by
  obtain ⟨post,eq,_,after⟩ := steps_prior hist he
  simp only [Memory.atStep,List.get_eq_getElem,eq,List.getElem_append_right le]
  exact after _ (List.getElem_mem _)

structure RayOrigin (A : Clock m) (x : Memory) (e : Ticket) (f : ℕ) : Prop where
  bound : f < x.size
  birth : (x.atStep f bound).Birth
  earlier : (x.atStep f bound).time < e.time
  position : e.site = Int.fract ((x.atStep f bound).ray A.c e.time)

end Ticket

/-- Strictness follows even inside a simultaneous group. At equal times
the ray would still be at its birth site, which cannot be pending again. -/
theorem Clock.mixed_origin (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (he : e ∈ mixed x) : RayOrigin A x e (mixedTag x e) := by
  have hist := prefix_history p
  obtain ⟨r,split⟩ := split_prior hist he
  obtain ⟨_,_,prev,hp⟩ := prefix_at_ticket p split
  have live := (mixed_labels hist he split).1
  have o : Origin ((prior x e).filter physical) A.c e.time
      (e.before.x e.pair.1) (mixedTag x e) := (prefix_rays prev init).read _ live
  obtain ⟨lt,birth,le,pos⟩ := o
  have hf : mixedTag x e < x.size := lt_of_lt_of_le lt (row_le hist he)
  have eq := (before_row hist he hf lt).1
  refine ⟨hf,?_,?_,?_⟩ <;> rw [eq]
  · exact birth
  · refine le.lt_of_ne ?_
    intro same
    have mem := (List.mem_filter.mp (List.getElem_mem lt)).1
    apply (prefix_history prev).available _ hp _ mem
    refine Prod.ext same ?_
    rw [ray,same,sub_self,mul_zero,add_zero] at pos
    simpa only [point,site,Scene.site_zero] using pos.symm
  rw [site,Scene.site_zero]
  exact pos

theorem Ticket.RayOrigin.born (h : RayOrigin A x e f) (hist : History A t x F s)
    (he : e ∈ mixed x) : f < mixedRow x e :=
  lt_of_not_ge fun le => h.earlier.not_ge (after_row hist he h.bound le).1

theorem Clock.unique_mixed_origin (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (he : e ∈ mixed x) : ∃! f, RayOrigin A x e f := by
  refine ⟨_,mixed_origin p init he,?_⟩
  intro f h
  have hist := prefix_history p
  obtain ⟨_,split⟩ := split_prior hist he
  have live := (mixed_labels hist he split).1
  have lt := h.born hist he
  apply Eq.symm
  apply ((rays_at p init split).1.origin_iff live).mp
  refine ⟨lt,?_⟩
  rw [← (before_row hist he h.bound lt).1,← Scene.site_zero]
  exact ⟨h.birth,h.earlier.le,h.position⟩

namespace Ticket.RayOrigin

variable {st : ℕ → Family → List Crossings.Front} {tr : ℕ → Family → List Crossings.Track}
  {p : TurnCount.Stamp}

/-- The ray uses only the tape's clock and sites. Any observation with
the right time works, independently of the choice of physical paths. -/
theorem mixedPoint (h : RayOrigin A x e f) (a : Tape A x)
    (time : (a.diagram st tr).time p.row + p.offset = e.time) :
    TurnCount.mixedPoint (a.diagram st tr) A.c f p = e.point := by
  unfold TurnCount.mixedPoint TurnCount.ray
  simp only [time,a.site h.bound,a.time h.bound]
  exact Prod.ext rfl h.position.symm

theorem hit (h : RayOrigin A x e f) (a : Tape A x) (he : e ∈ mixed x)
    (time : (a.diagram st tr).time p.row + p.offset = e.time)
    {marks : TransverseGeneration.Marks} {g : ℕ} {u : Crossings.Track}
    (label : (g,u) ∈ marks.row p.row)
    (second : e.before.site e.pair.2 0 = Int.fract (u.x p.offset)) :
    TurnCount.mixedHit (a.diagram st tr) marks A.c f g p :=
  TurnCount.mixedHit.of_incoming (a.valid e (List.mem_filter.mp he).1).incoming label
    (by rw [h.mixedPoint a time]; rfl) second

end Ticket.RayOrigin

def Ticket.rayStamp (x : Memory) (e : Ticket) (D : Diagram) : TurnCount.Stamp :=
  ⟨mixedRow x e,e.time - D.time (mixedRow x e)⟩

theorem Ticket.rayStamp_time (x : Memory) (e : Ticket) (D : Diagram) :
    D.time (rayStamp x e D).row + (rayStamp x e D).offset = e.time :=
  add_sub_cancel _ _

/-- On the tape the observation always fits, including a partial last
flight and edits on the same time slice as the crossing. -/
theorem Ticket.rayStamp_fits (hist : History A t x F s) (he : e ∈ mixed x)
    (a : Tape A x) (st : ℕ → Family → List Crossings.Front)
    (tr : ℕ → Family → List Crossings.Track) :
    (rayStamp x e (a.diagram st tr)).fits (TurnCount.span (a.diagram st tr) x.size t) := by
  have row := row_le hist he
  have mem := (List.mem_filter.mp he).1
  change 0 ≤ e.time - (a.diagram st tr).time (mixedRow x e) ∧
    e.time - (a.diagram st tr).time (mixedRow x e) ≤
      TurnCount.span (a.diagram st tr) x.size t (mixedRow x e)
  constructor
  · apply sub_nonneg.mpr
    cases eq : mixedRow x e with
    | zero => exact (hist.valid e mem).time.1.le
    | succ j =>
      have lt : j < mixedRow x e := eq.symm ▸ Nat.lt_succ_self j
      have hj := lt.trans_le row
      rw [a.time hj]
      exact (before_row hist he hj lt).2.1
  rcases row.eq_or_lt with eq | lt
  · rw [TurnCount.span,ite_eq_left eq]
    exact sub_le_sub_right (hist.past e mem) _
  rw [TurnCount.span,ite_eq_right lt.ne,Diagram.dt,a.time lt]
  exact sub_le_sub_right (after_row hist he lt le_rfl).1 _

/-- Incidence for the physical diagram read from this prefix, without
any hypotheses about its stages, paths, or geometry. -/
theorem Clock.mixed_ray (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (he : e ∈ mixed x) (st : ℕ → Family → List Crossings.Front)
    (tr : ℕ → Family → List Crossings.Track) :
    let D := (tape p).diagram st tr
    let z := rayStamp x e D
    mixedTag x e < z.row ∧ z.row ≤ x.size ∧ z.fits (TurnCount.span D x.size t) ∧
      TurnCount.mixedPoint D A.c (mixedTag x e) z = e.point ∧
      MixedLoad.Clear D A.c (mixedTag x e) z := by
  intro D z
  have hist := prefix_history p
  have origin := mixed_origin p init he
  have pointEq : TurnCount.mixedPoint D A.c (mixedTag x e) z = e.point :=
    origin.mixedPoint (tape p) (rayStamp_time x e D)
  refine ⟨origin.born hist he,row_le hist he,rayStamp_fits hist he (tape p) st tr,pointEq,?_⟩
  intro _ j hj
  have bound := lt_of_lt_of_le hj (row_le hist he)
  rw [pointEq,show D.point j = (x.atStep j bound).point from (tape p).point bound]
  exact Ne.symm (before_row hist he bound hj).2.2

end Cycle
end PeriodicEuler
end
end
