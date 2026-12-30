-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleRotate
public import PeriodicEuler.CycleFlight
public import PeriodicEuler.GapTrace

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight LocalFans RunInput FrontConvergence Localize

set_option autoImplicit false

variable {F : Scene ℕ} {v x : Speed} {p : Pending} {f : Data}
  {l : List ℕ} {a : State} {i j : ℕ} {y u z : ℝ}

/-! Read the actual state just to the right of the last lifted label.
The definition does not depend on a choice of cut or ordering of the labels.
The fallback state is used only when the circle has no fronts. -/

structure Prev (F : Scene ℕ) (y : ℝ) (i : ℕ) (u : ℝ) : Prop where
  mem : i ∈ F.labels
  site : Int.fract u = F.site i 0
  le : u ≤ y
  last : ∀ k ∈ F.labels, ∀ t, Int.fract t = F.site k 0 → t ≤ y → t ≤ u

structure Next (F : Scene ℕ) (y : ℝ) (j : ℕ) (z : ℝ) : Prop where
  mem : j ∈ F.labels
  site : Int.fract z = F.site j 0
  lt : y < z
  first : ∀ k ∈ F.labels, ∀ t, Int.fract t = F.site k 0 → y < t → z ≤ t

theorem exists_prev (ne : F.labels.Nonempty) (y : ℝ) : ∃ i u, Prev F y i u := by
  let q (k : ℕ) := F.x k + (⌊y - F.x k⌋ : ℝ)
  obtain ⟨i, hi, best⟩ := Finset.exists_max_image _ q ne
  refine ⟨i, q i, hi, ?_, ?_, ?_⟩
  · rw [Scene.site_zero]
    exact Int.fract_add_intCast _ _
  · unfold q
    linarith only [Int.floor_le (y - F.x i)]
  · intro k hk t ht le
    rw [Scene.site_zero] at ht
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp ht
    apply le_trans _ (best k hk)
    unfold q
    have bound : m ≤ ⌊y - F.x k⌋ := Int.le_floor.mpr (by linarith only [hm, le])
    linarith only [hm, (Int.cast_le (R := ℝ)).mpr bound]

def gapProfile (F : Scene ℕ) (f : Data) (a : State) : Profile := fun y =>
  if ne : F.labels.Nonempty then (f (exists_prev ne y).choose).right else a

theorem gapProfile_empty (h : F.labels = ∅) (f : Data) (a : State) (y : ℝ) :
    gapProfile F f a y = a := by simp [gapProfile, h]

theorem Prev.read (h : Prev F y i u)
    (distinct : InjOn (fun k => F.site k 0) (F.labels : Set ℕ)) :
    gapProfile F f a y = (f i).right := by
  have ne : F.labels.Nonempty := ⟨i,h.mem⟩
  rw [gapProfile, dite_eq_left ne]
  obtain ⟨t, ht⟩ := (exists_prev ne y).choose_spec
  have e := le_antisymm (h.last _ ht.mem t ht.site ht.le) (ht.last _ h.mem u h.site h.le)
  rw [distinct ht.mem h.mem (ht.site.symm.trans (e ▸ h.site))]

private theorem copy_step {s t : ℝ} (eq : Int.fract s = Int.fract t) (lt : t < s) :
    t + 1 ≤ s := by
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp eq
  have pos : (0 : ℤ) < m := by exact_mod_cast (hm ▸ sub_pos.mpr lt : (0 : ℝ) < m)
  have one : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  linarith only [hm, one]

/-- At ordinary times neither endpoint of the allowed lift interval
can be shared by two labels. -/
theorem Order.strict_gaps (h : Order F v p x l)
    (distinct : InjOn (fun k => F.site k 0) (F.labels : Set ℕ)) :
    l.Pairwise (fun i j => x i < x j ∧ x j < x i + 1) := by
  have mem (k : ℕ) (hk : k ∈ l) : k ∈ F.labels := h.labels ▸ List.mem_toFinset.mpr hk
  refine (h.pairs.and h.unique).imp_of_mem fun {i j} hi hj pair => ?_
  have ne : Int.fract (x i) ≠ Int.fract (x j) := by
    rw [h.site _ hi, h.site _ hj]
    exact fun e => pair.2 (distinct (mem _ hi) (mem _ hj) e)
  refine ⟨pair.1.left.lt_of_ne fun e => ne (congrArg Int.fract e),
    pair.1.right.lt_of_ne fun e => ne ?_⟩
  rw [e, Int.fract_add_one]

/-- Telescoping along a word only needs the shared intermediate states. -/
theorem Chain.telescope {b : State} {E : Type*} [AddCommGroup E] (h : Chain f a l b)
    (unique : l.Nodup) (g : State → E) :
    ∑ k ∈ l.toFinset, (g (f k).right - g (f k).left) = g b - g a := by
  induction h with
  | nil => simp
  | cons _ ih =>
    obtain ⟨ne, rest⟩ := List.nodup_cons.mp unique
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using ne), ih rest]
    abel

/-- Closure in the original sparse labels, even before ties are separated. -/
theorem Cyclic.closed {E : Type*} [AddCommGroup E] (h : Cyclic F v p f) (g : State → E) :
    ∑ k ∈ F.labels, (g (f k).right - g (f k).left) = 0 := by
  obtain ⟨x, l, a, ord, path⟩ := h
  rw [← ord.labels, path.telescope ord.unique g, sub_self]

private theorem Chain.nil_ends {b : State} (h : Chain f a [] b) : a = b := by
  cases h
  rfl

/-- Cut the closed word at the geometric predecessor. The successor
must be the very next letter, or the same letter one turn later. -/
theorem Cyclic.adjacent (h : Cyclic F v p f)
    (distinct : InjOn (fun k => F.site k 0) (F.labels : Set ℕ))
    (prev : Prev F y i u) (next : Next F y j z) :
    (f i).right = (f j).left := by
  obtain ⟨x, l, a, ord, path⟩ := h
  have hi : i ∈ l := by rw [← List.mem_toFinset, ord.labels]; exact prev.mem
  obtain ⟨s, r, rfl⟩ := List.append_of_mem hi
  obtain ⟨b, chain⟩ := path.rotate
  have rot := ord.rotate
  rw [List.cons_append] at rot chain
  generalize rotateLift x s = w at rot
  generalize r ++ s = tail at rot chain
  have hj : j ∈ i :: tail := by rw [← List.mem_toFinset, rot.labels]; exact next.mem
  have strict := rot.strict_gaps distinct
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp
    (prev.site.trans (rot.site i List.mem_cons_self).symm)
  have shift (k : ℕ) (hk : k ∈ i :: tail) :
      Int.fract (w k + m) = F.site k 0 := by rw [Int.fract_add_intCast, rot.site _ hk]
  cases chain with
  | cons more =>
    cases tail with
    | nil =>
      have e := List.mem_singleton.mp hj
      subst j
      exact more.nil_ends
    | cons k t =>
      obtain ⟨first, rest⟩ := List.pairwise_cons.mp strict
      have hk : k ∈ i :: k :: t := List.mem_cons_of_mem _ List.mem_cons_self
      have inF : k ∈ F.labels := rot.labels ▸ List.mem_toFinset.mpr hk
      have bounds := first k List.mem_cons_self
      have after : y < w k + m := by
        by_contra! bad
        have le := prev.last k inF _ (shift k hk) bad
        linarith only [le, bounds.1, hm]
      have least := next.first k inF _ (shift k hk) after
      have uz := prev.le.trans_lt next.lt
      rcases List.mem_cons.mp hj with e | hj'
      · subst j
        have bound := copy_step (next.site.trans prev.site.symm) uz
        linarith only [least, bound, bounds.2, hm]
      rcases List.mem_cons.mp hj' with e | later
      · rw [e]
        exact more.head_eq
      have lt := ((List.pairwise_cons.mp rest).1 j later).1
      have step := copy_step ((shift j hj).trans next.site.symm)
        (least.trans_lt (add_lt_add_left lt _))
      linarith only [step, (first j hj').2, hm, uz]

/-- The two endpoint descriptions of every lifted gap agree. -/
theorem Cyclic.read_left (h : Cyclic F v p f)
    (distinct : InjOn (fun k => F.site k 0) (F.labels : Set ℕ))
    (next : Next F y j z) : gapProfile F f a y = (f j).left := by
  obtain ⟨i,u,prev⟩ := exists_prev ⟨j,next.mem⟩ y
  exact (prev.read distinct).trans (h.adjacent distinct prev next)

/-- Strict inequalities persist for short affine motion in both time
directions. In particular this covers a front crossing the chosen cut. -/
theorem Order.nearby (h : Order F v p x l)
    (distinct : InjOn (fun k => F.site k 0) (F.labels : Set ℕ)) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      Order (F.move t) v p (fun i => x i + F.speed i * t) l ∧
      InjOn (fun k => (F.move t).site k 0) ((F.move t).labels : Set ℕ) := by
  let w (t : ℝ) (k : ℕ) := x k + F.speed k * t
  have cont (k) : ContinuousAt (fun t => w t k) 0 := by unfold w; fun_prop
  have stable : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ i j : Fin l.length, i < j →
        w t (l.get i) < w t (l.get j) ∧ w t (l.get j) < w t (l.get i) + 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases lt : i < j
    · obtain ⟨lo, hi⟩ := List.pairwise_iff_get.mp (h.strict_gaps distinct) i j lt
      filter_upwards [(cont (l.get i)).eventually_lt (cont (l.get j)) (by simpa [w] using lo),
        (cont (l.get j)).eventually_lt ((cont (l.get i)).add continuousAt_const)
          (by simpa [w] using hi : w 0 (l.get j) < w 0 (l.get i) + 1)]
        with t hlo hhi using fun _ => ⟨hlo, hhi⟩
    exact Eventually.of_forall fun _ hij => (lt hij).elim
  filter_upwards [stable] with t ht
  have site (k : ℕ) (hk : k ∈ l) : Int.fract (w t k) = (F.move t).site k 0 := by
    have eq := h.site k hk
    rw [Scene.site_zero] at eq
    rw [Scene.move_site_zero]
    change Int.fract (x k + F.speed k * t) = Int.fract (F.x k + F.speed k * t)
    rw [Int.fract_eq_fract, add_sub_add_right_eq_sub]
    exact Int.fract_eq_fract.mp eq
  have pairs : l.Pairwise (fun i j => w t i < w t j ∧ w t j < w t i + 1) :=
    List.pairwise_iff_get.mpr ht
  refine ⟨⟨h.unique, h.labels, site, pairs.imp fun e =>
    ⟨e.1.le, e.2.le, fun r => (e.1.ne r).elim, fun r => (e.2.ne r).elim⟩⟩, ?_⟩
  have index (k : ℕ) (hk : k ∈ (F.move t).labels) : ∃ d, l.get d = k := by
    apply List.mem_iff_get.mp
    rw [← List.mem_toFinset, h.labels]
    exact hk
  intro i hi j hj eq
  obtain ⟨d,rfl⟩ := index i hi
  obtain ⟨e,rfl⟩ := index j hj
  have same := (site _ (l.get_mem d)).trans (eq.trans (site _ (l.get_mem e)).symm)
  rcases lt_trichotomy d e with lt | rfl | gt
  · exact ((ht d e lt).2.not_ge (copy_step same.symm (ht d e lt).1)).elim
  · rfl
  · exact ((ht e d gt).2.not_ge (copy_step same (ht e d gt).1)).elim

/-- A labelling of an arbitrary row by the scene. Positions may be
relifted independently. No profile or assertion about gaps is supplied. -/
structure GapRow (F : Scene ℕ) (f : Data) (q : Row) where
  label : Fin q.m ≃ ↥F.labels
  site : ∀ i, ((q.front i).x : Circle) = (F.x (label i) : Circle)
  speed : ∀ i, (q.front i).speed = F.speed (label i)
  left : ∀ i, (q.front i).left = (f (label i)).left
  right : ∀ i, (q.front i).right = (f (label i)).right

/-- The same state is retained throughout an empty flight. -/
def gapFlow (F : Scene ℕ) (f : Data) (a : State) : Flow :=
  fun t => gapProfile (F.move t) f a

@[simp] theorem gapFlow_zero (F : Scene ℕ) (f : Data) (a : State) :
    gapFlow F f a 0 = gapProfile F f a := by
  have e : F.move 0 = F := by simp [Scene.move, Scene.track]
  rw [gapFlow, e]

/-- Rebase a flight at the observation time without changing the profile. -/
theorem gapFlow_add (F : Scene ℕ) (f : Data) (a : State) (t : ℝ) :
    (fun s => gapFlow F f a (t+s)) = gapFlow (F.move t) f a := by
  funext s
  have eq : F.move (t+s) = (F.move t).move s := by
    simp [Scene.move, Scene.track, mul_add, add_assoc]
  rw [gapFlow, eq]
  rfl

private theorem fract_of_coe {s t : ℝ} (e : (s : Circle) = (t : Circle)) :
    Int.fract s = Int.fract t := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at e
  obtain ⟨n, hn⟩ := e
  exact Int.fract_eq_fract.mpr ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn.symm⟩

namespace GapRow

variable {q : Row} (r : GapRow F f q)

include r in
theorem distinct (d : InjOn (fun k => F.site k 0) (F.labels : Set ℕ)) :
    Function.Injective (fun i => ((q.front i).x : Circle)) := by
  intro i j he
  apply r.label.injective
  apply Subtype.ext
  apply d (r.label i).property (r.label j).property
  simp only [Scene.site_zero]
  exact fract_of_coe ((r.site i).symm.trans (he.trans (r.site j)))

theorem pos_iff (i : Fin q.m) (t y : ℝ) :
    Int.fract y = (F.move t).site (r.label i) 0 ↔ ∃ n : ℤ, pos q (i,n) t = y := by
  have eq : Int.fract ((q.front i).x + (q.front i).speed * t) =
      (F.move t).site (r.label i) 0 := by
    rw [Scene.move_site_zero, r.speed]
    unfold Scene.site Scene.track
    simp only [Int.fract_eq_fract, add_sub_add_right_eq_sub]
    exact Int.fract_eq_fract.mp (fract_of_coe (r.site i))
  rw [← eq, Int.fract_eq_fract]
  apply exists_congr
  intro n
  simp only [pos]
  constructor <;> intro h <;> linarith only [h]

theorem pos_site (d : Lift q) (t : ℝ) :
    Int.fract (pos q d t) = (F.move t).site (r.label d.1) 0 :=
  (r.pos_iff d.1 t _).mpr ⟨d.2, rfl⟩

include r

theorem cover {t : ℝ} (hi : i ∈ F.labels) (e : Int.fract y = (F.move t).site i 0) :
    ∃ d : Lift q, (r.label d.1).val = i ∧ pos q d t = y := by
  obtain ⟨j,hj⟩ := r.label.surjective ⟨i,hi⟩
  obtain ⟨n,hn⟩ := (r.pos_iff j t y).mp (by rw [hj]; exact e)
  exact ⟨(j,n), congrArg Subtype.val hj, hn⟩

theorem inGaps {t : ℝ} (h : Cyclic (F.move t) v p f)
    (d : InjOn (fun k => (F.move t).site k 0) ((F.move t).labels : Set ℕ)) (a : State) :
    InGaps q t (gapFlow F f a t) := by
  constructor
  · intro b y lt first
    rw [r.left]
    refine h.read_left d (z := pos q b t)
      ⟨(r.label b.1).property, r.pos_site b t, lt, ?_⟩
    intro k hk u hu hy
    obtain ⟨c,_,rfl⟩ := r.cover hk hu
    exact first c hy
  · intro b y le last
    rw [r.right]
    refine Prev.read (u := pos q b t)
      ⟨(r.label b.1).property, r.pos_site b t, le, ?_⟩ d
    intro k hk u hu hy
    obtain ⟨c,_,rfl⟩ := r.cover hk hu
    exact last c hy

/-- Short-time affine readout at a distinct slice, with no condition
on the speeds beyond using the same speeds in the scene and the row. -/
theorem ordinary (h : Cyclic F v p f)
    (d : InjOn (fun k => F.site k 0) (F.labels : Set ℕ)) (a : State) :
    Ordinary q (gapFlow F f a) := by
  obtain ⟨x, l, b, ord, path⟩ := h
  refine ⟨fun _ _ eq => r.distinct d (congrArg (fun s : ℝ => (s : Circle)) eq), ?_, ?_⟩
  · filter_upwards [ord.nearby d] with t ht
    exact r.inGaps ⟨_, l, b, ht.1, path⟩ ht.2 a
  · intro hm
    have empty : F.labels = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro k hk
      have bound := (r.label.symm ⟨k,hk⟩).isLt
      omega
    exact Eventually.of_forall fun t y =>
      (gapProfile_empty (F := F.move t) empty f a y).trans
        (gapProfile_empty (F := F.move 0) empty f a 0).symm

variable (h : Cyclic F v p f) (d : InjOn (fun k => F.site k 0) (F.labels : Set ℕ))
include h d

theorem gaps (a : State) : InGaps q 0 (gapProfile F f a) := by
  simpa only [gapFlow_zero] using (r.ordinary h d a).states.self_of_nhds

theorem periodic (a : State) : Function.Periodic (gapProfile F f a) 1 := by
  simpa only [gapFlow_zero] using (r.ordinary h d a).periodic

theorem trace (a : State) (g : State → ℝ) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    g (gapProfile F f a y) = g (gapProfile F f a 0) +
      EntropyStep.Jump.trace (q.jumps g) y := by
  have empty (hm) := ((r.ordinary h d a).empty hm).self_of_nhds
  simpa only [gapFlow_zero] using
    (r.ordinary h d a).states.self_of_nhds.trace (r.distinct d) empty g y hy

/-- Counting the seam at 1 closes every scalar observable. -/
theorem trace_one (g : State → ℝ) : EntropyStep.Jump.trace (q.jumps g) 1 = 0 := by
  have o := r.ordinary h d 0
  exact o.states.self_of_nhds.trace_one (r.distinct d) (fun hm => (o.empty hm).self_of_nhds) g

/-- Every integer copy is locally the two-state step moving with the
actual speed of the label, including a copy at the seam. -/
theorem at_site (lifts : ∀ k, (q.front k).x ∈ Ico z (z+1))
    (a : State) (hi : i ∈ F.labels) (hy : Int.fract y = F.site i 0) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (0,y), gapFlow F f a w.1 w.2 =
      jump (f i).left (f i).right (y + F.speed i * w.1) w.2 := by
  obtain ⟨b,hb,ey⟩ := r.cover (t := 0) hi (by rw [Scene.move_site_zero]; exact hy)
  have step := (r.ordinary h d a).at_front lifts b
  rw [ey] at step
  have pos_eq (t : ℝ) : pos q b t = y + F.speed i * t := by
    simp only [pos, mul_zero, add_zero] at ey
    rw [pos, ey, r.speed, hb]
  simpa only [pos_eq, r.left, r.right, hb] using step

theorem sides (lifts : ∀ k, (q.front k).x ∈ Ico z (z+1))
    (a : State) (hi : i ∈ F.labels) (hy : Int.fract y = F.site i 0) :
    Function.leftLim (gapProfile F f a) y = (f i).left ∧
    gapProfile F f a y = (f i).right ∧
    Function.rightLim (gapProfile F f a) y = (f i).right := by
  have cont : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝 y) (𝓝 (0,y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have near : ∀ᶠ t in 𝓝 y, gapProfile F f a t =
      if t < y then (f i).left else (f i).right := by
    simpa only [gapFlow_zero, jump, mul_zero, add_zero] using
      cont.eventually (r.at_site h d lifts a hi hy)
  refine ⟨leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_),
    by simpa using near.self_of_nhds, rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)⟩
  · filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht lt
    exact (ht.trans (ite_eq_left (show t < y from lt))).symm
  · filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht gt
    exact (ht.trans (ite_eq_right (show y < t from gt).not_gt)).symm

end GapRow

variable {G : Gas} {base : State} {L : LineSolver G base} {R c ε : ℝ}

/-- Use the solver fan of the two actual states. The speed argument is
the one used by the scene, also for a residual front. -/
def Entry.gapFront (e : Entry) (models : LineFans L) (R x v : ℝ) : Front where
  x := x
  left := e.left
  right := e.right
  speed := v
  fan := models.fan e.left e.right
  kind := match e.kind with
    | some w => (FanReadout.physical models ⟨x,e.left,e.right,w⟩ v).kind
    | none => (FanReadout.extra models R x e.left e.right v).kind

def Entry.gapFamily (e : Entry) : Bool :=
  match e.kind with
  | some w => FanReadout.family ⟨0,e.left,e.right,w⟩
  | none => false

theorem Entry.gapSource (e : Entry) (models : LineFans L) (R x v : ℝ)
    (legal : e.Legal G base ε) (fit : e.Fits G c v) (small : |v - e.nominal G c| ≤ ε) :
    FanReadout.Source models R c ε e.gapFamily (e.gapFront models R x v) := by
  cases he : e.kind with
  | none =>
    simp only [Entry.Fits,he] at fit
    simp only [gapFamily,gapFront,he,fit]
    exact .residual _ _ _ _
  | some w =>
    simp only [Legal,Fits,nominal,he] at legal fit small
    simp only [gapFamily,gapFront,he]
    exact .wave (f := ⟨x,e.left,e.right,w⟩) legal le_rfl fit small

def gapLift (L : LineSolver G base) (x : ℝ) : ℝ :=
  AddCircle.equivIco (1 : ℝ) (start L) (x : Circle)

/-- Enumerate the live labels, including nonphysical ones, once. -/
def gapRow (models : LineFans L) (R : ℝ) (F : Scene ℕ) (f : Data) : Row where
  m := F.labels.card
  front i :=
    let k := F.labels.equivFin.symm i
    (f k).gapFront models R (gapLift L (F.x k)) (F.speed k)
  family i := (f (F.labels.equivFin.symm i)).gapFamily

def gapLabels (models : LineFans L) (R : ℝ) (F : Scene ℕ) (f : Data) :
    GapRow F f (gapRow models R F f) where
  label := F.labels.equivFin.symm
  site i := AddCircle.coe_equivIco (p := (1:ℝ)) (a := start L)
    (y := (F.x (F.labels.equivFin.symm i) : Circle))
  speed _ := rfl
  left _ := rfl
  right _ := rfl

theorem gapRow_lifts (models : LineFans L) (R : ℝ) (F : Scene ℕ) (f : Data)
    (i : Fin (gapRow models R F f).m) :
    ((gapRow models R F f).front i).x ∈ Ico (start L) (start L + 1) :=
  (AddCircle.equivIco (1 : ℝ) (start L) (F.x (F.labels.equivFin.symm i) : Circle)).property

theorem Cyclic.ordinary (h : Cyclic F v p f)
    (d : InjOn (fun k => F.site k 0) (F.labels : Set ℕ))
    (models : LineFans L) (R : ℝ) (a : State) :
    Ordinary (gapRow models R F f) (gapFlow F f a) :=
  (gapLabels models R F f).ordinary h d a

/-- The geometric information of an ordinary slice. The values of the
profile and its affine continuation are fixed by the scene and entries. -/
structure GapTrace (F : Scene ℕ) (f : Data) (a : State) (q : Row) : Prop where
  ordinary : Ordinary q (gapFlow F f a)
  distinct : Function.Injective (fun i => ((q.front i).x : Circle))
  gaps : InGaps q 0 (gapProfile F f a)
  periodic : Function.Periodic (gapProfile F f a) 1
  sides : ∀ i ∈ F.labels, ∀ y, Int.fract y = F.site i 0 →
    Function.leftLim (gapProfile F f a) y = (f i).left ∧
    gapProfile F f a y = (f i).right ∧
    Function.rightLim (gapProfile F f a) y = (f i).right
  trace : ∀ (g : State → ℝ) y, y ∈ Icc (0 : ℝ) 1 →
    g (gapProfile F f a y) = g (gapProfile F f a 0) + EntropyStep.Jump.trace (q.jumps g) y
  seam : ∀ g : State → ℝ, EntropyStep.Jump.trace (q.jumps g) 1 = 0

/-- Construct the entire readout from one ordered, closed word. The
state at the cut also specifies the profile of the empty word. -/
theorem Order.gapTrace (ord : Order F v p x l) (path : Chain f a l a)
    (d : InjOn (fun k => F.site k 0) (F.labels : Set ℕ))
    (models : LineFans L) (R : ℝ) :
    GapTrace F f a (gapRow models R F f) := by
  have h : Cyclic F v p f := ⟨x,l,a,ord,path⟩
  let r := gapLabels models R F f
  exact ⟨r.ordinary h d a, r.distinct d, r.gaps h d a, r.periodic h d a,
    fun _ hi _ hy => r.sides h d (gapRow_lifts models R F f) a hi hy,
    r.trace h d a, r.trace_one h d⟩

/-- At a positive time in a clear flight even launch ties have separated. -/
theorem Order.ordinary_clear {w : Speed} {r : Finset ℕ} {δ s : ℝ}
    (ord : Order F v ∅ x l) (path : Chain f a l a)
    (adj : (F.withSpeeds v).Adjustment r δ w)
    (hs : 0 < s) (clear : (F.withSpeeds w).Clear s)
    (models : LineFans L) (R : ℝ) :
    Ordinary (gapRow models R ((F.withSpeeds w).move s) f)
      (fun b => gapFlow (F.withSpeeds w) f a (s+b)) := by
  have cyc : Cyclic ((F.withSpeeds w).move s) v ∅ f :=
    ⟨_, l, a, ord.fly_clear adj hs.le clear, path⟩
  rw [gapFlow_add]
  refine cyc.ordinary ?_ models R a
  intro i hi j hj eq
  simp only [Scene.move_site_zero] at eq
  exact (ord.clear_strict adj hs clear).2 hi hj eq

/-- Rebase at any observation strictly between launch and the first hit. -/
theorem Order.ordinary_open {w : Speed} {r : Finset ℕ} {δ t s : ℝ}
    (ord : Order F v ∅ x l) (path : Chain f a l a)
    (adj : (F.withSpeeds v).Adjustment r δ w)
    (first : (F.withSpeeds w).First t) (hs : s ∈ Ioo 0 t)
    (models : LineFans L) (R : ℝ) :
    Ordinary (gapRow models R ((F.withSpeeds w).move s) f)
      (fun b => gapFlow (F.withSpeeds w) f a (s+b)) :=
  ord.ordinary_clear path adj hs.1
    (fun u hu => first.before u ⟨hu.1, hu.2.trans_lt hs.2⟩) models R

theorem GapRow.sum {q : Row} (r : GapRow F f q) (g : ℕ → ℝ) :
    ∑ i, g (r.label i) = ∑ k ∈ F.labels, g k :=
  (r.label.sum_comp fun k => g k).trans (F.labels.sum_coe_sort g)

/-- The trace can equivalently be read in the scene's own sparse labels. -/
theorem GapRow.trace_sum {q : Row} (r : GapRow F f q) (g : State → ℝ) (y : ℝ) :
    EntropyStep.Jump.trace (q.jumps g) y =
      ∑ k ∈ F.labels, if periodLift (F.x k : Circle) ≤ y
        then g (f k).right - g (f k).left else 0 := by
  simp only [EntropyStep.Jump.trace, Row.jumps, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    r.site, r.left, r.right]
  exact r.sum fun k => if periodLift (F.x k : Circle) ≤ y
    then g (f k).right - g (f k).left else 0

/-- All geometric fields of RowData are provided by the construction.
The speed and counting assumptions here are independent of the profile. -/
theorem StateRow.gapData {run : OneStep.Run} {t : ℝ} {Ω : Set State}
    (h : StateRow G base c ε F p f) (d : InjOn (fun k => F.site k 0) (F.labels : Set ℕ))
    (models : LineFans L) (R : ℝ) (inside : Inside Ω F f)
    (fit : ∀ k ∈ F.labels, (f k).Fits G c (F.speed k))
    (small : ∀ k ∈ F.labels, |F.speed k - nominal G c f k| ≤ ε)
    (profile : run.profile t = gapProfile F f a)
    (sound : ∑ i, ((gapRow models R F f).front i).sound = run.sound t)
    (contacts : ∑ i, contact ((gapRow models R F f).front i) = run.contacts t)
    (extra : ∑ i, ((gapRow models R F f).front i).extra ≤ ε) :
    FanReadout.RowData models Ω R c ε run t (gapRow models R F f) := by
  refine ⟨?_, ?_, gapRow_lifts models R F f, sound, contacts, extra, ?_⟩
  · intro i
    let k := F.labels.equivFin.symm i
    exact (f k).gapSource models R (gapLift L (F.x k)) (F.speed k)
      (h.legal _ k.property) (fit _ k.property) (small _ k.property)
  · exact fun i => inside _ (F.labels.equivFin.symm i).property
  · rw [profile]
    exact (gapLabels models R F f).trace h.cyclic d a

end Cycle
end PeriodicEuler
end
end
