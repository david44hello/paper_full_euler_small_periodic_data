-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SourceSplit
public import PeriodicEuler.PeriodicLift
public import PeriodicEuler.InitialBoundary

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace PeriodicEuler
namespace Compete

open Backward (Cut Inside Slab Lifted elapsed)
open AssignedStrips (lo hi)
open AssignedStrips renaming shift → moveCut
open PeriodicLift (walk split)
open InitialBoundary (orient)
open StripCharges (Occurrences)
open UnitInteractions (mass front)
open PrefixLink.CrossingGeometry (Diagram)
open SourceSplit (ExitTrace PointTrace large)

set_option autoImplicit false

/-! Section 4, ends (b) and (c). Work in the coordinates of the incoming
family, so that increasing physical time moves a front to the right.
The two cuts at a point are in the opposite order to the two exclusions
at the ends of an open passage. -/

section Speed
open Filter Set Backward

private theorem descent {y : ℝ → ℝ} (hc : Continuous y) {a b : ℝ} (hab : a < b)
    (hd : ∀ᶠ t in cofinite, t ∈ Set.Ioo a b → ∃ v < 0, HasDerivAt y v t) :
    y b < y a := by
  suffices aux : ∀ S : Set ℝ, S.Finite → ∀ l r : ℝ, l < r →
      (∀ t ∈ Set.Ioo l r, t ∉ S → ∃ v < 0, HasDerivAt y v t) → y r < y l by
    exact aux _ (show {t | ¬(t ∈ Set.Ioo a b → ∃ v < 0, HasDerivAt y v t)}.Finite
      from hd) a b hab (fun _ ht he => not_not.mp he ht)
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro l r h he
    have diff : DifferentiableOn ℝ y (Set.Ioo l r) :=
      fun t ht => (he t ht (by simp)).choose_spec.2.differentiableAt.differentiableWithinAt
    obtain ⟨t, ht, eq⟩ := exists_deriv_eq_slope y h hc.continuousOn diff
    obtain ⟨v, hv, hy⟩ := he t ht (by simp)
    rw [hy.deriv] at eq
    rw [eq, div_lt_iff₀ (sub_pos.mpr h), zero_mul, sub_neg] at hv
    exact hv
  | @insert u S _ _ ih =>
    intro l r h he
    by_cases hu : u ∈ Set.Ioo l r
    · exact (ih u r hu.2 (fun t ht hn => he t ⟨hu.1.trans ht.1,ht.2⟩
        (by simp [ht.1.ne', hn]))).trans
        (ih l u hu.1 (fun t ht hn => he t ⟨ht.1,ht.2.trans hu.2⟩ (by simp [ht.2.ne, hn])))
    apply ih l r h
    intro t ht hn
    exact he t ht (by simp [hn, show t ≠ u from fun e => hu (e ▸ ht)])

/-- Positivity is checked on free cells and rarefaction segments only. -/
def Forward (d : Slab) : Prop :=
  0 < d.c ∧ ∀ f ∈ d.fs, 0 < f.right ∧ (f.kind = .rare → 0 < f.v)

theorem Forward.left {d : Slab} (h : Forward d) (p : Cut) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 d.T) : (d.back p t).x < p.x := by
  have speed (s x : ℝ) : 0 < Backward.sound d.c d.fs s x := by
    suffices aux : ∀ fs : List Front, (∀ g ∈ fs, 0 < g.right) → 0 < Backward.sound d.c fs s x from
      aux _ (fun g hg => (h.2 g hg).1)
    intro fs
    induction fs with
    | nil => exact fun _ => h.1
    | cons f fs ih =>
      intro hf
      rw [Backward.sound]
      split
      · exact ih (fun g hg => hf _ (List.mem_cons_of_mem _ hg))
      exact hf f (by simp)
  change trace d.c d.fs p t < p.x
  rw [← d.diagram.terminal p]
  apply descent (trace_lip _ _ _).continuous ht.1
  filter_upwards [d.diagram.regular p] with u hu
  intro hs
  rcases hu ⟨hs.1, hs.2.trans_le ht.2⟩ with ⟨_, a, ha⟩ | ⟨g, hg, hk, he⟩
  · exact ⟨_, neg_neg_of_pos (speed _ _), ha.hasDerivAt_iff.mpr (line_deriv _ _ _)⟩
  · exact ⟨_, neg_neg_of_pos ((h.2 g hg).2 hk), he.hasDerivAt_iff.mpr (line_deriv _ _ _)⟩

private theorem walk_bounds {ds : List Slab} {L U M : ℝ} (hm : 0 ≤ M)
    (hw : ∀ d ∈ ds, Backward.Window d L U M ∧ Forward d)
    (p : Cut) (t : ℝ) :
    p.x - M * elapsed ds ≤ (walk ds p t).x ∧ (walk ds p t).x ≤ p.x ∧
    (0 < t → 0 < elapsed ds → (walk ds p t).x < p.x) := by
  induction ds generalizing p t with
  | nil => simp [walk, elapsed]
  | cons d ds ih =>
    obtain ⟨win, pos⟩ := hw d (by simp)
    have hn := mul_nonneg hm (elapsed_nonneg ds)
    have ht := mul_nonneg hm d.duration.le
    rw [walk, elapsed, mul_add]
    split
    · rename_i h
      exact ⟨by linarith only [hn,ht], le_rfl, fun ht' => (ht'.not_ge h).elim⟩
    rename_i h
    have hp := lt_of_not_ge h
    split
    · rename_i hlt
      have le := (abs_le.mp (d.diagram.travel win.speed p ⟨hp.le,hlt.le⟩)).1
      have lt := pos.left p ⟨hp,hlt.le⟩
      refine ⟨?_, lt.le, fun _ _ => lt⟩
      change _ ≤ trace d.c d.fs p t
      linarith only [le, hn, mul_le_mul_of_nonneg_left hlt.le hm]
    have le := (abs_le.mp (d.diagram.travel win.speed p (Set.right_mem_Icc.mpr d.duration.le))).1
    change _ ≤ (d.exit p).x - p.x at le
    obtain ⟨hb,hu,_⟩ := ih (fun g hg => hw g (List.mem_cons_of_mem _ hg)) (d.exit p) (t-d.T)
    have lt := hu.trans_lt (pos.left p (Set.right_mem_Ioc.mpr d.duration))
    exact ⟨by linarith only [le,hb], lt.le, fun _ _ => lt⟩

end Speed

/-- Refine at the finite set of terminal times. Earlier slabs are literally
the same suffix. This condition involves no comparison of strips. -/
structure Mesh where
  node : Set ℝ
  ds : ℝ → List Slab
  L : ℝ
  U : ℝ
  M : ℝ
  nonneg : 0 ≤ M
  lift : ∀ b ∈ node, Lifted (ds b) (lo 0) L U M
  forward : ∀ b ∈ node, ∀ d ∈ ds b, Forward d
  short : ∀ b ∈ node, M * elapsed (ds b) < 1 / 2
  suffix : ∀ a ∈ node, ∀ b ∈ node, a < b →
    ∃ pre, ds b = pre ++ ds a ∧ elapsed pre = b - a

namespace Mesh

variable {m : Mesh} {a b t : ℝ} {p q : Cut}

def back (m : Mesh) (b t : ℝ) (p : Cut) := split (m.ds b) (b-t) p

theorem bounds (hb : b ∈ m.node) (hp : p.x ∈ Set.Ico (0:ℝ) 1) (t : ℝ) :
    p.x - 1 / 2 < (m.back b t p).x ∧ (m.back b t p).x ≤ p.x ∧
    (t < b → 0 < elapsed (m.ds b) → (m.back b t p).x < p.x) := by
  rw [back, PeriodicLift.split_unit _ _ hp]
  obtain ⟨h,v,u⟩ := walk_bounds m.nonneg (fun d hd =>
    ⟨(m.lift b hb).windows d hd,m.forward b hb d hd⟩) p (b-t)
  exact ⟨(sub_lt_sub_left (m.short b hb) _).trans_le h,v,fun ht => u (sub_pos.mpr ht)⟩

/-- A later terminal at the same contact is strictly behind on reaching
the earlier terminal time. Split order then propagates even through ties. -/
theorem behind (ha : a ∈ m.node) (hb : b ∈ m.node) (ht : t ≤ a)
    (hp : p.x ∈ Set.Ico (0:ℝ) 1) (eq : p.x = q.x)
    (order : a < b ∨ a = b ∧ p.Before q) :
    (m.back b t p).Before (m.back a t q) := by
  rcases order with h | ⟨rfl,h⟩
  · obtain ⟨pre,run,len⟩ := m.suffix a ha b hb h
    have pos : 0 < elapsed (m.ds b) := by
      rw [run, PeriodicLift.elapsed_append,len]
      exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (Backward.elapsed_nonneg _)
    have lt := ((bounds hb hp a).2.2 h pos).trans_eq eq
    have hq : q.x ∈ Set.Ico (0:ℝ) 1 := eq ▸ hp
    rw [back, PeriodicLift.split_unit _ _ hp,run,← len, PeriodicLift.walk_break] at lt
    rw [back,back,PeriodicLift.split_unit _ _ hp,PeriodicLift.split_unit _ _ hq,run,
      show b-t = elapsed pre + (a-t) by rw [len]; ring,
      PeriodicLift.walk_append _ _ _ (sub_nonneg.mpr ht)]
    exact PeriodicLift.walk_order _ _ ⟨lt.le,fun e => (lt.ne e).elim⟩
  exact PeriodicLift.before (m.lift _ ha) _ h

end Mesh

/-- The site is a representative in physical coordinates. The orientation
is specified separately to use the same end in either diagram. -/
@[ext] structure End where
  site : ℝ
  a : ℝ
  b : ℝ

namespace End

variable {m : Mesh} {E F : End} {s t : ℝ} {f : Bool}

def point (z b : ℝ) : End := ⟨z,b,b⟩

def center (E : End) (f : Bool) := Int.fract (orient f E.site)

theorem unit (E : End) (f : Bool) : E.center f ∈ Set.Ico (0:ℝ) 1 :=
  ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

def leftTip (E : End) (f : Bool) : Cut := ⟨E.center f,E.a ≠ E.b⟩
def rightTip (E : End) (f : Bool) : Cut := ⟨E.center f,E.a = E.b⟩

def left (E : End) (m : Mesh) (f : Bool) (t : ℝ) :=
  m.back E.b t (E.leftTip f)

/-- After the earlier cut reaches the contact, count incoming fronts
at the wall. The outgoing ones are handled separately at the vertex. -/
def right (E : End) (m : Mesh) (f : Bool) (t : ℝ) :=
  if t ≤ E.a then m.back E.a t (E.rightTip f) else hi (E.center f)

def Mem (E : End) (m : Mesh) (f : Bool) (t z : ℝ) :=
  ∃ k : ℤ, Inside (E.left m f t) (E.right m f t) (Int.fract (orient f z) + k)

/-- In the reflected coordinates the physical translate k becomes -k. -/
theorem mem_iff (E : End) (m : Mesh) (f : Bool) (t z : ℝ) :
    E.Mem m f t z ↔ ∃ k : ℤ, Inside (E.left m f t) (E.right m f t) (orient f (z + k)) := by
  have eq (k : ℤ) : orient f (z + k) =
      Int.fract (orient f z) + ↑(⌊orient f z⌋ + (if f then k else -k)) := by
    cases f <;> simp only [orient, Bool.false_eq_true, ↓reduceIte, Int.fract, Int.cast_add, Int.cast_neg] <;> ring
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨if f then k - ⌊orient f z⌋ else -(k - ⌊orient f z⌋), ?_⟩
    rw [eq]
    cases f <;> simpa using hk
  · rintro ⟨k,hk⟩
    rw [eq] at hk
    exact ⟨_,hk⟩

structure Good (E : End) (m : Mesh) (s : ℝ) : Prop where
  start : s ≤ E.a
  order : E.a ≤ E.b
  first : E.a ∈ m.node
  last : E.b ∈ m.node
  length : elapsed (m.ds E.b) = E.b - s

theorem Good.cone (h : E.Good m s) (f : Bool) (t : ℝ) :
    E.center f - 1 / 2 < (E.left m f t).x ∧ (E.right m f t).x ≤ E.center f := by
  refine ⟨(Mesh.bounds h.last (p := E.leftTip f) (E.unit f) t).1, ?_⟩
  rw [right]
  split
  · exact (Mesh.bounds h.first (p := E.rightTip f) (E.unit f) t).2.1
  exact le_rfl

/-- The same contact copy is the only possible one. -/
theorem Good.at_site (h : E.Good m s) (f : Bool) (t : ℝ) :
    E.Mem m f t E.site ↔ Inside (E.left m f t) (E.right m f t) (E.center f) := by
  constructor
  · rintro ⟨k,hk⟩
    have hl := (h.cone f t).1.trans_le (Cut.le_of_not_passed hk.1)
    have hr := (Cut.le_of_passed hk.2).trans (h.cone f t).2
    change E.center f - 1 / 2 < E.center f + k at hl
    change E.center f + k ≤ E.center f at hr
    have h₁ : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith only [hl])
    have h₂ : k ≤ 0 := by exact_mod_cast (show (k:ℝ) ≤ 0 by linarith only [hr])
    simpa [show k = 0 by omega, center] using hk
  · exact fun ht => ⟨0,by simpa [center] using ht⟩

theorem Good.point_mem (h : E.Good m s) (f : Bool) (eq : E.a = E.b) :
    E.Mem m f E.b E.site := by
  rw [h.at_site]
  simpa [left,right,Mesh.back,eq,PeriodicLift.split_terminal,leftTip,rightTip,lo,hi]
    using AssignedStrips.inside_point (E.center f)

/-- No endpoint arrival belongs to an interval, including at a tie.
Strict backward propagation includes every interior arrival. -/
theorem Good.passage_mem (h : E.Good m s) (f : Bool) (pos : E.a < E.b)
    (hs : s ≤ t) (ht : t ≤ E.b) :
    E.Mem m f t E.site ↔ E.a < t ∧ t < E.b := by
  rw [h.at_site]
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · by_contra! early
      rw [right,ite_eq_left early] at hr
      have bound := (Mesh.bounds h.first (p := E.rightTip f) (E.unit f) t).2
      rcases early.eq_or_lt with rfl | lt
      · simp [Mesh.back,PeriodicLift.split_terminal,rightTip,Cut.passed,pos.ne] at hr
      obtain ⟨pre,eq,len⟩ := m.suffix E.a h.first E.b h.last pos
      have duration : 0 < elapsed (m.ds E.a) := by
        have hlen := h.length
        rw [eq, PeriodicLift.elapsed_append,len] at hlen
        linarith only [hlen,hs,lt]
      exact (bound.2 lt duration).not_ge (Cut.le_of_passed hr)
    · exact ht.lt_of_ne fun eq => hl (by
        simp [left,Mesh.back,eq,PeriodicLift.split_terminal,leftTip,Cut.passed,pos.ne])
  · rintro ⟨ha,hb⟩
    have len : 0 < elapsed (m.ds E.b) := by
      rw [h.length]
      exact sub_pos.mpr (h.start.trans_lt pos)
    have lt := (Mesh.bounds h.last (p := E.leftTip f) (E.unit f) t).2.2 hb len
    refine ⟨fun hc => lt.not_ge (Cut.le_of_passed hc), ?_⟩
    rw [right,ite_eq_right ha.not_ge]
    exact (AssignedStrips.inside_point _).2

theorem Good.ordered (h : E.Good m s) (f : Bool) (t : ℝ) :
    (E.left m f t).Before (E.right m f t) := by
  rw [right]
  split
  · rename_i ha
    exact Mesh.behind h.first h.last ha (E.unit f) rfl
      (h.order.lt_or_eq.imp_right fun eq => ⟨eq, le_rfl, fun _ _ => eq⟩)
  exact ⟨(Mesh.bounds h.last (p := E.leftTip f) (E.unit f) t).2.1,fun _ _ => trivial⟩

/-- Comparison of split cuts gives disjoint open interiors and forbids
a shared boundary front. The indices range over the whole cover. -/
def Apart (m : Mesh) (f : Bool) (E F : End) (k l : ℤ) : Prop :=
  ∀ t, t ≤ E.b → t ≤ F.b →
    (moveCut (E.right m f t) k).Before (moveCut (F.left m f t) l) ∨
    (moveCut (F.right m f t) l).Before (moveCut (E.left m f t) k)

theorem Apart.exclude {k l : ℤ} (h : Apart m f E F k l) (ht : t ≤ E.b) (hu : t ≤ F.b)
    {x : ℝ} (he : Inside (moveCut (E.left m f t) k) (moveCut (E.right m f t) k) x)
    (hf : Inside (moveCut (F.left m f t) l) (moveCut (F.right m f t) l) x) : False :=
  (h t ht hu).elim (fun u => AssignedStrips.separate u he hf)
    (fun u => AssignedStrips.separate u hf he)

def Earlier (E F : End) :=
  E.b < F.a ∨ E.b = F.a ∧ E.a < E.b ∧ F.a < F.b

theorem Earlier.behind (h : E.Earlier F) (he : E.Good m s) (hf : F.Good m s)
    (site : E.site = F.site) (f : Bool) (ht : t ≤ E.b) :
    (F.right m f t).Before (E.left m f t) := by
  have le : E.b ≤ F.a := h.elim LT.lt.le fun e => e.1.le
  rw [right,ite_eq_left (ht.trans le)]
  have eq : (F.rightTip f).x = (E.leftTip f).x := by simp [rightTip,leftTip,center,site]
  apply Mesh.behind he.last hf.first ht (F.unit f) eq
  rcases h with ht' | ⟨e,he',_⟩
  · exact .inl ht'
  exact .inr ⟨e,eq.le,fun _ _ => he'.ne⟩

theorem Good.translate (he : E.Good m s) (hf : F.Good m s)
    (site : E.site = F.site) (f : Bool) {k l : ℤ} (hk : k < l) (t : ℝ) :
    (moveCut (E.right m f t) k).Before (moveCut (F.left m f t) l) := by
  have gap : (k:ℝ) + 1 ≤ l := by exact_mod_cast Int.add_one_le_of_lt hk
  have eq : E.center f = F.center f := by rw [center,center,site]
  have lt : (moveCut (E.right m f t) k).x < (moveCut (F.left m f t) l).x := by
    simp only [moveCut]
    linarith only [gap,eq,(he.cone f t).2,(hf.cone f t).1]
  exact ⟨lt.le,fun e => (lt.ne e).elim⟩

theorem Good.apart (he : E.Good m s) (hf : F.Good m s)
    (site : E.site = F.site) (f : Bool) (k l : ℤ)
    (time : k = l → E.Earlier F ∨ F.Earlier E) :
    Apart m f E F k l := by
  intro t ht hu
  rcases lt_trichotomy k l with lt | eq | gt
  · exact .inl (he.translate hf site f lt t)
  · rcases time eq with h | h
    · exact .inr (AssignedStrips.shift_before (h.behind he hf site f ht) eq.ge)
    exact .inl (AssignedStrips.shift_before (h.behind hf he site.symm f hu) eq.le)
  exact .inr (hf.translate he site.symm f gt t)

end End

variable {ι ℓ : Type*} {w : SourceSplit.Window ι ℓ} {u : Dense.Run ι}
  {J : Finset ι} {j : ι} {f : Bool} {i x : ℕ}

/-- One event list for both coordinate systems. Occurrence numbers need
only be unique within their family. Use the upper observation of each
lifetime, clipped at the end of the strip. The samples are physical
(time, position) pairs, with positions taken modulo one. -/
structure Scene (w : SourceSplit.Window ι ℓ) where
  s : ℝ
  D : Diagram
  layout : D.Layout w.n
  time : ∀ x < w.n, w.r.time x = s + D.time (x+1)
  event : ∀ x < w.n, w.event x = D.event x
  primary : ∀ x < w.n, w.family x = D.primaryFast x
  book : Bool → StripIncidence.Record D w.n
  direction : ∀ f, (book f).family = StripSampling.family f
  mesh : Bool → Mesh
  tag : ι → Bool
  shape : ι → End
  top : Bool → ℕ → ℝ
  position : Bool → ℕ → ℝ → ℝ
  arrives : ∀ f, ∀ x < w.n, ∀ g ∈ (book f).occ.incoming x,
    top f g = w.r.time x ∧ position f g (w.r.time x) = Int.fract (D.site x)
  departs : ∀ f, ∀ x < w.n, ∀ g ∈ (book f).occ.outgoing x,
    w.r.time x < top f g ∧ ∀ t ∈ Set.Ioc (w.r.time x) (top f g), ∃ k : ℤ,
      let δ := Int.fract (orient f (position f g t)) + k -
        Int.fract (orient f (Int.fract (D.site x)))
      0 < δ ∧ δ ≤ (mesh f).M * (t - w.r.time x)
  contact : ℓ → ℝ
  hit : ∀ l ∈ w.contacts, ∀ x ∈ w.hits l, Int.fract (D.site x) = contact l ∧
    (w.event x).y = 0 ∧ (w.event x).z = 0

namespace Scene

variable (d : Scene w)

abbrev occ (f : Bool) := (d.book f).occ
def run (f : Bool) : Charge.Run := ⟨(d.book f).vertex, w.r.time⟩
def site (x : ℕ) := Int.fract (d.D.site x)

/-- Clip a single physical occurrence at the terminal section. Its
observed position is shared by all labels ending at the same time. -/
def sample (j : ι) (g : ℕ) :=
  let f := d.tag j
  let t := min (d.shape j).b (d.top f g)
  (t,d.position f g t)

def keep (j : ι) (f : Bool) (g : ℕ) :=
  (d.shape j).Mem (d.mesh f) f (d.sample j g).1 (d.sample j g).2

/-- The vertical end is open. At a vertex on it even a newborn fan
lies outside the strip. -/
def wall (j : ι) (x : ℕ) :=
  (d.shape j).a < w.r.time x ∧ w.r.time x < (d.shape j).b ∧ d.site x = (d.shape j).site

/-- The only side assignment needed is the through rule away from
the contact end. Births use the individual samples of the fan.
The exclusion of outgoing fronts is derived below, including for newborn fronts. -/
structure Local (j : ι) (f : Bool) : Prop where
  family : d.tag j = f
  good : (d.shape j).Good (d.mesh f) d.s
  same : ∀ x < w.n, w.r.time x < (d.shape j).b →
    (w.r.time x < (d.shape j).a ∨ d.site x ≠ (d.shape j).site) →
    ((d.occ f).incoming x).Nonempty →
    ∀ g ∈ (d.occ f).outgoing x,
      d.keep j f g ↔ (d.shape j).Mem (d.mesh f) f (w.r.time x) (d.site x)

/-- Select the actual integer copy. The packet label uses the incident
site, while a birth label uses a sample of its outgoing segment. -/
def atLabel (j : ι) (x : ℕ) : Charge.Label → ℝ × ℝ
  | none => (w.r.time x,d.site x)
  | some g => d.sample j g

def copy (j : ι) (f : Bool) (x : ℕ) (a : Charge.Label) (k : ℤ) :=
  let z := d.atLabel j x a
  Inside ((d.shape j).left (d.mesh f) f z.1) ((d.shape j).right (d.mesh f) f z.1)
    (Int.fract (orient f z.2) + k)

def strip (j : ι) (f : Bool) : Charge.Strip (d.run f) where
  start := d.s
  stop := (d.shape j).b
  translate x a :=
    if d.wall j x then none else if h : ∃ k, d.copy j f x a k then some h.choose else none

def last (j : ι) (f : Bool) := (d.strip j f).index w.n (d.shape j).b
def roster (j : ι) (f : Bool) (i : ℕ) :=
  (d.occ f).roster (d.keep j f) (min i (d.last j f))

theorem start (hx : x < w.n) : d.s ≤ w.r.time x := by
  rw [d.time x hx]
  exact le_add_of_nonneg_right (d.layout.zero ▸ d.layout.time_le (Nat.zero_le _) hx)

theorem ordered : MonotoneOn (d.run f).time (Set.Iio w.n) := by
  intro i hi x hx hix
  change w.r.time i ≤ w.r.time x
  rw [d.time i hi, d.time x hx]
  exact add_le_add le_rfl (d.layout.time_le (Nat.succ_le_succ hix) hx)

theorem before (hx : x < w.n) :
    x < d.last j f ↔ w.r.time x < (d.shape j).b := by
  rw [last,(d.strip j f).before_index d.ordered hx]
  exact ⟨And.right,fun h => ⟨h.le,h⟩⟩

theorem cut (hx : x < w.n) (ht : w.r.time x < (d.shape j).b) (hw : ¬d.wall j x)
    (a : Charge.Label) :
    a ∈ (d.strip j f).cut x ↔ a ∈ ((d.run f).vertex x).labels ∧
      (d.shape j).Mem (d.mesh f) f (d.atLabel j x a).1 (d.atLabel j x a).2 := by
  have hs := d.start hx
  rw [Charge.Strip.cut,mem_filter]
  change _ ∧ d.s ≤ w.r.time x ∧ w.r.time x < (d.shape j).b ∧ _ ↔
    _ ∧ ∃ k, d.copy j f x a k
  by_cases h : ∃ k, d.copy j f x a k <;> simp [strip,run,hs,ht,hw,h]

theorem empty {j : ι} (f : Bool) (h : d.wall j x ∨ (d.shape j).b ≤ w.r.time x) :
    (d.strip j f).cut x = ∅ := by
  rcases h with h | h
  · simp [Charge.Strip.cut,strip,h]
  simp [Charge.Strip.cut,strip,run,h.not_gt]

variable {d}

/-- Test a single observation against two arbitrary split points.
In particular we can distinguish lo and hi at the same terminal site. -/
def Between (ds : List Slab) (p q : Cut) (A : PeriodicLift.Anchor) : Prop :=
  ∃ k : ℤ, Inside (split ds A.time p) (split ds A.time q) (A.pos + k)

private theorem shift_test (ds : List Slab) (p q : Cut) (t y : ℝ) (k : ℤ) :
    Inside (split ds t p) (split ds t q) (y + k) ↔
    Inside (split ds t (moveCut p (-k))) (split ds t (moveCut q (-k))) y := by
  simpa [moveCut] using
    PeriodicLift.strip_shift ds t (moveCut p (-k)) (moveCut q (-k)) y k

theorem linked {ds : List Slab} {L U M : ℝ} (hm : Lifted ds (lo 0) L U M)
    {A B : PeriodicLift.Anchor} (link : PeriodicLift.Link ds A B) (p q : Cut) :
    Between ds p q A ↔ Between ds p q B := by
  induction link with
  | refl => rfl
  | copy A k =>
    constructor
    · rintro ⟨l,h⟩
      refine ⟨l-k,?_⟩
      simp only [PeriodicLift.Anchor.add,Int.cast_sub]
      rw [show A.pos + k + ((l:ℝ)-k) = A.pos + l by ring]
      exact h
    · rintro ⟨l,h⟩
      exact ⟨k+l, by simpa only [PeriodicLift.Anchor.add,Int.cast_add,add_assoc] using h⟩
  | interior run mem wave time =>
    subst ds
    refine exists_congr fun k => ?_
    rw [shift_test,shift_test]
    exact PeriodicLift.strip_interior hm mem wave time _ _
  | join run rule arr out =>
    subst ds
    refine exists_congr fun k => ?_
    rw [shift_test,shift_test]
    exact PeriodicLift.strip_through hm rule arr out _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

def anchor (f : Bool) (b : ℝ) (z : ℝ × ℝ) : PeriodicLift.Anchor :=
  ⟨b-z.1,Int.fract (orient f z.2)⟩

theorem point_test {E : End} (pt : E.a = E.b) (m : Mesh) (f : Bool) (z : ℝ × ℝ)
    (ht : z.1 ≤ E.b) :
    E.Mem m f z.1 z.2 ↔ Between (m.ds E.b) (E.leftTip f) (E.rightTip f) (anchor f E.b z) := by
  rw [End.Mem,End.left,End.right,pt,ite_eq_left ht]
  rfl

/-- For point strips the local through rule follows just from occurrence
links in the terminal diagram, with arbitrary changes of integer copy. -/
theorem Local.point_of_links (family : d.tag j = f) (good : (d.shape j).Good (d.mesh f) d.s)
    (pt : (d.shape j).a = (d.shape j).b)
    (links : ∀ x < w.n, w.r.time x < (d.shape j).b →
      ((d.occ f).incoming x).Nonempty → ∀ g ∈ (d.occ f).outgoing x,
      PeriodicLift.Link ((d.mesh f).ds (d.shape j).b)
        (anchor f (d.shape j).b (d.sample j g))
        (anchor f (d.shape j).b (w.r.time x,d.site x))) :
    d.Local j f := by
  refine ⟨family,good,?_⟩
  intro x hx ht _ incoming g hg
  have hs : (d.sample j g).1 ≤ (d.shape j).b := min_le_left _ _
  exact (point_test pt _ _ _ hs).trans
    ((linked ((d.mesh f).lift _ good.last) (links x hx ht incoming g hg) _ _).trans
      (point_test pt _ _ (w.r.time x,d.site x) ht.le).symm)

theorem Local.arrival (h : d.Local j f) (x : ℕ) (hx : x < w.n)
    (ht : w.r.time x ≤ (d.shape j).b) (g : ℕ) (hg : g ∈ (d.occ f).incoming x) :
    d.sample j g = (w.r.time x,d.site x) := by
  obtain ⟨endTime,pos⟩ := d.arrives f x hx g hg
  simp only [sample,h.family,endTime,min_eq_right ht,pos,site]

/-- An outgoing observation is ahead of the wall. Even its preceding
copy cannot reach the strip, since each trip is shorter than half a turn. -/
theorem Local.away (h : d.Local j f) (hx : x < w.n) (ha : (d.shape j).a ≤ w.r.time x)
    (hb : w.r.time x < (d.shape j).b) (siteEq : d.site x = (d.shape j).site)
    (g : ℕ) (hg : g ∈ (d.occ f).outgoing x) : ¬d.keep j f g := by
  let t := min (d.shape j).b (d.top f g)
  obtain ⟨later,move⟩ := d.departs f x hx g hg
  obtain ⟨k,hk⟩ := move t ⟨lt_min hb later,min_le_right _ _⟩
  let y := Int.fract (orient f (d.position f g t))
  let z := (d.shape j).center f
  have eq : Int.fract (orient f (Int.fract (d.D.site x))) = z :=
    congrArg (fun a => Int.fract (orient f a)) siteEq
  simp only [eq] at hk
  change 0 < y + k - z ∧ y + k - z ≤ (d.mesh f).M * (t - w.r.time x) at hk
  have small := (d.mesh f).short _ h.good.last
  have len := h.good.length
  have travel := mul_le_mul_of_nonneg_left
    (show t - w.r.time x ≤ elapsed ((d.mesh f).ds (d.shape j).b) from
      len.symm ▸ sub_le_sub (min_le_left _ _) (h.good.start.trans ha)) (d.mesh f).nonneg
  have near : y + k - z < 1 / 2 := hk.2.trans_lt (travel.trans_lt small)
  have loBound := (h.good.cone f t).1
  simp only [keep,sample,h.family,End.Mem]
  rintro ⟨l,inside⟩
  have lower : z - 1/2 < y + l := loBound.trans_le (Cut.le_of_not_passed inside.1)
  have upper : y + l ≤ z := (Cut.le_of_passed inside.2).trans (h.good.cone f t).2
  have lt : l < k := by exact_mod_cast (show (l:ℝ) < k by linarith only [hk.1,upper])
  have gap : (l:ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt lt
  linarith only [gap,lower,near]

/-- This includes a through vertex at the excluded beginning of Q. -/
theorem Local.through (h : d.Local j f) (x : ℕ) (hx : x < w.n)
    (ht : w.r.time x < (d.shape j).b) (hw : ¬d.wall j x)
    (arr : ((d.occ f).incoming x).Nonempty) (g : ℕ) (hg : g ∈ (d.occ f).outgoing x) :
    d.keep j f g ↔ (d.shape j).Mem (d.mesh f) f (w.r.time x) (d.site x) := by
  by_cases edge : w.r.time x < (d.shape j).a ∨ d.site x ≠ (d.shape j).site
  · exact h.same x hx ht edge arr g hg
  push Not at edge
  refine iff_of_false (h.away hx edge.1 ht edge.2 g hg) ?_
  rw [edge.2,h.good.passage_mem f (edge.1.trans_lt ht) (d.start hx) ht.le]
  exact fun he => hw ⟨he.1,ht,edge.2⟩

/-- No charge label at either end of the vertical segment. At the
lower end, use backward exclusion for a packet and forward motion for
a newborn fan. All later contact events on the segment are exits. -/
theorem Local.contact_cut (h : d.Local j f) (hx : x < w.n)
    (ha : (d.shape j).a ≤ w.r.time x) (hs : d.site x = (d.shape j).site) :
    (d.strip j f).cut x = ∅ := by
  rcases lt_or_ge (w.r.time x) (d.shape j).b with ht | ht
  · rcases ha.eq_or_lt with eq | lt
    · have hw : ¬ d.wall j x := fun e => eq.not_lt e.1
      apply eq_empty_iff_forall_notMem.mpr
      intro a mem
      obtain ⟨lab,test⟩ := (d.cut hx ht hw a).mp mem
      cases a with
      | none =>
        rw [atLabel] at test
        exact eq.not_lt ((h.good.passage_mem f (ha.trans_lt ht) (d.start hx) ht.le).mp
          (hs ▸ test)).1
      | some g =>
        have out : g ∈ (d.occ f).outgoing x := by
          rw [Charge.Vertex.labels] at lab
          split at lab
          · simpa [run,StripIncidence.Record.vertex,hx] using lab
          simp at lab
        exact h.away hx ha ht hs g out test
    exact d.empty f (.inl ⟨lt,ht,hs⟩)
  exact d.empty f (.inr ht)

theorem Local.assigned (h : d.Local j f) (hx : x < w.n)
    (ht : w.r.time x < (d.shape j).b) (hw : ¬d.wall j x) :
    (d.occ f).Assigned (d.keep j f) (d.strip j f) x := by
  let v := (d.run f).vertex x
  have empty : v.incoming = 0 ↔ ¬((d.occ f).incoming x).Nonempty := by
    simp [v,run,StripIncidence.Record.vertex,hx,occ,Finset.not_nonempty_iff_eq_empty]
  have packet : none ∈ (d.strip j f).cut x ↔
      ((d.occ f).incoming x).Nonempty ∧
      (d.shape j).Mem (d.mesh f) f (w.r.time x) (d.site x) := by
    rw [d.cut hx ht hw none]
    change none ∈ v.labels ∧ _ ↔ _
    have hp : ((d.occ f).incoming x).Nonempty ↔ v.incoming ≠ 0 := by
      rw [Ne,empty,not_not]
    by_cases he : v.incoming = 0 <;> simp [Charge.Vertex.labels,hp,he,atLabel]
  constructor
  · intro g hg
    rw [packet,keep,h.arrival x hx ht.le g hg]
    exact ⟨fun e => ⟨⟨g,hg⟩,e⟩,And.right⟩
  intro g hg
  change g ∈ v.fan at hg
  change d.keep j f g ↔ g ∈ v.selected ((d.strip j f).cut x)
  by_cases he : v.incoming = 0
  · rw [Charge.Vertex.selected,ite_eq_left he,mem_filter,d.cut hx ht hw (some g)]
    change _ ↔ g ∈ v.fan ∧ some g ∈ v.labels ∧ d.keep j f g
    simp [Charge.Vertex.labels,he,hg]
  have hp := not_not.mp (mt empty.mpr he)
  have hout : g ∈ (d.occ f).outgoing x := by
    simpa only [v,run,StripIncidence.Record.vertex,dite_eq_left hx] using hg
  rw [Charge.Vertex.selected,ite_eq_right he,h.through x hx ht hw hp g hout]
  by_cases hmem : none ∈ (d.strip j f).cut x
  · rw [ite_eq_left hmem]
    exact iff_of_true (packet.mp hmem).2 hg
  rw [ite_eq_right hmem]
  exact iff_of_false (fun he => hmem (packet.mpr ⟨hp,he⟩)) (notMem_empty _)

/-- Untouched occurrences occur with exactly the same multiplicities. -/
private theorem packets (o : Occurrences) (keep : ℕ → Prop) (s t : Finset ℕ) :
    o.packet keep s = o.packet keep (s \ t) + o.packet keep (s ∩ t) := by
  have eq : s.val = (s \ t).val + (s ∩ t).val := by
    change s.val = ((s \ t).disjUnion (s ∩ t) (disjoint_sdiff_inter s t)).val
    rw [disjUnion_eq_union, sdiff_union_inter]
  simp only [Occurrences.packet,filter_val,eq,Multiset.filter_add,Multiset.map_add]

def exited (d : Scene w) (j : ι) (f : Bool) (x : ℕ) : Multiset ℝ :=
  if d.wall j x then ((d.run f).vertex x).incoming else 0

/-- The local replacement, with no loss hidden in an inequality. -/
theorem Local.step (h : d.Local j f) (hx : x < w.n) :
    ∃ rest : Multiset ℝ,
      d.roster j f x = ((d.run f).vertex x).inputs ((d.strip j f).cut x) +
        rest + d.exited j f x ∧
      d.roster j f (x+1) = ((d.run f).vertex x).outputs ((d.strip j f).cut x) + rest := by
  by_cases ht : w.r.time x < (d.shape j).b
  · have lt := (d.before (j := j) (f := f) hx).mpr ht
    rw [roster,roster,min_eq_left lt.le,min_eq_left lt]
    have inc : (d.occ f).Incidence x ((d.run f).vertex x) := (d.book f).incidence hx
    by_cases hw : d.wall j x
    · have inside := (h.good.passage_mem f (hw.1.trans ht) (d.start hx) ht.le).mpr ⟨hw.1,ht⟩
      have arrive : ∀ g ∈ (d.occ f).incoming x, d.keep j f g := by
        intro g hg
        rw [keep,h.arrival x hx ht.le g hg]
        simpa only [hw.2.2] using inside
      have allIn : (d.occ f).packet (d.keep j f) ((d.occ f).incoming x) =
          ((d.run f).vertex x).incoming := by
        rw [Occurrences.packet,filter_eq_self.mpr arrive,inc.arrivals]
      have allOut : (d.occ f).packet (d.keep j f) ((d.occ f).outgoing x) = 0 := by
        rw [Occurrences.packet,filter_eq_empty_iff.mpr (h.away hx hw.1.le hw.2.1 hw.2.2)]
        rfl
      refine ⟨(d.occ f).packet (d.keep j f) ((d.occ f).live x ∩ (d.occ f).live (x+1)), ?_, ?_⟩
      · rw [Occurrences.roster,packets _ _ _ ((d.occ f).live (x+1)),d.empty f (.inl hw)]
        simp only [exited,hw,ite_true,Charge.Vertex.inputs,notMem_empty,ite_false,zero_add]
        rw [← allIn,add_comm]
        rfl
      · rw [Occurrences.roster,packets _ _ _ ((d.occ f).live x),d.empty f (.inl hw),inter_comm]
        simp only [Occurrences.outgoing] at allOut
        simp [allOut,Charge.Vertex.outputs,Charge.Vertex.selected]
    simpa only [exited,hw,ite_false,add_zero] using inc.replace (h.assigned hx ht hw)
  have le := le_of_not_gt (mt (d.before (j := j) (f := f) hx).mp ht)
  have hw : ¬ d.wall j x := fun he => ht he.2.1
  refine ⟨(d.occ f).roster (d.keep j f) (d.last j f), ?_⟩
  simp [roster,min_eq_right le,min_eq_right (le.trans (Nat.le_succ x)),
    d.empty f (.inr (le_of_not_gt ht)),exited,hw,Charge.Vertex.inputs,Charge.Vertex.outputs,
    Charge.Vertex.selected]

/-- Reading a label identifies its end size and its initial roster and
source exactly. No test on the total arriving strength is involved. -/
structure Reads (d : Scene w) (u : Dense.Run ι) (j : ι) (f : Bool) : Prop
    extends d.Local j f where
  size : u.d j = (d.shape j).b - (d.shape j).a
  initial : mass ((d.occ f).roster (d.keep j f) 0) = u.V j
  source : (d.strip j f).source w.n = u.S j

theorem Reads.initial_eq (h : d.Reads u j f) : mass (d.roster j f 0) = u.V j := by
  simpa [roster] using h.initial

theorem Reads.exitTrace (h : d.Reads u j f) {out : ℕ → ℝ}
    (eq : ∀ x < w.n, mass (d.exited j f x) = out x) : ExitTrace u j w.n out := by
  refine ⟨d.run f,d.strip j f,d.roster j f,h.initial_eq,h.source,?_⟩
  intro x hx
  obtain ⟨r,ha,hb⟩ := h.step hx
  exact ⟨r,d.exited j f x,eq x hx,ha,hb⟩

theorem Reads.pointTrace (h : d.Reads u j f) (pt : (d.shape j).a = (d.shape j).b)
    {g : ℕ} (live : g ∈ (d.occ f).live (min x (d.last j f)))
    (sample : d.sample j g = ((d.shape j).b,(d.shape j).site)) :
    PointTrace u j w.n x |(d.occ f).σ g| := by
  refine ⟨d.run f,d.strip j f,d.roster j f,h.initial_eq,h.source,?_,(d.occ f).σ g,?_,rfl⟩
  · intro y hy
    obtain ⟨r,ha,hb⟩ := h.step hy
    have hw : ¬d.wall j y := fun e => pt.not_lt (e.1.trans e.2.1)
    exact ⟨r,by simpa [exited,hw] using ha,hb⟩
  · have mem : d.keep j f g := by
      rw [keep,sample]
      exact h.good.point_mem f pt
    exact Multiset.mem_map.mpr ⟨g,mem_filter.mpr ⟨live,mem⟩,rfl⟩

/-- Determine the signed incoming multiset in either orientation from the
same physical vertex. The second family can have a nonempty outgoing fan
despite having no arrivals. -/
theorem inputs (d : Scene w) (hx : x < w.n) (f : Bool) :
    ((d.occ f).incoming x).val.map (d.occ f).σ =
      if w.family x = f then front (w.event x).x + front (w.event x).y
      else front (w.event x).z := by
  have lab := (d.book f).labels x hx
  change (((d.book f).live x \ (d.book f).live (x+1)).val.map (d.book f).σ) = _
  rw [(d.book f).arrives x hx,d.direction,d.primary x hx,d.event x hx]
  cases f <;> cases he : d.D.primaryFast x <;>
    simp [StripSampling.family]
  · simpa [Diagram.primary,he] using lab.xy
  · simpa [Diagram.secondary,he] using lab.z
  · simpa [Diagram.secondary,he] using lab.z
  · simpa [Diagram.primary,he] using lab.xy

variable {p : ℓ × ℕ} {l : ℓ}

def passage (d : Scene w) (p : ℓ × ℕ) (j : ι) : End :=
  ⟨d.contact p.1,w.lo p j,w.hi p j⟩

theorem contact_input (d : Scene w) (hl : l ∈ w.contacts) (hit : x ∈ w.hits l) (f : Bool) :
    ((d.run f).vertex x).incoming =
      if w.family x = f then front (w.event x).x else 0 := by
  have hx := mem_range.mp (mem_filter.mp hit).1
  obtain ⟨_,hy,hz⟩ := d.hit l hl x hit
  have inc : (d.occ f).Incidence x ((d.run f).vertex x) := (d.book f).incidence hx
  rw [← inc.arrivals, d.inputs hx, hy,hz]
  simp [front]

/-- Every vertex on the open contact segment must be listed under that
contact. This is the only converse to the location field of the scene. -/
def Listed (d : Scene w) (p : ℓ × ℕ) (j : ι) :=
  ∀ x < w.n, w.inside p j x → d.site x = d.contact p.1 → x ∈ w.hits p.1

theorem passage_exit (d : Scene w) {a : ι} {f : Bool} (hp : p ∈ w.passages)
    (eq : d.shape a = d.passage p j) (listed : d.Listed p j)
    (hx : x < w.n) :
    mass (d.exited a f x) = w.piece p (.inl f) j x := by
  have hl := (mem_product.mp hp).1
  have wall_iff : d.wall a x ↔ x ∈ w.hits p.1 ∧ w.inside p j x := by
    rw [wall,eq]
    exact ⟨fun h => ⟨listed x hx ⟨h.1,h.2.1⟩ h.2.2,h.1,h.2.1⟩,
      fun h => ⟨h.2.1,h.2.2,(d.hit _ hl x h.1).1⟩⟩
  rw [exited,wall_iff,SourceSplit.Window.piece]
  by_cases hit : x ∈ w.hits p.1
  · rw [d.contact_input hl hit]
    by_cases hi : w.inside p j x <;> by_cases hf : w.family x = f <;>
      simp [hi,hf,hit,UnitInteractions.mass_front,show mass 0 = 0 by simp [mass]]
  simp [hit,mass]

theorem passage_trace {a : ι} (h : d.Reads u a f)
    (hp : p ∈ w.passages) (pos : 0 < w.length p j)
    (eq : d.shape a = d.passage p j) (listed : d.Listed p j) :
    u.d a = w.length p j ∧
    ExitTrace u a w.n (w.piece p (.inl f) j) := by
  refine ⟨?_,h.exitTrace (fun _ hx => d.passage_exit hp eq listed hx)⟩
  have hlt : 0 < w.hi p j - w.lo p j :=
    (lt_max_iff.mp pos).resolve_right (lt_irrefl _)
  rw [h.size,eq,SourceSplit.Window.length,max_eq_left hlt.le]
  rfl

/-- A point can be taken on the incoming flight just before x. There is
no earlier group of events between the observation and x. -/
def FinalFlight (w : SourceSplit.Window ι ℓ) (x : ℕ) (b : ℝ) :=
  b ≤ w.r.time x ∧ ∀ i < x, w.r.time i < w.r.time x → w.r.time i < b

/-- Simultaneous replacements at other sites cannot have created the
observed occurrence. Thus it is already live on the frozen section. -/
theorem live_before (d : Scene w) (hx : x < w.n)
    (last : FinalFlight w x (d.shape j).b) {g : ℕ} (hg : g ∈ (d.occ f).incoming x) :
    g ∈ (d.occ f).live (min x (d.last j f)) := by
  suffices aux : ∀ i ≤ x, d.last j f ≤ i → g ∈ (d.occ f).live i by
    rcases le_total x (d.last j f) with h | h
    · rw [min_eq_left h]
      exact (mem_sdiff.mp hg).1
    rw [min_eq_right h]
    exact aux _ h le_rfl
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact fun _ => (mem_sdiff.mp hg).1
  | of_succ i hi ih =>
    intro le
    have hn := hi.trans hx
    have eq : w.r.time i = w.r.time x :=
      (show w.r.time i ≤ w.r.time x from d.ordered (f := f) hn hx hi.le).eq_or_lt.resolve_right
        (fun lt => le.not_gt ((d.before hn).mpr (last.2 i hi lt)))
    by_contra no
    have out : g ∈ (d.occ f).outgoing i :=
      mem_sdiff.mpr ⟨ih (le.trans (Nat.le_succ i)),no⟩
    have late := (d.departs f i hn g out).1
    rw [(d.arrives f x hx g hg).1,eq] at late
    exact (lt_irrefl _ late)

theorem contact_trace {a : ι} (hl : l ∈ w.contacts) (hit : x ∈ w.hits l)
    (pos : 0 < |(w.event x).x|) (h : d.Reads u a (w.family x))
    (eq : d.shape a = End.point (d.contact l) (w.r.time x)) :
    u.d a = 0 ∧ PointTrace u a w.n x |(w.event x).x| := by
  have hx := mem_range.mp (mem_filter.mp hit).1
  have inc : (d.occ (w.family x)).Incidence x ((d.run (w.family x)).vertex x) :=
    (d.book _).incidence hx
  have mem : (w.event x).x ∈ ((d.occ (w.family x)).incoming x).val.map
      (d.occ (w.family x)).σ := by
    rw [inc.arrivals, d.contact_input hl hit]
    simp [front,abs_pos.mp pos]
  obtain ⟨g,hg,hg'⟩ := Multiset.mem_map.mp mem
  have live := d.live_before (j := a) hx (by
    rw [eq]
    exact ⟨le_rfl,fun _ _ ht => ht⟩) (show g ∈ (d.occ (w.family x)).incoming x from hg)
  refine ⟨by rw [h.size,eq]; simp [End.point],?_⟩
  rw [← hg']
  apply h.pointTrace (by rw [eq]; rfl) live
  rw [h.arrival x hx (by rw [eq]; exact le_rfl) g hg,eq,site,(d.hit _ hl x hit).1]
  rfl

/-- Select an actual incoming occurrence before asking for its point
label. The maximum ranges over both primary slots and the other family. -/
theorem largest (d : Scene w) (hx : x < w.n) (pos : 0 < large (w.event x)) :
    ∃ v : Bool × ℕ, v.2 ∈ (d.occ v.1).incoming x ∧
      |(d.occ v.1).σ v.2| = large (w.event x) := by
  suffices aux : ∃ f, ∃ β ∈ ((d.occ f).incoming x).val.map (d.occ f).σ,
      |β| = large (w.event x) by
    obtain ⟨f,β,hβ,eq⟩ := aux
    obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hβ
    exact ⟨(f,g),hg,eq⟩
  have prod : SourceSplit.product (w.event x) ≠ 0 := by
    intro he
    simp [large,he] at pos
  rw [large,ite_eq_right prod] at pos ⊢
  rcases le_total (max |(w.event x).y| |(w.event x).z|) |(w.event x).x| with h|h
  · rw [max_eq_left h] at pos ⊢
    refine ⟨w.family x,(w.event x).x,?_,rfl⟩
    rw [d.inputs hx,ite_eq_left rfl]
    exact Multiset.mem_add.mpr (.inl (by simp [front,abs_pos.mp pos]))
  rw [max_eq_right h] at pos ⊢
  rcases le_total |(w.event x).z| |(w.event x).y| with h'|h'
  · rw [max_eq_left h'] at pos ⊢
    refine ⟨w.family x,(w.event x).y,?_,rfl⟩
    rw [d.inputs hx,ite_eq_left rfl]
    exact Multiset.mem_add.mpr (.inr (by simp [front,abs_pos.mp pos]))
  rw [max_eq_right h'] at pos ⊢
  refine ⟨!w.family x,(w.event x).z,?_,rfl⟩
  rw [d.inputs hx,ite_eq_right (by cases w.family x <;> decide)]
  simp [front,abs_pos.mp pos]

def winner (d : Scene w) (hx : x < w.n) (pos : 0 < large (w.event x)) :=
  (d.largest hx pos).choose

/-- Place the point on the incoming segment, possibly at its
collision. The roster at this cut is the trace before the entire
simultaneous group, so the selected name is still present there. -/
structure OnFront (d : Scene w) (u : Dense.Run ι) (a : ι) (x : ℕ) (v : Bool × ℕ) : Prop where
  read : d.Reads u a v.1
  time : FinalFlight w x (d.shape a).b
  point : (d.shape a).a = (d.shape a).b
  site : d.position v.1 v.2 (d.shape a).b = (d.shape a).site

theorem pair_trace {a : ι} (hx : x < w.n) (pos : 0 < large (w.event x))
    (h : d.OnFront u a x (d.winner hx pos)) :
    u.d a = 0 ∧ PointTrace u a w.n x (large (w.event x)) := by
  have spec : (d.winner hx pos).2 ∈ (d.occ (d.winner hx pos).1).incoming x ∧
      |(d.occ (d.winner hx pos).1).σ (d.winner hx pos).2| = large (w.event x) :=
    (d.largest hx pos).choose_spec
  refine ⟨by rw [h.read.size,h.point,sub_self], ?_⟩
  have sample : d.sample a (d.winner hx pos).2 = ((d.shape a).b,(d.shape a).site) := by
    simp only [Scene.sample,h.read.family,(d.arrives _ x hx _ spec.1).1,min_eq_left h.time.1,h.site]
  have trace := h.read.pointTrace h.point (d.live_before hx h.time spec.1) sample
  exact spec.2 ▸ trace

/-- One interpretation rule for the abstract disjointness predicate,
including each strip's own translates. There is no hereditary premise. -/
def Accepts (d : Scene w) (u : Dense.Run ι) : Prop :=
  ∀ f I, (∀ j ∈ I, d.Reads u j f) →
    (∀ i ∈ I, ∀ j ∈ I, ∀ k l : ℤ, (i,k) ≠ (j,l) →
      End.Apart (d.mesh f) f (d.shape i) (d.shape j) k l) → u.disjoint I

theorem Accepts.single (h : d.Accepts u) (read : d.Reads u j f) : u.disjoint {j} := by
  apply h f
  · simpa using read
  intro i hi y hy k l hne
  rw [mem_singleton.mp hi,mem_singleton.mp hy] at hne ⊢
  exact read.good.apart read.good rfl f k l (fun e => (hne (by rw [e])).elim)

/-- Reindex after proving separation for every distinct pair of ends.
The order witness also proves injectivity even when a strip is empty. -/
theorem Accepts.image {α : Type*} {I : Finset α} {label : α → ι}
    (h : d.Accepts u) (read : ∀ a ∈ I, d.Reads u (label a) f)
    (same : ∀ a ∈ I, ∀ b ∈ I, (d.shape (label a)).site = (d.shape (label b)).site)
    (time : ∀ a ∈ I, ∀ b ∈ I, a ≠ b →
      (d.shape (label a)).Earlier (d.shape (label b)) ∨
      (d.shape (label b)).Earlier (d.shape (label a))) :
    Set.InjOn label (I : Set α) ∧ u.disjoint (I.image label) := by
  constructor
  · intro a ha b hb he
    by_contra ne
    have bad := time a ha b hb ne
    rw [he,or_self] at bad
    have le := (read b hb).good.order
    rcases bad with lt | ⟨eq,lt,_⟩
    · exact le.not_gt lt
    exact lt.ne eq.symm
  apply h f
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact read _ ha
  intro i hi j hj k l hne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  exact (read _ ha).good.apart (read _ hb).good (same a ha b hb) f k l fun e =>
    time a ha b hb fun eq => hne (by rw [e,eq])

/-- The original strips, with inactive sections represented by an empty
open interval. Disjointness here is for the original physical interiors
on the circle, independent of the family used to compete. -/
structure Sections (d : Scene w) (J : Finset ι) where
  left : ι → ℝ → ℝ
  right : ι → ℝ → ℝ
  disjoint : ∀ t, (J : Set ι).PairwiseDisjoint fun j =>
    {z : ℝ | ∃ k : ℤ, z + k ∈ Set.Ioo (left j t) (right j t)}
  inside : ∀ p ∈ w.passages, ∀ j ∈ J, ∀ t ∈ Set.Ioo (w.lo p j) (w.hi p j),
    ∃ k : ℤ, d.contact p.1 + k ∈ Set.Ioo (left j t) (right j t)

theorem interval_pos (pos : 0 < w.length p j) : w.lo p j < w.hi p j :=
  sub_pos.mp ((lt_max_iff.mp pos).resolve_right (lt_irrefl _))

theorem Sections.order (c : d.Sections J) (hp : p ∈ w.passages)
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (ne : i ≠ j)
    (pi : 0 < w.length p i) (pj : 0 < w.length p j) :
    (d.passage p i).Earlier (d.passage p j) ∨ (d.passage p j).Earlier (d.passage p i) := by
  have li := interval_pos pi
  have lj := interval_pos pj
  by_cases h : w.hi p i ≤ w.lo p j
  · exact .inl (h.lt_or_eq.imp_right fun e => ⟨e,li,lj⟩)
  by_cases h' : w.hi p j ≤ w.lo p i
  · exact .inr (h'.lt_or_eq.imp_right fun e => ⟨e,lj,li⟩)
  have overlap : max (w.lo p i) (w.lo p j) < min (w.hi p i) (w.hi p j) :=
    max_lt (lt_min li (lt_of_not_ge h')) (lt_min (lt_of_not_ge h) lj)
  obtain ⟨t,lt,gt⟩ := exists_between overlap
  exact (Set.disjoint_left.mp (c.disjoint t hi hj ne)
    (c.inside p hp i hi t ⟨(max_lt_iff.mp lt).1,(lt_min_iff.mp gt).1⟩)
    (c.inside p hp j hj t ⟨(max_lt_iff.mp lt).2,(lt_min_iff.mp gt).2⟩)).elim

/-- Two events on one contact cannot have equal time, even if their
incoming families differ. This supplies the unfiltered injection. -/
theorem hit_inj (d : Scene w) (hl : l ∈ w.contacts) :
    Set.InjOn w.r.time (w.hits l : Set ℕ) := by
  intro i hi x hx eq
  have hin := mem_range.mp (mem_filter.mp hi).1
  have hxn := mem_range.mp (mem_filter.mp hx).1
  rw [d.time i hin,d.time x hxn] at eq
  exact d.layout.distinct i hin x hxn (Prod.ext (add_left_cancel eq)
    ((d.hit l hl i hi).1.trans (d.hit l hl x hx).1.symm))

/-- The three label maps are the only fields changed when choosing
competitors. In particular all event and strip charge data stay fixed. -/
structure Names (ι : Type*) (ℓ : Type*) where
  interval : ℓ × ℕ → Bool → ι → ι
  point : ℕ → ι
  bigger : ℕ → ι

def Names.original (w : SourceSplit.Window ι ℓ) : Names ι ℓ :=
  ⟨w.interval,w.point,w.bigger⟩

def Names.fill (n : Names ι ℓ) (w : SourceSplit.Window ι ℓ) : SourceSplit.Window ι ℓ :=
  { w with interval := n.interval, point := n.point, bigger := n.bigger }

/-- Realization of the three kinds of labels and their local sampling
rules. Contact points are on the incoming section, before all events
of their terminal time. The pair point can be at the collision itself,
on the incoming side of the entire simultaneous group. -/
structure Realizes (d : Scene w) (u : Dense.Run ι) (J : Finset ι) (n : Names ι ℓ) : Prop where
  accepts : d.Accepts u
  sections : Nonempty (d.Sections J)
  listed : ∀ p ∈ w.passages, ∀ j ∈ J, 0 < w.length p j → d.Listed p j
  interval : ∀ p ∈ w.passages, ∀ f j, j ∈ J → 0 < w.length p j →
    d.shape (n.interval p f j) = d.passage p j ∧ d.Reads u (n.interval p f j) f
  point : ∀ l ∈ w.contacts, ∀ x ∈ w.hits l, 0 < |(w.event x).x| →
    d.shape (n.point x) = End.point (d.contact l) (w.r.time x) ∧
    d.Reads u (n.point x) (w.family x)
  pair : ∀ x, ∀ hx : x < w.n, ∀ pos : 0 < large (w.event x),
    d.OnFront u (n.bigger x) x (d.winner hx pos)

namespace Realizes

variable {n : Names ι ℓ} (h : d.Realizes u J n)
include h

theorem separate (hp : p ∈ w.passages) (f : Bool) {I : Finset ι} (sub : I ⊆ J)
    (pos : ∀ i ∈ I, 0 < w.length p i) :
    Set.InjOn (n.interval p f) (I : Set ι) ∧ u.disjoint (I.image (n.interval p f)) := by
  have read (i : ι) (hi : i ∈ I) := h.interval p hp f i (sub hi) (pos i hi)
  refine h.accepts.image (f := f) (fun i hi => (read i hi).2) ?_ ?_
  · intro i hi j hj
    rw [(read i hi).1,(read j hj).1]
    rfl
  intro i hi j hj ne
  rw [(read i hi).1,(read j hj).1]
  exact h.sections.some.order hp (sub hi) (sub hj) ne (pos i hi) (pos j hj)

theorem order (hl : l ∈ w.contacts) {X : Finset ℕ} (sub : X ⊆ w.hits l)
    (pos : ∀ x ∈ X, 0 < |(w.event x).x|) :
    Set.InjOn n.point (X : Set ℕ) ∧
      ∀ f, u.disjoint ((X.filter fun x => w.family x = f).image n.point) := by
  have read (x : ℕ) (hx : x ∈ X) := h.point l hl x (sub hx) (pos x hx)
  have eq (x : ℕ) (hx : x ∈ X) : (d.shape (n.point x)).b = w.r.time x := by
    rw [(read x hx).1]; rfl
  constructor
  · intro x hx y hy he
    apply d.hit_inj hl (sub hx) (sub hy)
    rw [← eq x hx,← eq y hy,he]
  intro f
  refine (h.accepts.image (f := f) (I := X.filter fun x => w.family x = f)
    (label := n.point) ?_ ?_ ?_).2
  · intro x hx
    obtain ⟨hmem,he⟩ := mem_filter.mp hx
    rw [← he]
    exact (read x hmem).2
  · intro x hx y hy
    rw [(read x (mem_filter.mp hx).1).1,(read y (mem_filter.mp hy).1).1]
    rfl
  intro x hx y hy ne
  have ax := (mem_filter.mp hx).1
  have ay := (mem_filter.mp hy).1
  rw [(read x ax).1,(read y ay).1]
  have diff : w.r.time x ≠ w.r.time y := fun e => ne (d.hit_inj hl (sub ax) (sub ay) e)
  exact (lt_or_gt_of_ne diff).imp Or.inl Or.inl

/-- Lemma 4.3, the geometric input to all three covering arguments. -/
theorem competitors : (n.fill w).Competitors u J where
  exits p hp f j hj pos := by
    obtain ⟨eq,read⟩ := h.interval p hp f j hj pos
    exact passage_trace (d := d) read hp pos eq (h.listed p hp j hj pos)
  separate _ hp f _ sub pos := h.separate hp f sub pos
  arrival l hl x hx pos := by
    obtain ⟨eq,read⟩ := h.point l hl x hx pos
    exact contact_trace (d := d) hl hx pos read eq
  order _ hl _ sub pos := h.order hl sub pos
  pair x hx pos := by
    have place := h.pair x hx pos
    exact ⟨h.accepts.single place.read,pair_trace (d := d) hx pos place⟩

end Realizes

/-- A window whose existing labels already have these realizations. -/
abbrev Geometry (d : Scene w) (u : Dense.Run ι) (J : Finset ι) :=
  d.Realizes u J (Names.original w)

theorem Geometry.competitors (h : d.Geometry u J) : w.Competitors u J :=
  Realizes.competitors h

/-- Availability of individual ends. No label map, separation of the
chosen labels, or comparison with M is an input. For a sound pair a
point can be placed on either incoming segment, including in a tie. -/
structure Pool (d : Scene w) (u : Dense.Run ι) (J : Finset ι) : Prop where
  accepts : d.Accepts u
  sections : Nonempty (d.Sections J)
  listed : ∀ p ∈ w.passages, ∀ j ∈ J, 0 < w.length p j → d.Listed p j
  openEnd : ∀ p ∈ w.passages, ∀ j ∈ J, 0 < w.length p j → ∀ f,
    ∃ a, d.shape a = d.passage p j ∧ d.Reads u a f
  singleton : ∀ x < w.n, ∀ f, ∀ β : ℝ, ((d.run f).vertex x).incoming = {β} →
    ∃ a, d.shape a = End.point (d.site x) (w.r.time x) ∧ d.Reads u a f
  flight : ∀ x < w.n, 0 < large (w.event x) → ∀ f, ∀ g ∈ (d.occ f).incoming x,
    ∃ a, d.OnFront u a x (f,g)

def pick (fallback : ι) (P : ι → Prop) :=
  if h : ∃ a, P a then h.choose else fallback

private theorem pick_spec (fallback : ι) {P : ι → Prop} (h : ∃ a, P a) :
    P (pick fallback P) := by
  rw [pick,dite_eq_left h]
  exact h.choose_spec

/-- Keep the old entry for unused rows with no available end. -/
def names (d : Scene w) (u : Dense.Run ι) : Names ι ℓ where
  interval p f j := pick (w.interval p f j) fun a =>
    d.shape a = d.passage p j ∧ d.Reads u a f
  point x := pick (w.point x) fun a =>
    d.shape a = End.point (d.site x) (w.r.time x) ∧ d.Reads u a (w.family x)
  bigger x := pick (w.bigger x) fun a =>
    ∀ hx : x < w.n, ∀ pos : 0 < large (w.event x), d.OnFront u a x (d.winner hx pos)

theorem Pool.realizes (h : d.Pool u J) : d.Realizes u J (d.names u) where
  accepts := h.accepts
  sections := h.sections
  listed := h.listed
  interval p hp f j hj pos := pick_spec (w.interval p f j) (h.openEnd p hp j hj pos f)
  point l hl x hit pos := by
    have hx := mem_range.mp (mem_filter.mp hit).1
    have single : ((d.run (w.family x)).vertex x).incoming = {(w.event x).x} := by
      rw [d.contact_input hl hit]
      simp [front,abs_pos.mp pos]
    have site : d.site x = d.contact l := (d.hit _ hl x hit).1
    rw [← site]
    exact pick_spec (w.point x) (h.singleton x hx _ _ single)
  pair x hx pos := by
    have hg : (d.winner hx pos).2 ∈ (d.occ (d.winner hx pos).1).incoming x :=
      (d.largest hx pos).choose_spec.1
    obtain ⟨a, ha⟩ := h.flight x hx pos _ _ hg
    have hex : ∃ a, ∀ hx : x < w.n, ∀ pos : 0 < large (w.event x),
        d.OnFront u a x (d.winner hx pos) := ⟨a,fun _ _ => ha⟩
    exact pick_spec (w.bigger x) hex hx pos

/-- Construction on an arbitrary original family, even below either
eligibility threshold. All three other source-window fields transport
by definitional equality of their individual inputs. -/
theorem Pool.competitors (h : d.Pool u J) : ((d.names u).fill w).Competitors u J :=
  h.realizes.competitors

theorem Pool.window (h : d.Pool u J) (a : w.Accounting u J)
    (p : w.Placement u J) (c : w.Constants u) :
    ∃ v : SourceSplit.Window ι ℓ, v.Accounting u J ∧ v.Placement u J ∧
      v.Constants u ∧ v.Competitors u J := by
  refine ⟨(d.names u).fill w,?_,?_,?_,h.competitors⟩
  · exact ⟨a.tracking,a.cross,a.hK,a.hc,a.small,a.initial,a.change,a.matchesEvent,a.source,a.cuts⟩
  · exact ⟨p.incoming,p.locate,p.duration⟩
  exact ⟨c.hH,c.budget,c.solver,c.trigger,c.mesh⟩

end Scene
end Compete

/-- Constructor for the field used by the short and long source windows. -/
theorem SourceSplit.Window.competitors_of_geometry {ι ℓ : Type*}
    {w : SourceSplit.Window ι ℓ} {u : Dense.Run ι} {J : Finset ι}
    {d : Compete.Scene w} (h : d.Geometry u J) : w.Competitors u J :=
  h.competitors

end PeriodicEuler
end
end



