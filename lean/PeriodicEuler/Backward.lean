-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace PeriodicEuler
namespace Backward

set_option autoImplicit false

/-! Lemma 3.1. Work on the covering line, with elapsed time measured **backwards**
from the upper end of each interval of free motion. Speeds still have the
forward sign. Put the rightmost front at the head of the list.

* `Diagram` specifies adjacency of state speeds and order of the front
  segments at the two ends. `trace` adds the segments from left to right.
  The transverse change of coordinates fixes the entire left half-line.
* `follow` concatenates these constructions. `Slab.Joins` is the local
  interaction hypothesis for `follow_interaction`. Order itself needs
  no interaction hypothesis.
* `Lifted` specifies finite overlapping copies containing the region of
  dependence. `Lifted.shift` and `Lifted.strip` give the periodic conclusions. -/

/-- A split point. At a tie, `right` places the point to the right of the front. -/
@[ext] structure Cut where
  x : ℝ
  right : Prop

def Cut.Before (p q : Cut) : Prop :=
  p.x ≤ q.x ∧ (p.x = q.x → p.right → q.right)

def Cut.passed (p : Cut) (x : ℝ) : Prop :=
  x < p.x ∨ x = p.x ∧ p.right

variable {p q : Cut} {x t T c : ℝ}

theorem Cut.Before.passed (h : p.Before q) (hp : p.passed x) : q.passed x := by
  rcases hp with hl | ⟨rfl, hr⟩
  · exact Or.inl (hl.trans_le h.1)
  rcases h.1.eq_or_lt with he | hl
  · exact Or.inr ⟨he, h.2 he hr⟩
  · exact Or.inl hl

theorem Cut.le_of_not_passed (h : ¬p.passed x) : p.x ≤ x :=
  le_of_not_gt (fun hx => h (Or.inl hx))

theorem Cut.le_of_passed (h : p.passed x) : x ≤ p.x :=
  h.elim LT.lt.le (fun he => he.1.le)

/-- The common boundary assigns a front to exactly one of the two parts. -/
def Inside (p q : Cut) (x : ℝ) : Prop := ¬p.passed x ∧ q.passed x

theorem adjacent {r : Cut} (h : p.Before q) (k : q.Before r) (x : ℝ) :
    (Inside p r x ↔ Inside p q x ∨ Inside q r x) ∧
      ¬(Inside p q x ∧ Inside q r x) := by
  have h₁ := @Cut.Before.passed p q x h
  have h₂ := @Cut.Before.passed q r x k
  unfold Inside
  tauto

inductive Kind where
  | shock | rare | transverse
  deriving DecidableEq

structure Front where
  x : ℝ
  v : ℝ
  left : ℝ
  right : ℝ
  kind : Kind

namespace Front
variable (f : Front)

def pos (t : ℝ) : ℝ := f.x - f.v * t

def W : Prop := f.kind ≠ .transverse

/-- The two Lax alternatives, or a transverse speed on the same side of
both sound speeds. Either direction of transverse crossing is allowed. -/
def Speeds : Prop :=
  match f.kind with
  | .shock => f.right < f.v ∧ f.v < f.left
  | .rare => f.left < f.v ∧ f.v < f.right
  | .transverse => f.v < min f.left f.right ∨ max f.left f.right < f.v

/-- Ratio of relative speeds. -/
def ratio : ℝ := (f.v - f.right) / (f.v - f.left)

theorem ratio_pos (h : f.Speeds) (ht : f.kind = .transverse) : 0 < f.ratio := by
  rw [Speeds, ht] at h
  rcases h with h | h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (lt_min_iff.mp h).2)
      (sub_neg.mpr (lt_min_iff.mp h).1)
  · exact div_pos (sub_pos.mpr (max_lt_iff.mp h).2) (sub_pos.mpr (max_lt_iff.mp h).1)

theorem left_ne (h : f.Speeds) : f.v ≠ f.left := by
  unfold Speeds at h
  split at h
  · exact h.2.ne
  · exact h.1.ne'
  · exact h.elim (fun e => (lt_min_iff.mp e).1.ne) (fun e => (max_lt_iff.mp e).1.ne')

theorem right_ne (h : f.Speeds) : f.v ≠ f.right := by
  unfold Speeds at h
  split at h
  · exact h.1.ne'
  · exact h.2.ne
  · exact h.elim (fun e => (lt_min_iff.mp e).2.ne) (fun e => (max_lt_iff.mp e).2.ne')

end Front

variable {f g : Front} {fs : List Front}

/-- Speed to the right of the last front. -/
def far (c : ℝ) : List Front → ℝ
  | [] => c
  | f :: _ => f.right

/-- One slab of an ordered front diagram. Only the *fronts* are ordered
in these inputs. At either endpoint several may be at the same place. -/
inductive Diagram (c T : ℝ) : List Front → Prop where
  | empty : Diagram c T []
  | add {f : Front} {fs : List Front} (tail : Diagram c T fs)
      (adj : far c fs = f.left) (speed : f.Speeds)
      (start : ∀ g ∈ fs, g.x ≤ f.x)
      (finish : ∀ g ∈ fs, g.pos T ≤ f.pos T)
      (distinct : ∀ g ∈ fs, g.x ≠ f.x ∨ g.pos T ≠ f.pos T) :
      Diagram c T (f :: fs)

theorem Diagram.tail {c T : ℝ} (h : Diagram c T (f :: fs)) : Diagram c T fs := by
  cases h with | add ht => exact ht

theorem Diagram.separation (h : Diagram c T (f :: fs)) (hg : g ∈ fs)
    (ht : t ∈ Icc 0 T) :
    g.pos t ≤ f.pos t ∧ (t ∈ Ioo 0 T → g.pos t < f.pos t) := by
  cases h with
  | add _ _ _ start finish distinct =>
    have ha := start g hg
    have hb := finish g hg
    have hd := distinct g hg
    have e : T * (f.pos t - g.pos t) =
        (T - t) * (f.x - g.x) + t * (f.pos T - g.pos T) := by
      unfold Front.pos
      ring
    constructor
    · rcases ht.1.eq_or_lt with rfl | hp
      · simpa [Front.pos] using ha
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ (hp.trans_le ht.2)
      rw [e]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha))
        (mul_nonneg hp.le (sub_nonneg.mpr hb))
    · intro hi
      apply sub_pos.mp
      apply pos_of_mul_pos_right _ (hi.1.trans hi.2).le
      rw [e]
      rcases hd with he | he
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (sub_pos.mpr hi.2) (sub_pos.mpr (ha.lt_of_ne he)))
          (mul_nonneg hi.1.le (sub_nonneg.mpr hb))
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr hi.2.le) (sub_nonneg.mpr ha))
          (mul_pos hi.1 (sub_pos.mpr (hb.lt_of_ne he)))

/-- Leave the left half-line fixed. Scale distances on the right by k. -/
def bend (a k y : ℝ) := a + min (y - a) 0 + k * max (y - a) 0

variable {a b k y : ℝ}

theorem bend_left (h : y ≤ a) : bend a k y = y := by
  rw [bend, min_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h)]
  ring

theorem bend_right (h : a ≤ y) : bend a k y = a + k * (y - a) := by
  rw [bend, min_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h), add_zero]

theorem bend_strict (hk : 0 < k) : StrictMono (bend a k) := by
  intro x y hxy
  rcases le_total y a with h | h
  · rwa [bend_left (hxy.le.trans h), bend_left h]
  rw [bend_right h]
  rcases le_total x a with hx | hx
  · rw [bend_left hx]
    rcases hx.eq_or_lt with rfl | hl
    · exact lt_add_of_pos_right _ (mul_pos hk (sub_pos.mpr hxy))
    · exact hl.trans_le (le_add_of_nonneg_right (mul_nonneg hk.le (sub_nonneg.mpr h)))
  rw [bend_right hx]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) hk) _

theorem bend_inv (hk : 0 < k) : bend a k (bend a k⁻¹ y) = y := by
  rcases le_total y a with h | h
  · rw [bend_left h, bend_left h]
  have hl : a ≤ bend a k⁻¹ y := by
    rw [bend_right h]
    exact le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hk).le (sub_nonneg.mpr h))
  rw [bend_right hl, bend_right h, add_sub_cancel_left, mul_inv_cancel_left₀ hk.ne']
  ring

def Front.pull (f : Front) (p : Cut) : Cut := ⟨bend f.x f.ratio⁻¹ p.x, p.right⟩

theorem Front.pull_before (hk : 0 < f.ratio) (h : p.Before q) :
    (f.pull p).Before (f.pull q) :=
  let hm := bend_strict (a := f.x) (inv_pos.mpr hk)
  ⟨hm.monotone h.1, fun he => h.2 (hm.injective he)⟩

theorem Front.pull_passed (hk : 0 < f.ratio) (hx : x ≤ f.x) :
    (f.pull p).passed x ↔ p.passed x := by
  have hm := bend_strict (a := f.x) (inv_pos.mpr hk)
  have he := bend_left (k := f.ratio⁻¹) hx
  have hl := hm.lt_iff_lt (a := x) (b := p.x)
  have hq := hm.injective.eq_iff (a := x) (b := p.x)
  rw [he] at hl hq
  simp only [Cut.passed, pull, hl, hq]

open Classical in
/-- Remove the rightmost front, solve in the smaller diagram, then restore
that front. At a transverse front the inverse change of variables is made
at the terminal time. At a w-front keep the chosen closed half-line. -/
def trace (c : ℝ) : List Front → Cut → ℝ → ℝ
  | [], p, t => p.x - c * t
  | f :: fs, p, t =>
    if f.kind = .transverse then bend (f.pos t) f.ratio (trace c fs (f.pull p) t)
    else if p.passed f.x then max (f.pos t) (p.x - f.right * t)
    else min (f.pos t) (trace c fs p t)

theorem Diagram.terminal (h : Diagram c T fs) (p : Cut) : trace c fs p 0 = p.x := by
  induction h generalizing p with
  | empty => simp [trace]
  | @add f fs _ _ hv _ _ _ ih =>
    rw [trace]
    simp only [Front.pos, mul_zero, sub_zero, ih]
    split
    · rename_i he
      exact bend_inv (f.ratio_pos hv he)
    split
    · rename_i hp
      exact max_eq_right (Cut.le_of_passed hp)
    · rename_i hp
      exact min_eq_right (Cut.le_of_not_passed hp)

/-- Order is a conclusion of the construction, including equality at a split point. -/
theorem Diagram.order (h : Diagram c T fs) (hp : p.Before q) (t : ℝ) :
    trace c fs p t ≤ trace c fs q t := by
  induction h generalizing p q with
  | empty => simpa only [trace] using sub_le_sub hp.1 (le_refl (c * t))
  | @add f fs _ _ hv _ _ _ ih =>
    simp only [trace]
    by_cases he : f.kind = .transverse
    · have hk := f.ratio_pos hv he
      rw [ite_eq_left he, ite_eq_left he]
      exact (bend_strict hk).monotone (ih (Front.pull_before hk hp))
    rw [ite_eq_right he, ite_eq_right he]
    by_cases hl : p.passed f.x
    · rw [ite_eq_left hl, ite_eq_left (hp.passed hl)]
      exact max_le_max le_rfl (sub_le_sub hp.1 le_rfl)
    rw [ite_eq_right hl]
    split
    · exact (min_le_left _ _).trans (le_max_left _ _)
    · exact min_le_min le_rfl (ih hp)

/-- Intercept of the free line in the rightmost state. It is computed even
if the trace never visits that state. -/
def intercept : List Front → Cut → ℝ
  | [], p => p.x
  | f :: fs, p =>
      if f.kind = .transverse then f.x + f.ratio * (intercept fs (f.pull p) - f.x)
      else p.x

theorem Diagram.intercept_le (h : Diagram c T fs) (hp : p.x ≤ b)
    (hb : ∀ g ∈ fs, g.x ≤ b) : intercept fs p ≤ b := by
  induction h generalizing p b with
  | empty => exact hp
  | @add f fs _ _ hv ha _ _ ih =>
    rw [intercept]
    split
    · rename_i he
      have hk := f.ratio_pos hv he
      have hf := hb f (by simp)
      have bound : (f.pull p).x ≤ bend f.x f.ratio⁻¹ b :=
        (bend_strict (inv_pos.mpr hk)).monotone hp
      have hl : f.x ≤ bend f.x f.ratio⁻¹ b := by
        rw [bend_right hf]
        exact le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hk).le (sub_nonneg.mpr hf))
      have hu := ih bound (fun g hg => (ha g hg).trans hl)
      apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_sub hu (le_refl f.x)) hk.le)).trans
      rw [← bend_right hl, bend_inv hk]
    · exact hp

theorem Front.bend_line (hv : f.Speeds) (hy : f.pos t ≤ a - f.left * t) :
    bend (f.pos t) f.ratio (a - f.left * t) =
      f.x + f.ratio * (a - f.x) - f.right * t := by
  have e : f.ratio * (f.v - f.left) = f.v - f.right :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (f.left_ne hv))
  rw [bend_right hy, Front.pos]
  linarith only [congrArg (· * t) e]

/-- Successive transverse crossings leave a single straight line in the
outermost state. This controls both shock avoidance and the exceptional times. -/
theorem Diagram.outer (h : Diagram c T fs) (ht : t ∈ Icc 0 T)
    (hr : ∀ g ∈ fs, g.pos t < trace c fs p t) :
    trace c fs p t = intercept fs p - far c fs * t := by
  induction h generalizing p with
  | empty => rfl
  | @add f fs hd hadj hv ha hb hu ih =>
    have hf := hr f (by simp)
    simp only [trace, intercept, far] at hf ⊢
    by_cases he : f.kind = .transverse
    · have hk := f.ratio_pos hv he
      rw [ite_eq_left he] at hf
      rw [ite_eq_left he, ite_eq_left he]
      have hy : f.pos t < trace c fs (f.pull p) t := by
        by_contra! hle
        rw [bend_left hle] at hf
        exact hf.not_ge hle
      have hall : ∀ g ∈ fs, g.pos t < trace c fs (f.pull p) t :=
        fun g hg => ((Diagram.add hd hadj hv ha hb hu).separation hg ht).1.trans_lt hy
      rw [ih hall, hadj] at hy ⊢
      exact Front.bend_line hv hy.le
    rw [ite_eq_right he] at hf
    rw [ite_eq_right he, ite_eq_right he]
    split at hf
    · rename_i hs
      rw [ite_eq_left hs]
      exact max_eq_right ((lt_max_iff.mp hf).resolve_left (lt_irrefl _)).le
    · exact ((min_le_left _ _).not_gt hf).elim

private theorem sub_lt_sub_of_le_of_lt {u v w z : ℝ} (h : u ≤ v) (k : w < z) :
    u - z < v - w := by linarith only [h, k]

/-- Two fronts cannot occupy the same interior point. -/
theorem Diagram.unique (h : Diagram c T fs) (hf : f ∈ fs) (hg : g ∈ fs)
    (ht : t ∈ Ioo 0 T) (he : f.pos t = g.pos t) : f = g := by
  induction h with
  | empty => simp at hf
  | @add a as hd hadj hv ha hb hu ih =>
    have H := Diagram.add hd hadj hv ha hb hu
    have hs (b : Front) (h : b ∈ as) :=
      (H.separation h (Ioo_subset_Icc_self ht)).2 ht
    rcases List.mem_cons.mp hf with rfl | hf' <;>
      rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact ((hs g hg').ne' he).elim
    · exact ((hs f hf').ne he).elim
    · exact ih hf' hg'

/-- The cut may be an interaction time elsewhere in the diagram. -/
def Isolated (fs : List Front) (g : Front) (t : ℝ) : Prop :=
  ∀ f ∈ fs, f.pos t = g.pos t → f = g

private theorem separate_head (h : Diagram c T (f :: fs)) (hg : g ∈ fs)
    (ht : t ∈ Icc 0 T) (hn : g.pos t = f.pos t → g = f) : g.pos t < f.pos t := by
  apply (h.separation hg ht).1.lt_of_ne
  intro he
  have hgf := hn he
  cases h with
  | add _ _ _ _ _ hu =>
    exact (hu g hg).elim (fun hx => hx (congrArg Front.x hgf))
      (fun hx => hx (congrArg (fun a : Front => a.pos T) hgf))

theorem Diagram.below_shock (h : Diagram c T (f :: fs)) (hs : f.kind = .shock)
    (hp : p.x ≤ f.x) (ht : t ∈ Ioc 0 T) (hi : Isolated (f :: fs) f t) :
    trace c fs p t < f.pos t := by
  have hr (g : Front) (hg : g ∈ fs) :=
    separate_head h hg ⟨ht.1.le, ht.2⟩ (hi g (List.mem_cons_of_mem _ hg))
  cases h with
  | add hd hadj hv ha _ _ =>
    by_contra! hle
    have eq := hd.outer ⟨ht.1.le, ht.2⟩
      (p := p) (fun g hg => (hr g hg).trans_le hle)
    rw [hadj] at eq
    rw [Front.Speeds, hs] at hv
    exact hle.not_gt (eq.trans_lt (sub_lt_sub_of_le_of_lt
      (hd.intercept_le hp ha) (mul_lt_mul_of_pos_right hv.2 ht.1)))

/-- The position and side tests for one identified w-front. -/
def Respects (g : Front) (p : Cut) (t y : ℝ) : Prop :=
  (p.passed g.x → g.pos t ≤ y) ∧ (¬p.passed g.x → y ≤ g.pos t)

theorem Diagram.noncrossing_closed (h : Diagram c T fs) (hg : g ∈ fs) (hw : g.W)
    (p : Cut) (ht : t ∈ Icc 0 T) :
    Respects g p t (trace c fs p t) ∧
      (g.kind = .shock → 0 < t → Isolated fs g t → trace c fs p t ≠ g.pos t) := by
  induction h generalizing p with
  | empty => simp at hg
  | @add f fs hd hadj hv ha hb hu ih =>
    have H := Diagram.add hd hadj hv ha hb hu
    simp only [trace]
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [ite_eq_right hw]
      by_cases hp : p.passed g.x
      · rw [ite_eq_left hp]
        refine ⟨⟨fun _ => le_max_left _ _, fun h => (h hp).elim⟩, ?_⟩
        intro hs hi _
        rw [Front.Speeds, hs] at hv
        exact (lt_max_of_lt_right (sub_lt_sub_of_le_of_lt (Cut.le_of_passed hp)
          (mul_lt_mul_of_pos_right hv.1 hi))).ne'
      · rw [ite_eq_right hp]
        refine ⟨⟨fun h => (hp h).elim, fun _ => min_le_left _ _⟩, ?_⟩
        intro hs hi hsingle
        exact ((min_le_right _ _).trans_lt
          (H.below_shock hs (Cut.le_of_not_passed hp) ⟨hi, ht.2⟩ hsingle)).ne
    have hsep := H.separation hg ht
    have tail (hu : Isolated (f :: fs) g t) : Isolated fs g t :=
      fun a ha => hu a (List.mem_cons_of_mem _ ha)
    have strict (hu : Isolated (f :: fs) g t) :=
      separate_head H hg ht (fun he => (hu f (by simp) he.symm).symm)
    by_cases he : f.kind = .transverse
    · rw [ite_eq_left he]
      have hk := f.ratio_pos hv he
      have hm := bend_strict (a := f.pos t) hk
      have eq := bend_left (k := f.ratio) hsep.1
      obtain ⟨⟨hl, hr⟩, hne⟩ := ih hg (f.pull p)
      have e := Front.pull_passed (p := p) hk (ha g hg)
      refine ⟨⟨fun hp => eq.ge.trans (hm.monotone (hl (e.mpr hp))),
        fun hp => (hm.monotone (hr (mt e.mp hp))).trans eq.le⟩, ?_⟩
      exact fun hs hi hu hq => hne hs hi (tail hu) (hm.injective (hq.trans eq.symm))
    rw [ite_eq_right he]
    by_cases hp : p.passed f.x
    · rw [ite_eq_left hp]
      have hgp : p.passed g.x := by
        rcases (ha g hg).eq_or_lt with e | hl
        · rwa [e]
        · exact Or.inl (hl.trans_le (Cut.le_of_passed hp))
      exact ⟨⟨fun _ => hsep.1.trans (le_max_left _ _), fun h => (h hgp).elim⟩,
        fun _ _ hu => ((strict hu).trans_le (le_max_left _ _)).ne'⟩
    rw [ite_eq_right hp]
    obtain ⟨⟨hl, hr⟩, hne⟩ := ih hg p
    refine ⟨⟨fun hg' => le_min hsep.1 (hl hg'),
      fun hg' => (min_le_right _ _).trans (hr hg')⟩, ?_⟩
    intro hs hi hu hq
    exact hne hs hi (tail hu) ((min_eq_right_of_lt
      (lt_of_not_ge (fun he' => (strict hu).ne'
        ((min_eq_left he').symm.trans hq)))).symm.trans hq)

/-- In particular a same-family shock cannot be met inside a slab. -/
theorem Diagram.noncrossing (h : Diagram c T fs) (hg : g ∈ fs) (hw : g.W)
    (p : Cut) (ht : t ∈ Icc 0 T) :
    Respects g p t (trace c fs p t) ∧
      (g.kind = .shock → t ∈ Ioo 0 T → trace c fs p t ≠ g.pos t) := by
  obtain ⟨hr, hn⟩ := h.noncrossing_closed hg hw p ht
  exact ⟨hr, fun hs hi => hn hs hi.1 (fun _ hf => h.unique hf hg hi)⟩

/-- No side choice remains if no w-front separates the terminal cuts. -/
theorem Diagram.same (h : Diagram c T fs) (he : p.x = q.x)
    (hs : ∀ g ∈ fs, g.W → (p.passed g.x ↔ q.passed g.x)) :
    trace c fs p = trace c fs q := by
  induction h generalizing p q with
  | empty => funext u; simp [trace, he]
  | @add f fs _ _ hv ha _ _ ih =>
    funext u
    simp only [trace]
    by_cases ht : f.kind = .transverse
    · have hk := f.ratio_pos hv ht
      have e : (f.pull p).x = (f.pull q).x := by simp [Front.pull, he]
      have hq := ih e (fun g hg hw => by
        rw [Front.pull_passed hk (ha g hg), Front.pull_passed hk (ha g hg)]
        exact hs g (by simp [hg]) hw)
      simp only [ht, ↓reduceIte, hq]
    have hp := hs f (by simp) ht
    have hq := ih he (fun g hg hw => hs g (by simp [hg]) hw)
    by_cases h : p.passed f.x
    · simp [ht, h, hp.mp h, he]
    · simp [ht, h, mt hp.mpr h, hq]

/-- A finite, possibly nonoptimal Lipschitz bound suffices. -/
def Lip (y : ℝ → ℝ) := ∃ K : ℝ≥0, LipschitzWith K y

namespace Lip
variable {u v : ℝ → ℝ}

theorem continuous (h : Lip u) : Continuous u := h.choose_spec.continuous

theorem const (d : ℝ) : Lip (fun _ => d) := ⟨0, LipschitzWith.of_dist_le_mul (by simp)⟩

theorem scale (d : ℝ) (h : Lip u) : Lip (fun t => d * u t) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨‖d‖₊ * K, LipschitzWith.of_dist_le_mul fun s t => ?_⟩
  simp only [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hK.dist_le_mul s t) (abs_nonneg _)

theorem sub (h : Lip u) (g : Lip v) : Lip (fun t => u t - v t) :=
  ⟨_, h.choose_spec.sub g.choose_spec⟩

theorem add (h : Lip u) (g : Lip v) : Lip (fun t => u t + v t) :=
  ⟨_, h.choose_spec.add g.choose_spec⟩

theorem max (h : Lip u) (g : Lip v) : Lip (fun t => Max.max (u t) (v t)) :=
  ⟨_, h.choose_spec.max g.choose_spec⟩

theorem min (h : Lip u) (g : Lip v) : Lip (fun t => Min.min (u t) (v t)) :=
  ⟨_, h.choose_spec.min g.choose_spec⟩

theorem line (x v : ℝ) : Lip (fun t => x - v * t) :=
  (const x).sub (scale v ⟨1, LipschitzWith.of_dist_le_mul (by simp)⟩)

end Lip

theorem trace_lip (c : ℝ) (fs : List Front) (p : Cut) : Lip (trace c fs p) := by
  induction fs generalizing p with
  | nil => exact Lip.line _ _
  | cons f fs ih =>
    have hf : Lip f.pos := Lip.line _ _
    by_cases ht : f.kind = .transverse
    · have h := (ih (f.pull p)).sub hf
      simpa only [show trace c (f :: fs) p = fun t =>
        bend (f.pos t) f.ratio (trace c fs (f.pull p) t) by funext t; simp [trace, ht],
        bend] using (hf.add (h.min (Lip.const 0))).add (Lip.scale f.ratio (h.max (Lip.const 0)))
    by_cases hp : p.passed f.x
    · rw [show trace c (f :: fs) p = fun t => max (f.pos t) (p.x - f.right * t) by
        funext t; simp [trace, ht, hp]]
      exact hf.max (Lip.line _ _)
    rw [show trace c (f :: fs) p = fun t => min (f.pos t) (trace c fs p t) by
      funext t; simp [trace, ht, hp]]
    exact hf.min (ih p)

/-- Sound speed in an open cell. -/
def sound (c : ℝ) : List Front → ℝ → ℝ → ℝ
  | [], _, _ => c
  | f :: fs, t, x => if x < f.pos t then sound c fs t x else f.right

/-- Locally a free characteristic in the containing state or literally
a piece of a rarefaction front. -/
def Regular (c : ℝ) (fs : List Front) (y : ℝ → ℝ) (t : ℝ) : Prop :=
  ((∀ g ∈ fs, y t ≠ g.pos t) ∧
    ∃ d : ℝ, y =ᶠ[𝓝 t] fun u => d - sound c fs t (y t) * u) ∨
  ∃ g ∈ fs, g.kind = .rare ∧ y =ᶠ[𝓝 t] g.pos

private theorem regular_left {u v : ℝ → ℝ} (hr : Regular c fs u t)
    (he : v =ᶠ[𝓝 t] u) (hl : v t < f.pos t) :
    Regular c (f :: fs) v t := by
  rcases hr with ⟨ha, d, hd⟩ | ⟨g, hg, hk, heq⟩
  · refine Or.inl ⟨?_, d, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hl.ne
      · rw [he.eq_of_nhds]
        exact ha _ hg
    · rw [sound, ite_eq_left hl, he.eq_of_nhds]
      exact he.trans hd
  · exact Or.inr ⟨g, List.mem_cons_of_mem _ hg, hk, he.trans heq⟩

private theorem regular_right (h : Diagram c T (f :: fs)) (ht : t ∈ Ioo 0 T)
    (hr : f.pos t < trace c (f :: fs) p t) :
    Regular c (f :: fs) (trace c (f :: fs) p) t := by
  have top (u : ℝ) (hu : u ∈ Ioo 0 T) (hy : f.pos u < trace c (f :: fs) p u) :
      ∀ g ∈ f :: fs, g.pos u < trace c (f :: fs) p u := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hy
    exact ((h.separation hg (Ioo_subset_Icc_self hu)).2 hu).trans hy
  refine Or.inl ⟨fun g hg => (top t ht hr g hg).ne', intercept (f :: fs) p, ?_⟩
  rw [sound, ite_eq_right hr.not_gt]
  have hf : Continuous f.pos := (Lip.line _ _).continuous
  filter_upwards [isOpen_Ioo.mem_nhds ht, (hf.continuousAt.eventually_lt
    (trace_lip _ _ _).continuous.continuousAt hr)] with u hu he
  exact h.outer (Ioo_subset_Icc_self hu) (top u hu he)

/-- Two distinct speeds exclude all but one time even if the straight
line is only used on a subset of the slab. -/
private theorem avoid (a : ℝ) (hv : f.v ≠ c) :
    ∀ᶠ t in cofinite, a - c * t ≠ f.pos t := by
  filter_upwards [eventually_cofinite_ne ((f.x - a) / (f.v - c))] with t ht
  intro he
  apply ht
  rw [eq_div_iff (sub_ne_zero.mpr hv)]
  unfold Front.pos at he
  linarith only [he]

private theorem avoid_head (h : Diagram c T (f :: fs)) (p : Cut) :
    ∀ᶠ t in cofinite, t ∈ Ioo 0 T → trace c fs p t ≠ f.pos t := by
  cases h with
  | add hd hadj hv ha hb hu =>
    filter_upwards [avoid (intercept fs p) (f.left_ne hv)] with t ht
    intro hi he
    have eq := hd.outer (p := p) (Ioo_subset_Icc_self hi)
      (fun g hg => ((Diagram.add hd hadj hv ha hb hu).separation hg
        (Ioo_subset_Icc_self hi)).2 hi |>.trans_eq he.symm)
    rw [hadj] at eq
    exact ht (eq.symm.trans he)

private theorem regular_on_front (h : Diagram c T (f :: fs)) (ht : t ∈ Ioo 0 T)
    (hw : f.W) (he : trace c (f :: fs) p =ᶠ[𝓝 t] f.pos) :
    Regular c (f :: fs) (trace c (f :: fs) p) t := by
  have hs : f.kind ≠ .shock := fun hk =>
    (h.noncrossing (by simp) hw p (Ioo_subset_Icc_self ht)).2 hk ht he.eq_of_nhds
  have hr : f.kind = .rare := by
    unfold Front.W at hw
    cases hk : f.kind <;> simp_all
  exact Or.inr ⟨f, by simp, hr, he⟩

/-- Only finitely many exceptions to the local straight-line description.
The excluded times include entry into a fan and crossing a transverse front. -/
theorem Diagram.regular (h : Diagram c T fs) (p : Cut) :
    ∀ᶠ t in cofinite, t ∈ Ioo 0 T → Regular c fs (trace c fs p) t := by
  induction h generalizing p with
  | empty =>
    exact Eventually.of_forall (fun t _ =>
      Or.inl ⟨by simp, p.x, by simp [EventuallyEq, trace, sound]⟩)
  | @add f fs hd hadj hv ha hb hu ih =>
    have H := Diagram.add hd hadj hv ha hb hu
    have cf : Continuous f.pos := (Lip.line _ _).continuous
    by_cases hw : f.kind = .transverse
    · have hk := f.ratio_pos hv hw
      have cy := (trace_lip c fs (f.pull p)).continuous
      filter_upwards [ih (f.pull p), avoid_head H (f.pull p)] with t hreg hne
      intro ht
      rcases (hne ht).lt_or_gt with hl | hr
      · have e : trace c (f :: fs) p =ᶠ[𝓝 t] trace c fs (f.pull p) := by
          filter_upwards [cy.continuousAt.eventually_lt cf.continuousAt hl] with u h
          rw [trace, ite_eq_left hw, bend_left h.le]
        exact regular_left (hreg ht) e (e.eq_of_nhds.trans_lt hl)
      apply regular_right H ht
      rw [trace, ite_eq_left hw, bend_right hr.le]
      exact lt_add_of_pos_right _ (mul_pos hk (sub_pos.mpr hr))
    by_cases hp : p.passed f.x
    · have cy := (Lip.line p.x f.right).continuous
      filter_upwards [avoid p.x (f.right_ne hv)] with t hne
      intro ht
      rcases hne.lt_or_gt with hl | hr
      · apply regular_on_front H ht hw
        filter_upwards [cy.continuousAt.eventually_lt cf.continuousAt hl] with u h
        rw [trace, ite_eq_right hw, ite_eq_left hp, max_eq_left h.le]
      apply regular_right H ht
      rw [trace, ite_eq_right hw, ite_eq_left hp]
      exact lt_max_of_lt_right hr
    have cy := (trace_lip c fs p).continuous
    filter_upwards [ih p, avoid_head H p] with t hreg hne
    intro ht
    rcases (hne ht).lt_or_gt with hl | hr
    · have e : trace c (f :: fs) p =ᶠ[𝓝 t] trace c fs p := by
        filter_upwards [cy.continuousAt.eventually_lt cf.continuousAt hl] with u h
        rw [trace, ite_eq_right hw, ite_eq_right hp, min_eq_right h.le]
      exact regular_left (hreg ht) e (e.eq_of_nhds.trans_lt hl)
    apply regular_on_front H ht hw
    filter_upwards [cf.continuousAt.eventually_lt cy.continuousAt hr] with u h
    rw [trace, ite_eq_right hw, ite_eq_right hp, min_eq_left h.le]

theorem line_deriv (a v t : ℝ) : HasDerivAt (fun u => a - v * u) (-v) t := by
  simpa using ((hasDerivAt_id' t).const_mul v).const_sub a

/-- In backward elapsed time the derivative carries a minus sign. The
error bound for a rarefaction uses only the two adjacent sound speeds. -/
theorem Diagram.speed (h : Diagram c T fs) (p : Cut) {err : ℝ}
    (he : ∀ g ∈ fs, g.kind = .rare → |g.v - g.left| ≤ err ∧ |g.v - g.right| ≤ err) :
    ∀ᶠ t in cofinite, t ∈ Ioo 0 T →
      ((∀ g ∈ fs, trace c fs p t ≠ g.pos t) ∧
        HasDerivAt (trace c fs p) (-sound c fs t (trace c fs p t)) t) ∨
      ∃ g ∈ fs, g.kind = .rare ∧ trace c fs p =ᶠ[𝓝 t] g.pos ∧
        HasDerivAt (trace c fs p) (-g.v) t ∧
        (p.passed g.x → |g.v - g.right| ≤ err) ∧ (¬p.passed g.x → |g.v - g.left| ≤ err) := by
  filter_upwards [h.regular p] with t hr
  intro ht
  rcases hr ht with ⟨ha, d, hd⟩ | ⟨g, hg, hk, hy⟩
  · exact Or.inl ⟨ha, hd.hasDerivAt_iff.mpr (line_deriv _ _ _)⟩
  · exact Or.inr ⟨g, hg, hk, hy, hy.hasDerivAt_iff.mpr (line_deriv _ _ _),
      fun _ => (he g hg hk).2, fun _ => (he g hg hk).1⟩

/-- One open interval of free motion together with its limiting configurations. -/
structure Slab where
  c : ℝ
  T : ℝ
  fs : List Front
  duration : 0 < T
  diagram : Diagram c T fs

namespace Slab

variable (d e : Slab)

/-- The w-fronts on the outgoing side of the lower end of this slab. -/
def Out (x : ℝ) (f : Front) : Prop := f ∈ d.fs ∧ f.W ∧ f.pos d.T = x

/-- At the upper end these are the incoming w-fronts. -/
def In (x : ℝ) (f : Front) : Prop := f ∈ d.fs ∧ f.W ∧ f.x = x

/-- If there is an incoming w-front then there is at most one outgoing
w-front at its point. With no incoming one there is no bound on the fan. -/
def Joins : Prop :=
  ∀ ⦃x g⦄, e.In x g → ∀ ⦃f f'⦄, d.Out x f → d.Out x f' → f = f'

/-- For an interior time record the side of the unique coincident w-front.
At the bottom of a slab use the outgoing side if available, defaulting to
left. A tie in a newly born fan needs no incoming side. The individual
fan members always retain their own tests `p.passed f.x`. -/
def back (p : Cut) (t : ℝ) : Cut :=
  ⟨trace d.c d.fs p t, ∃ f ∈ d.fs, f.W ∧ f.pos t = trace d.c d.fs p t ∧ p.passed f.x⟩

def exit (p : Cut) : Cut := d.back p d.T

theorem back_order (h : p.Before q) (t : ℝ) : (d.back p t).Before (d.back q t) := by
  refine ⟨d.diagram.order h t, ?_⟩
  rintro he ⟨g, hg, hw, heq, hp⟩
  exact ⟨g, hg, hw, heq.trans he, h.passed hp⟩

theorem exit_order (h : p.Before q) : (d.exit p).Before (d.exit q) :=
  d.back_order h d.T

theorem side (p : Cut) (hg : g ∈ d.fs) (hw : g.W) (ht : t ∈ Icc 0 d.T)
    (hu : ∀ f ∈ d.fs, f.W → f.pos t = g.pos t → f = g) :
    (d.back p t).passed (g.pos t) ↔ p.passed g.x := by
  obtain ⟨hl, hr⟩ := (d.diagram.noncrossing hg hw p ht).1
  constructor
  · rintro (h | ⟨he, f, hf, hw', he', hp⟩)
    · by_contra hn
      exact h.not_ge (hr hn)
    · rwa [← hu f hf hw' (he'.trans he.symm)]
  · intro hp
    rcases (hl hp).eq_or_lt with he | h
    · exact Or.inr ⟨he, g, hg, hw, he, hp⟩
    · exact Or.inl h

/-- On each open slab the split order with respect to a front is constant,
even if the trace has attached to it. -/
theorem side_interior (p : Cut) (hg : g ∈ d.fs) (hw : g.W) (ht : t ∈ Ioo 0 d.T) :
    (d.back p t).passed (g.pos t) ↔ p.passed g.x :=
  d.side p hg hw (Ioo_subset_Icc_self ht)
    (fun _ hf _ he => d.diagram.unique hf hg ht he)

theorem strip_interior (p q : Cut) (hg : g ∈ d.fs) (hw : g.W) (ht : t ∈ Ioo 0 d.T) :
    Inside (d.back p t) (d.back q t) (g.pos t) ↔ Inside p q g.x := by
  rw [Inside, Inside, d.side_interior p hg hw ht, d.side_interior q hg hw ht]

/-- At a lower endpoint on a shock some other segment must meet it.
Thus unrelated interaction times cannot create extra shock contacts. -/
theorem shock_vertex (p : Cut) (hg : g ∈ d.fs) (hs : g.kind = .shock)
    (he : (d.exit p).x = g.pos d.T) :
    ∃ f ∈ d.fs, f ≠ g ∧ f.pos d.T = g.pos d.T := by
  by_contra hn
  have hw : g.W := by simp [Front.W, hs]
  have hi : Isolated d.fs g d.T := by
    intro f hf hpos
    by_contra hne
    exact hn ⟨f, hf, hne, hpos⟩
  exact (d.diagram.noncrossing_closed hg hw p (right_mem_Icc.mpr d.duration.le)).2
    hs d.duration hi he

/-- With no outgoing w-front choose the left side of *all* arrivals. -/
theorem default_left (p : Cut) (he : (d.exit p).x = x) (hn : ¬∃ f, d.Out x f) :
    ¬(d.exit p).passed x := by
  rintro (h | ⟨_, f, hf, hw, he', _⟩)
  · exact h.ne he.symm
  exact hn ⟨f, hf, hw, he'.trans he⟩

/-- All incoming fronts at X have identical side tests, including at a tie. -/
theorem common_side (p : Cut) (hg : e.In x g) :
    p.passed g.x ↔ p.passed x := by rw [hg.2.2]

variable {d e}

/-- The outgoing test is passed to every incoming w-front. This also
applies at cuts through an ordinary unbroken front. -/
theorem Joins.through (h : d.Joins e) (p : Cut) (hg : e.In x g) (hf : d.Out x f) :
    (d.exit p).passed g.x ↔ p.passed f.x := by
  rw [hg.2.2, ← hf.2.2]
  exact d.side p hf.1 hf.2.1 (right_mem_Icc.mpr d.duration.le)
    (fun a ha hw he => h hg ⟨ha, hw, he.trans hf.2.2⟩ hf)

/-- A strip contains either the whole interacting packet or none of it
when w-fronts arrive. -/
theorem Joins.packet (h : d.Joins e) (p q : Cut) (hg : e.In x g) :
    (∀ a, e.In x a → (Inside (d.exit p) (d.exit q) a.x ↔ Inside (d.exit p) (d.exit q) x)) ∧
    (∀ b, d.Out x b → (Inside p q b.x ↔ Inside (d.exit p) (d.exit q) x)) := by
  constructor
  · intro a ha
    rw [ha.2.2]
  · intro b hb
    rw [← hg.2.2, Inside, Inside, h.through p hg hb, h.through q hg hb]

/-- Without incoming w-fronts the two side choices at a vertex give
the very same earlier trace, including its subsequent side. -/
theorem coalesce (he : p.x = q.x) (hn : ¬∃ f, e.In p.x f) (t : ℝ) :
    e.back p t = e.back q t := by
  have hs (a : Front) (ha : a ∈ e.fs) (hw : a.W) : p.passed a.x ↔ q.passed a.x := by
    have hne : a.x ≠ p.x := fun h => hn ⟨a, ha, hw, h⟩
    simp [Cut.passed, ← he, hne]
  have htrace := e.diagram.same he hs
  unfold back
  rw [htrace]
  congr 1
  apply propext
  constructor
  · rintro ⟨a, ha, hw, he', hp⟩
    exact ⟨a, ha, hw, he', (hs a ha hw).mp hp⟩
  · rintro ⟨a, ha, hw, he', hq⟩
    exact ⟨a, ha, hw, he', (hs a ha hw).mpr hq⟩

end Slab

/-! Finite runs. Slabs are listed in the order visited going backwards.
The split cut at a break is taken on the incoming side. -/

def elapsed : List Slab → ℝ
  | [] => 0
  | d :: ds => d.T + elapsed ds

def land : List Slab → Cut → Cut
  | [], p => p
  | d :: ds, p => land ds (d.exit p)

def follow : List Slab → Cut → ℝ → Cut
  | [], p, _ => p
  | d :: ds, p, t =>
      if t < d.T then d.back p t else follow ds (d.exit p) (t - d.T)

variable {ds : List Slab} {d e : Slab}

theorem follow_start (ds : List Slab) (p : Cut) : (follow ds p 0).x = p.x := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    rw [follow, ite_eq_left d.duration]
    exact d.diagram.terminal p

theorem land_order (ds : List Slab) (h : p.Before q) : (land ds p).Before (land ds q) := by
  induction ds generalizing p q with
  | nil => exact h
  | cons d ds ih => exact ih (d.exit_order h)

/-- Lemma 3.1(iii) on a finite run. At coincidence the implication
on the right-side flags rules out a reversal of the split order. -/
theorem follow_order (ds : List Slab) (h : p.Before q) (t : ℝ) :
    (follow ds p t).Before (follow ds q t) := by
  induction ds generalizing p q t with
  | nil => exact h
  | cons d ds ih =>
    simp only [follow]
    split
    · exact d.back_order h t
    · exact ih (d.exit_order h) _

theorem follow_adjacent {r : Cut} (ds : List Slab) (h : p.Before q) (k : q.Before r)
    (t x : ℝ) :
    (Inside (follow ds p t) (follow ds r t) x ↔
      Inside (follow ds p t) (follow ds q t) x ∨ Inside (follow ds q t) (follow ds r t) x) ∧
    ¬(Inside (follow ds p t) (follow ds q t) x ∧ Inside (follow ds q t) (follow ds r t) x) :=
  adjacent (follow_order ds h t) (follow_order ds k t) x

theorem elapsed_nonneg (ds : List Slab) : 0 ≤ elapsed ds := by
  induction ds with
  | nil => exact le_rfl
  | cons d _ ih => exact add_nonneg d.duration.le ih

theorem follow_append (pre rest : List Slab) (p : Cut) (ht : 0 ≤ t) :
    follow (pre ++ rest) p (elapsed pre + t) = follow rest (land pre p) t := by
  induction pre generalizing p with
  | nil => simp [elapsed, land]
  | cons d pre ih =>
    have he : ¬d.T + elapsed pre + t < d.T := by linarith only [elapsed_nonneg pre, ht]
    rw [List.cons_append, elapsed, follow, ite_eq_right he, land, add_assoc,
      add_sub_cancel_left, ih]

theorem follow_finish (ds : List Slab) (p : Cut) : follow ds p (elapsed ds) = land ds p := by
  simpa [follow] using follow_append ds [] p le_rfl

/-- Evaluate on any open slab, retaining side information. -/
theorem follow_slab (pre rest : List Slab) (p : Cut) (ht : t ∈ Ico 0 d.T) :
    follow (pre ++ d :: rest) p (elapsed pre + t) = d.back (land pre p) t := by
  rw [follow_append _ _ _ ht.1, follow, ite_eq_left ht.2]

/-- If no w-front arrives at the terminal point, all earlier cuts are
independent of the side chosen there. -/
theorem follow_coalesce (ds : List Slab) (he : p.x = q.x) (hn : ¬∃ f, d.In p.x f) :
    follow (d :: ds) p = follow (d :: ds) q := by
  have hx : d.exit p = d.exit q := Slab.coalesce he hn d.T
  funext t
  simp only [follow, Slab.coalesce he hn t, hx]

/-- The local speed law on every slab of the concatenated curve in
that slab's elapsed time. The finite exceptional sets include the breaks. -/
theorem follow_regular (pre rest : List Slab) (p : Cut) (d : Slab) :
    ∀ᶠ t in cofinite, t ∈ Ioo 0 d.T →
      Regular d.c d.fs (fun u => (follow (pre ++ d :: rest) p (elapsed pre + u)).x) t := by
  filter_upwards [d.diagram.regular (land pre p)] with t hr
  intro ht
  have he : (fun u => (follow (pre ++ d :: rest) p (elapsed pre + u)).x) =ᶠ[𝓝 t]
      trace d.c d.fs (land pre p) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [follow_slab _ _ _ ⟨hu.1.le, hu.2⟩]
    rfl
  rcases hr ht with ⟨ha, a, h⟩ | ⟨g, hg, hk, h⟩
  · refine Or.inl ⟨?_, a, ?_⟩
    · simpa only [he.eq_of_nhds] using ha
    · simpa only [he.eq_of_nhds] using he.trans h
  · exact Or.inr ⟨g, hg, hk, he.trans h⟩

/-- Finite concatenation gives a Lipschitz curve, including across vertices. -/
theorem follow_lip (ds : List Slab) (p : Cut) : Lip (fun t => (follow ds p t).x) := by
  induction ds generalizing p with
  | nil => simpa only [follow] using Lip.const p.x
  | cons d ds ih =>
    have hi : Lip (fun t => t) := ⟨1, LipschitzWith.of_dist_le_mul (by simp)⟩
    obtain ⟨K, hK⟩ := trace_lip d.c d.fs p
    obtain ⟨L, hL⟩ := ih (d.exit p)
    have h₁ : Lip (fun t => trace d.c d.fs p (min t d.T)) :=
      ⟨_, hK.comp (hi.min (Lip.const d.T)).choose_spec⟩
    have h₂ : Lip (fun t => (follow ds (d.exit p) (max (t - d.T) 0)).x) :=
      ⟨_, hL.comp ((hi.sub (Lip.const d.T)).max (Lip.const 0)).choose_spec⟩
    have he : (fun t => (follow (d :: ds) p t).x) =
        fun t => trace d.c d.fs p (min t d.T) +
          (follow ds (d.exit p) (max (t - d.T) 0)).x - (d.exit p).x := by
      funext u
      rw [follow]
      split
      · rename_i hu
        rw [min_eq_left hu.le, max_eq_right (sub_nonpos.mpr hu.le), follow_start,
          add_sub_cancel_right]
        rfl
      · rename_i hu
        rw [min_eq_right (le_of_not_gt hu), max_eq_left (sub_nonneg.mpr (le_of_not_gt hu)),
          add_comm, show (d.exit p).x = trace d.c d.fs p d.T from rfl, add_sub_cancel_right]
    rw [he]
    exact (h₁.add h₂).sub (Lip.const _)

/-- For every w-front in the run, membership throughout its open lifetime
is exactly the test at the upper limit of the motion slab. -/
theorem follow_noncrossing (pre rest : List Slab) (p q : Cut)
    (hg : g ∈ d.fs) (hw : g.W) (ht : t ∈ Ioo 0 d.T) :
    Inside (follow (pre ++ d :: rest) p (elapsed pre + t))
      (follow (pre ++ d :: rest) q (elapsed pre + t)) (g.pos t) ↔
      Inside (land pre p) (land pre q) g.x := by
  rw [follow_slab _ _ _ ⟨ht.1.le, ht.2⟩, follow_slab _ _ _ ⟨ht.1.le, ht.2⟩]
  exact d.strip_interior _ _ hg hw ht

/-- No shock contact away from interaction times. -/
theorem follow_avoids_shock (pre rest : List Slab) (p : Cut) (hg : g ∈ d.fs)
    (hs : g.kind = .shock) (ht : t ∈ Ioo 0 d.T) :
    (follow (pre ++ d :: rest) p (elapsed pre + t)).x ≠ g.pos t := by
  rw [follow_slab _ _ _ ⟨ht.1.le, ht.2⟩]
  have hw : g.W := by simp [Front.W, hs]
  exact (d.diagram.noncrossing hg hw _ (Ioo_subset_Icc_self ht)).2 hs ht

/-- Noncrossing across a change of slab, with side choices included. -/
theorem follow_interaction (pre : List Slab) (p q : Cut) (h : d.Joins e)
    (hg : e.In x g) (hf : d.Out x f) :
    Inside (land pre p) (land pre q) f.x ↔
      Inside (land (pre ++ [d]) p) (land (pre ++ [d]) q) g.x := by
  have he (r : Cut) : land (pre ++ [d]) r = d.exit (land pre r) := by
    induction pre generalizing r with
    | nil => rfl
    | cons a pre ih => exact ih _
  rw [he, he, Inside, Inside, h.through _ hg hf, h.through _ hg hf]

/-- The curve is locally affine except at a finite set of times. -/
theorem follow_polygonal (ds : List Slab) (p : Cut) :
    ∀ᶠ t in cofinite, t ∈ Ioo 0 (elapsed ds) →
      ∃ a v : ℝ, (fun u => (follow ds p u).x) =ᶠ[𝓝 t] fun u => a - v * u := by
  induction ds generalizing p with
  | nil => simp [elapsed]
  | cons d ds ih =>
    have htend : Tendsto (fun u : ℝ => u - d.T) cofinite cofinite :=
      (show Function.Injective (fun u : ℝ => u - d.T) from
        by intro x y he; dsimp at he; linarith).tendsto_cofinite
    filter_upwards [eventually_cofinite_ne d.T, d.diagram.regular p,
      htend.eventually (ih (d.exit p))] with t ht hr hrest
    intro hi
    rw [elapsed] at hi
    rcases ht.lt_or_gt with hl | hg
    · have he : (fun u => (follow (d :: ds) p u).x) =ᶠ[𝓝 t] trace d.c d.fs p := by
        filter_upwards [gt_mem_nhds hl] with u hu
        rw [follow, ite_eq_left (show u < d.T from hu)]
        rfl
      rcases hr ⟨hi.1, hl⟩ with ⟨_, a, ha⟩ | ⟨g, _, _, ha⟩
      · exact ⟨a, _, he.trans ha⟩
      · exact ⟨g.x, g.v, he.trans ha⟩
    obtain ⟨a, v, ha⟩ := hrest ⟨sub_pos.mpr hg, by linarith only [hi.2]⟩
    refine ⟨a + v * d.T, v, ?_⟩
    have hc : Continuous (fun u : ℝ => u - d.T) := by fun_prop
    filter_upwards [lt_mem_nhds hg, (hc.tendsto t).eventually ha] with u hu huv
    rw [follow, ite_eq_right (show d.T < u from hu).not_gt]
    change (follow ds (d.exit p) (u - d.T)).x = a - v * (u - d.T) at huv
    rw [huv]
    ring

/-! Finite propagation and periodic windows. Bounding the distance travelled
allows two finite lifts to be compared before either sees a truncated end. -/

private theorem secant {y : ℝ → ℝ} {M : ℝ} (hc : Continuous y)
    (hab : a ≤ b) (hd : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt y v t ∧ |v| ≤ M) :
    |y b - y a| ≤ M * (b - a) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have hy : DifferentiableOn ℝ y (Ioo a b) :=
    fun t ht => (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope y h hc.continuousOn hy
  obtain ⟨v, hv, hM⟩ := hd u hu
  rw [hv.deriv] at he
  have hp := sub_pos.mpr h
  rw [he, abs_div, abs_of_pos hp, div_le_iff₀ hp] at hM
  exact hM

private theorem finite_secant {y : ℝ → ℝ} {M : ℝ} (hc : Continuous y)
    (hab : a ≤ b) (hd : ∀ᶠ t in cofinite, t ∈ Ioo a b → ∃ v, HasDerivAt y v t ∧ |v| ≤ M) :
    |y b - y a| ≤ M * (b - a) := by
  suffices aux : ∀ S : Set ℝ, S.Finite → ∀ l r : ℝ, l ≤ r →
      (∀ t ∈ Ioo l r, t ∉ S → ∃ v, HasDerivAt y v t ∧ |v| ≤ M) →
      |y r - y l| ≤ M * (r - l) by
    exact aux _ (show {t | ¬(t ∈ Ioo a b → ∃ v, HasDerivAt y v t ∧ |v| ≤ M)}.Finite
      from hd) a b hab (fun _ ht he => not_not.mp he ht)
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty => exact fun _ _ h he => secant hc h (fun t ht => he t ht (by simp))
  | @insert u S _ _ ih =>
    intro l r hl hr
    by_cases hu : u ∈ Ioo l r
    · have left := ih l u hu.1.le (fun t ht he => hr t
        ⟨ht.1, ht.2.trans hu.2⟩ (by simp [ht.2.ne, he]))
      have right := ih u r hu.2.le (fun t ht he => hr t
        ⟨hu.1.trans ht.1, ht.2⟩ (by simp [ht.1.ne', he]))
      calc
        _ ≤ |y r - y u| + |y u - y l| := abs_sub_le _ _ _
        _ ≤ M * (r - u) + M * (u - l) := add_le_add right left
        _ = _ := by ring
    apply ih l r hl
    intro t ht he
    have hne : t ≠ u := by rintro rfl; exact hu ht
    exact hr t ht (by simp [hne, he])

/-- Bounds for the cell speeds and the velocities of rarefaction fronts. -/
def Bounded (c M : ℝ) (fs : List Front) : Prop :=
  |c| ≤ M ∧ ∀ f ∈ fs, |f.right| ≤ M ∧ (f.kind = .rare → |f.v| ≤ M)

variable {M : ℝ}

theorem Bounded.sound_le (h : Bounded c M fs) (t x : ℝ) : |sound c fs t x| ≤ M := by
  induction fs with
  | nil => exact h.1
  | cons f fs ih =>
    rw [sound]
    split
    · exact ih ⟨h.1, fun g hg => h.2 g (List.mem_cons_of_mem _ hg)⟩
    · exact (h.2 _ (by simp)).1

theorem Diagram.travel (h : Diagram c T fs) (hb : Bounded c M fs)
    (p : Cut) (ht : t ∈ Icc 0 T) : |trace c fs p t - p.x| ≤ M * t := by
  have aux : ∀ᶠ u in cofinite, u ∈ Ioo 0 t →
      ∃ v, HasDerivAt (trace c fs p) v u ∧ |v| ≤ M := by
    filter_upwards [h.regular p] with u hu
    intro hi
    rcases hu ⟨hi.1, hi.2.trans_le ht.2⟩ with ⟨_, a, ha⟩ | ⟨g, hg, hk, he⟩
    · exact ⟨_, ha.hasDerivAt_iff.mpr (line_deriv _ _ _),
        by rw [abs_neg]; exact hb.sound_le _ _⟩
    · exact ⟨_, he.hasDerivAt_iff.mpr (line_deriv g.x g.v u),
        by rw [abs_neg]; exact (hb.2 _ hg).2 hk⟩
  simpa only [h.terminal p, sub_zero] using
    finite_secant (trace_lip c fs p).continuous ht.1 aux

private theorem intercept_eq (h : Diagram c T fs)
    (hp : ∀ g ∈ fs, g.x < p.x) : intercept fs p = p.x := by
  induction h generalizing p with
  | empty => rfl
  | @add f fs hd hadj hv ha hb hu ih =>
    rw [intercept]
    split
    · rename_i he
      have hk := f.ratio_pos hv he
      have hlt : f.x < (f.pull p).x := by
        have hl := hp f (by simp)
        unfold Front.pull
        dsimp
        rw [bend_right hl.le]
        exact lt_add_of_pos_right _ (mul_pos (inv_pos.mpr hk) (sub_pos.mpr hl))
      rw [ih (fun g hg => (ha g hg).trans_lt hlt), ← bend_right hlt.le]
      exact bend_inv hk
    · rfl

/-- Discard fronts strictly below both ends of the trace. Their only
effect is to set the sound speed of the new leftmost state. -/
theorem Diagram.drop_left {mid low : List Front} (h : Diagram c T (mid ++ low))
    (ht : t ∈ Icc 0 T) (hp : ∀ g ∈ low, g.x < p.x)
    (hy : ∀ g ∈ low, g.pos t < trace c (mid ++ low) p t) :
    trace c (mid ++ low) p t = trace (far c low) mid p t := by
  induction mid generalizing p with
  | nil =>
    rw [List.nil_append] at h hy ⊢
    rw [h.outer ht hy, intercept_eq h hp]
    rfl
  | cons f mid ih =>
    rw [List.cons_append] at h hy ⊢
    simp only [trace] at hy ⊢
    have sep (g : Front) (hg : g ∈ low) :=
      (h.separation (List.mem_append_right mid hg) ht).1
    have start (g : Front) (hg : g ∈ low) : g.x ≤ f.x := by
      cases h with
      | add _ _ _ ha => exact ha _ (List.mem_append_right mid hg)
    have hd := h.tail
    by_cases he : f.kind = .transverse
    · have hk : 0 < f.ratio := by
        cases h with | add _ _ hv => exact f.ratio_pos hv he
      simp only [he, ↓reduceIte] at hy ⊢
      have hp' : ∀ g ∈ low, g.x < (f.pull p).x := by
        intro g hg
        exact (bend_left (k := f.ratio⁻¹) (start g hg)).symm.trans_lt
          (bend_strict (inv_pos.mpr hk) (hp g hg))
      have hy' : ∀ g ∈ low, g.pos t < trace c (mid ++ low) (f.pull p) t := by
        intro g hg
        exact (bend_strict hk).lt_iff_lt.mp ((bend_left (k := f.ratio)
          (sep g hg)).trans_lt (hy g hg))
      rw [ih hd hp' hy']
    simp only [he, ↓reduceIte] at hy ⊢
    split
    · rfl
    · rename_i hn
      simp only [hn, ↓reduceIte] at hy
      rw [ih hd hp (fun g hg => (lt_min_iff.mp (hy g hg)).2)]

/-- Discard fronts strictly above both ends of the trace. -/
theorem Diagram.drop_right {high mid : List Front} (h : Diagram c T (high ++ mid))
    (hp : ∀ g ∈ high, p.x < g.x)
    (hy : ∀ g ∈ high, trace c (high ++ mid) p t < g.pos t) :
    trace c (high ++ mid) p t = trace c mid p t := by
  induction high with
  | nil => rfl
  | cons f high ih =>
    rw [List.cons_append] at h hy ⊢
    have hl := hp f (by simp)
    have ht := hy f (by simp)
    have he : trace c (f :: (high ++ mid)) p t = trace c (high ++ mid) p t := by
      rw [trace] at ht ⊢
      by_cases hw : f.kind = .transverse
      · have hk : 0 < f.ratio := by
          cases h with | add _ _ hv => exact f.ratio_pos hv hw
        have ep : f.pull p = p := by simp [Front.pull, bend_left hl.le]
        rw [ite_eq_left hw, ep] at ht ⊢
        exact bend_left ((bend_strict hk).lt_iff_lt.mp
          (ht.trans_eq (bend_left le_rfl).symm)).le
      have hn : ¬p.passed f.x := fun hs => hl.not_ge (Cut.le_of_passed hs)
      rw [ite_eq_right hw, ite_eq_right hn] at ht ⊢
      exact min_eq_right ((min_lt_iff.mp ht).resolve_left (lt_irrefl _)).le
    rw [he] at hy ⊢
    exact ih h.tail (fun g hg => hp _ (List.mem_cons_of_mem _ hg))
      (fun g hg => hy _ (List.mem_cons_of_mem _ hg))

/-- Translation on the split covering line preserves the side. -/
def Cut.next (p : Cut) : Cut := ⟨p.x + 1, p.right⟩

def Front.next (f : Front) : Front := { f with x := f.x + 1 }

@[simp] theorem Front.next_pos (f : Front) (t : ℝ) : f.next.pos t = f.pos t + 1 := by
  simp only [Front.next, Front.pos]
  ring

@[simp] theorem Cut.next_passed (p : Cut) (x : ℝ) :
    p.next.passed (x + 1) ↔ p.passed x := by simp [Cut.next, Cut.passed]

private theorem bend_next (a k y : ℝ) : bend (a + 1) k (y + 1) = bend a k y + 1 := by
  simp only [bend, add_sub_add_right_eq_sub]
  ring

theorem trace_next (c : ℝ) (fs : List Front) (p : Cut) (t : ℝ) :
    trace c (fs.map Front.next) p.next t = trace c fs p t + 1 := by
  induction fs generalizing p with
  | nil => simp only [trace, List.map_nil, Cut.next]; ring
  | cons f fs ih =>
    have hp : f.next.pull p.next = (f.pull p).next := by
      apply Cut.ext
      · exact bend_next _ _ _
      · rfl
    have hmax (x y : ℝ) : max (x + 1) (y + 1) = max x y + 1 := by
      rcases le_total x y with h | h
      · rw [max_eq_right h, max_eq_right (add_le_add_left h _)]
      · rw [max_eq_left h, max_eq_left (add_le_add_left h _)]
    have hmin (x y : ℝ) : min (x + 1) (y + 1) = min x y + 1 := by
      rcases le_total x y with h | h
      · rw [min_eq_left h, min_eq_left (add_le_add_left h _)]
      · rw [min_eq_right h, min_eq_right (add_le_add_left h _)]
    simp only [List.map_cons, trace, Front.next_pos, hp, ih,
      show f.next.kind = f.kind from rfl, show f.next.ratio = f.ratio from rfl,
      show f.next.right = f.right from rfl, show f.next.x = f.x + 1 from rfl, Cut.next_passed,
      show p.next.x - f.right * t = p.x - f.right * t + 1 by unfold Cut.next; dsimp; ring,
      bend_next, hmax, hmin]
    have hn : p.next.passed f.next.x ↔ p.passed f.x := p.next_passed f.x
    split_ifs <;> first | rfl | tauto

theorem Diagram.next (h : Diagram c T fs) : Diagram c T (fs.map Front.next) := by
  induction h with
  | empty => exact .empty
  | @add f fs hd hadj hv ha hb hu ih =>
    rw [List.map_cons]
    refine .add ih ?_ hv ?_ ?_ ?_
    · cases fs <;> exact hadj
    · intro g hg
      obtain ⟨a, he, rfl⟩ := List.mem_map.mp hg
      exact add_le_add (ha a he) le_rfl
    · intro g hg
      obtain ⟨a, he, rfl⟩ := List.mem_map.mp hg
      simpa using hb a he
    · intro g hg
      obtain ⟨a, he, rfl⟩ := List.mem_map.mp hg
      simpa only [Front.next_pos, show a.next.x = a.x + 1 from rfl,
        show f.next.x = f.x + 1 from rfl, ne_eq, add_left_inj] using hu a he

/-- The two finite lifted diagrams share a middle block. Extra fronts of
the original diagram lie below L, and extra fronts of its translate above U.
The common block starts in the same state in both diagrams. -/
structure Window (d : Slab) (L U M : ℝ) : Prop where
  speed : Bounded d.c M d.fs
  cover : ∃ mid low high : List Front,
    d.fs = mid ++ low ∧ d.fs.map Front.next = high ++ mid ∧ far d.c low = d.c ∧
    (∀ f ∈ low, ∀ u ∈ Icc 0 d.T, f.pos u < L) ∧
    (∀ f ∈ high, ∀ u ∈ Icc 0 d.T, U < f.pos u)

variable {L U : ℝ}

private def flag (fs : List Front) (p : Cut) (t y : ℝ) : Prop :=
  ∃ f ∈ fs, f.W ∧ f.pos t = y ∧ p.passed f.x

private theorem flag_next (fs : List Front) (p : Cut) (t y : ℝ) :
    flag (fs.map Front.next) p.next t (y + 1) ↔ flag fs p t y := by
  constructor
  · rintro ⟨g, hg, hw, he, hp⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact ⟨f, hf, hw, by simpa using he, (p.next_passed f.x).mp hp⟩
  · rintro ⟨f, hf, hw, he, hp⟩
    exact ⟨f.next, List.mem_map.mpr ⟨f, hf, rfl⟩, hw, by simp [he], (p.next_passed _).mpr hp⟩

/-- Unit covariance on the same finite diagram, proved using only the
geometric overlap and speed bounds. -/
theorem Window.shift (h : Window d L U M) (ht : t ∈ Icc 0 d.T)
    (hl : L ≤ p.next.x - M * t) (hu : p.next.x + M * t ≤ U) :
    d.back p.next t = (d.back p t).next := by
  obtain ⟨mid, low, high, he, he', hfar, hlo, hhi⟩ := h.cover
  have hM := (abs_nonneg _).trans h.speed.1
  have hm := mul_nonneg hM ht.1
  have hzero := left_mem_Icc.mpr d.duration.le
  have hl₀ (g : Front) (hg : g ∈ low) : g.x < p.next.x := by
    have hb := hlo g hg 0 hzero
    rw [Front.pos, mul_zero, sub_zero] at hb
    exact hb.trans_le (hl.trans (sub_le_self _ hm))
  have hu₀ (g : Front) (hg : g ∈ high) : p.next.x < g.x := by
    have hb := hhi g hg 0 hzero
    rw [Front.pos, mul_zero, sub_zero] at hb
    exact lt_of_le_of_lt ((le_add_of_nonneg_right hm).trans hu) hb
  have hl₁ : L ≤ trace d.c d.fs p.next t := by
    linarith only [hl, (abs_le.mp (d.diagram.travel h.speed p.next ht)).1]
  have hu₁ : trace d.c d.fs p t + 1 ≤ U := by
    change p.x + 1 + M * t ≤ U at hu
    linarith only [hu, (abs_le.mp (d.diagram.travel h.speed p ht)).2]
  have eq : trace d.c d.fs p.next t = trace d.c d.fs p t + 1 := by
    have h₁ := d.diagram
    have h₂ := h₁.next
    rw [he] at h₁ hl₁ ⊢
    rw [h₁.drop_left ht hl₀ (fun g hg => (hlo g hg t ht).trans_le hl₁), hfar]
    rw [← he, ← trace_next, he']
    rw [he'] at h₂
    rw [← trace_next, he'] at hu₁
    exact (h₂.drop_right hu₀ (fun g hg => hu₁.trans_lt (hhi g hg t ht))).symm
  apply Cut.ext
  · exact eq
  change flag d.fs p.next t (trace d.c d.fs p.next t) = flag d.fs p t (trace d.c d.fs p t)
  apply propext
  rw [← flag_next d.fs p, ← eq]
  rw [← eq] at hu₁
  rw [he']
  constructor
  · rintro ⟨f, hf, hw, hy, hp⟩
    rw [he, List.mem_append] at hf
    exact ⟨f, List.mem_append_right _ (hf.resolve_right (fun h' =>
      (hlo f h' t ht).not_ge (hl₁.trans hy.ge))), hw, hy, hp⟩
  · rintro ⟨f, hf, hw, hy, hp⟩
    rw [List.mem_append] at hf
    refine ⟨f, ?_, hw, hy, hp⟩
    rw [he]
    exact List.mem_append_left _ (hf.resolve_left (fun h' =>
      (hhi f h' t ht).not_ge (hy.le.trans hu₁)))

/-- A single margin for the whole finite run suffices. -/
structure Lifted (ds : List Slab) (p : Cut) (L U M : ℝ) : Prop where
  windows : ∀ d ∈ ds, Window d L U M
  lower : L ≤ p.next.x - M * elapsed ds
  upper : p.next.x + M * elapsed ds ≤ U

theorem Lifted.shift (h : Lifted ds p L U M) (ht : t ∈ Icc 0 (elapsed ds)) :
    follow ds p.next t = (follow ds p t).next := by
  induction ds generalizing p t with
  | nil => rfl
  | cons d ds ih =>
    have hw := h.windows d (by simp)
    have hM := (abs_nonneg _).trans hw.speed.1
    have hl := h.lower
    have hu := h.upper
    rw [elapsed] at hl hu ht
    have hs (r : ℝ) (hr : r ∈ Icc 0 d.T) : d.back p.next r = (d.back p r).next := by
      have he := mul_le_mul_of_nonneg_left
        (hr.2.trans (le_add_of_nonneg_right (elapsed_nonneg ds))) hM
      exact hw.shift hr (by linarith only [hl, he]) (by linarith only [hu, he])
    simp only [follow]
    split
    · rename_i ht'
      exact hs t ⟨ht.1, ht'.le⟩
    · rename_i ht'
      have he : d.exit p.next = (d.exit p).next := hs _ (right_mem_Icc.mpr d.duration.le)
      rw [he]
      apply ih
      · obtain ⟨h₁, h₂⟩ := abs_le.mp (d.diagram.travel hw.speed p (right_mem_Icc.mpr d.duration.le))
        change trace d.c d.fs p d.T - p.x ≤ _ at h₂
        change -_ ≤ trace d.c d.fs p d.T - p.x at h₁
        change L ≤ p.x + 1 - M * _ at hl
        change p.x + 1 + M * _ ≤ U at hu
        refine ⟨fun a ha => h.windows a (List.mem_cons_of_mem _ ha), ?_, ?_⟩
        · change L ≤ trace d.c d.fs p d.T + 1 - M * elapsed ds
          linarith only [hl, h₁]
        · change trace d.c d.fs p d.T + 1 + M * elapsed ds ≤ U
          linarith only [hu, h₂]
      · exact ⟨sub_nonneg.mpr (le_of_not_gt ht'), by linarith only [ht.2]⟩

/-- Lemma 3.1 and the strip convention following it. Both inequalities
are on split points, even in the case of zero width or a full period. -/
theorem Lifted.strip (h : Lifted ds p L U M) (hp : p.Before q) (hq : q.Before p.next)
    (ht : t ∈ Icc 0 (elapsed ds)) :
    (follow ds p t).Before (follow ds q t) ∧
    (follow ds q t).Before (follow ds p t).next ∧
    (follow ds q t).x - (follow ds p t).x ∈ Icc (0 : ℝ) 1 := by
  have ha := follow_order ds hp t
  have hb := follow_order ds hq t
  rw [h.shift ht] at hb
  exact ⟨ha, hb, sub_nonneg.mpr ha.1, sub_le_iff_le_add'.mpr hb.1⟩

/-- A full period includes exactly one copy of each front. A right-side
cut uses (x,x+1], a left-side cut uses [x,x+1). -/
theorem full_period (p : Cut) (x : ℝ) : ∃! k : ℤ, Inside p p.next (x + k) := by
  by_cases h : p.right
  · have e (k : ℤ) : Inside p p.next (x + k) ↔ ⌊p.x - x⌋ = k - 1 := by
      rw [Int.floor_eq_iff]
      simp only [Inside, Cut.passed, Cut.next, h, and_true, ← le_iff_lt_or_eq, not_le,
        Int.cast_sub, Int.cast_one]
      constructor
      · intro hh
        constructor <;> linarith only [hh.1, hh.2]
      · intro hh
        constructor <;> linarith only [hh.1, hh.2]
    exact ⟨⌊p.x - x⌋ + 1, (e _).mpr (by omega), fun k hk => by have := (e k).mp hk; omega⟩
  · have e (k : ℤ) : Inside p p.next (x + k) ↔ ⌈p.x - x⌉ = k := by
      rw [Int.ceil_eq_iff]
      simp only [Inside, Cut.passed, Cut.next, h, and_false, or_false, not_lt]
      constructor
      · intro hh
        constructor <;> linarith only [hh.1, hh.2]
      · intro hh
        constructor <;> linarith only [hh.1, hh.2]
    exact ⟨⌈p.x - x⌉, (e _).mpr rfl, fun k hk => ((e k).mp hk).symm⟩

theorem Lifted.full_period (h : Lifted ds p L U M) (ht : t ∈ Icc 0 (elapsed ds)) (x : ℝ) :
    ∃! k : ℤ, Inside (follow ds p t) (follow ds p.next t) (x + k) := by
  rw [h.shift ht]
  exact Backward.full_period _ _

end Backward
end PeriodicEuler
end
end
