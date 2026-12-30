-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PoolTips
public import PeriodicEuler.PoolClips

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace SourceSplit
open InitialBoundary (orient)
set_option autoImplicit false

/-- A strip before its terminal time. The upper edge is allowed to
become stationary at a contact. The lower edge always advances. -/
structure Band (c D : ℝ) where
  w : Bool
  stop : ℝ
  L : ℝ → ℝ
  R : ℝ → ℝ
  advance : ∀ s ∈ Ico 0 stop, ∀ t ∈ Ico 0 stop, s < t → c * (t-s) ≤ L t - L s
  width : ∀ t ∈ Ico 0 stop, R t - L t ≤ D
  limits : ∃ a b : ℝ, b-a < 2 ∧ ∀ t ∈ Ico 0 stop, a ≤ L t ∧ R t ≤ b

namespace Band
variable {c D x t v : ℝ} (d : Band c D)

def left (t : ℝ) := if t ∈ Ico 0 d.stop then (if d.w then d.L t else -d.R t) else 0
def right (t : ℝ) := if t ∈ Ico 0 d.stop then (if d.w then d.R t else -d.L t) else 0

def interior (t : ℝ) := {x : ℝ | ∃ k : ℤ, x+k ∈ Ioo (d.left t) (d.right t)}

/-- A selected incident point is in the closed strip. At a moving
upper edge equality is allowed, provided every later section is
strictly beyond that point. The stationary wall has no such hits. -/
def Seen (t y : ℝ) :=
  t ∈ Ico 0 d.stop ∧ y ∈ Icc (d.L t) (d.R t) ∧
    ∀ u ∈ Ico 0 d.stop, t < u → y < d.R u

def Hit (t x : ℝ) := ∃ k : ℤ, d.Seen t (orient d.w x + k)

theorem indices (x : ℝ) :
    ∃ shift : ℕ → ℤ, ∀ t, d.Hit t x → ∃ j < 2, d.Seen t (orient d.w x + shift j) := by
  obtain ⟨a,b,span,window⟩ := d.limits
  obtain ⟨k,assign⟩ := pool_clips (orient d.w x) a b span
  refine ⟨k,?_⟩
  rintro t ⟨l,hl⟩
  obtain ⟨lo,hi⟩ := window t hl.1
  obtain ⟨i,h,eq⟩ := assign l ⟨lo.trans hl.2.1.1,hl.2.1.2.trans hi⟩
  exact ⟨i,h,eq.symm ▸ hl⟩

def shift (x : ℝ) := (d.indices x).choose

variable {d}
theorem between {k : ℤ} (hc : 0 < c) (lt : t < v)
    (a : d.Seen t (orient d.w x + k)) (b : d.Seen v (orient d.w x + k)) :
    c * (v-t) ≤ D ∧ ∀ u ∈ Ioo t v, x ∈ d.interior u := by
  constructor
  · exact (d.advance t a.1 v b.1 lt).trans
      ((sub_le_sub (b.2.1.1.trans a.2.1.2) (le_refl (d.L t))).trans (d.width _ a.1))
  intro u hu
  have inStrip : u ∈ Ico 0 d.stop := ⟨a.1.1.trans hu.1.le,hu.2.trans b.1.2⟩
  have hL := (sub_pos.mp ((mul_pos hc (sub_pos.mpr hu.2)).trans_le
    (d.advance u inStrip v b.1 hu.2))).trans_le b.2.1.1
  have hR := a.2.2 u inStrip hu.1
  unfold interior left right
  simp only [ite_eq_left inStrip,mem_ofPred_eq]
  cases hw : d.w
  · rw [hw] at hL hR
    refine ⟨-k,?_⟩
    simp only [orient,Bool.false_eq_true,ite_false,mem_Ioo,Int.cast_neg] at hL hR ⊢
    constructor <;> linarith only [hL,hR]
  rw [hw] at hL hR
  exact ⟨k,hL,hR⟩

end Band

/-- Two indices per contact per strip. The first and last selected
hits are the two tips. A singleton uses only one tip. -/
structure Passage (n : ℕ) (time : ℕ → ℝ) (hits : Finset ℕ) where
  lo : ℝ
  hi : ℝ
  tip : Bool → ℕ
  ordered : lo ≤ hi
  covers : ∀ i ∈ hits, (lo < time i ∧ time i < hi) ∨ ∃ side, tip side = i
  endpoints : lo < hi → tip false ∈ hits ∧ tip true ∈ hits ∧
    time (tip false) = lo ∧ time (tip true) = hi
  valid : ∀ side, tip side = n ∨ tip side ∈ hits
  unique : tip false = tip true → hits = ∅

def passage {n : ℕ} {time : ℕ → ℝ} {hits : Finset ℕ}
    (sub : hits ⊆ Finset.range n) (inj : InjOn time hits) : Passage n time hits :=
  Classical.choice (by
    obtain ⟨l,r,tag,h⟩ := pool_tips n time hits sub inj
    exact ⟨l,r,tag,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩)

theorem Passage.control {n : ℕ} {time : ℕ → ℝ} {hits : Finset ℕ} (h : Passage n time hits)
    {c D : ℝ} (band : Band c D) (hc : 0 < c) (hD : 0 ≤ D) (x : ℝ) (k : ℤ)
    (loc : ∀ i ∈ hits, band.Seen (time i) (orient band.w x + k)) :
    c * max (h.hi - h.lo) 0 ≤ D ∧ ∀ u ∈ Ioo h.lo h.hi, x ∈ band.interior u := by
  rw [max_eq_left (sub_nonneg.mpr h.ordered)]
  rcases h.ordered.eq_or_lt with e|lt
  · simp [e,hD]
  obtain ⟨l,r,tl,tr⟩ := h.endpoints lt
  exact Band.between hc lt (tl ▸ loc _ l) (tr ▸ loc _ r)

end SourceSplit

end PeriodicEuler
end
end
