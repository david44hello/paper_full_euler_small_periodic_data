-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StripFrame
public import PeriodicEuler.Selected
public import PeriodicEuler.WeightClose
public import PeriodicEuler.SmoothWeight

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace PeriodicEuler
open FrontConvergence Localize
variable {G : Gas} {base : State} {L : LineSolver G base} {F : RiemannSolver}
  {U : Flow} {A K : ℝ → ℝ} {s t b k c : ℝ}

namespace RunInput

variable (d : RunInput L F U A K s b k c)

theorem gap_at (bound : OneStep.Bounded d.R b k) (ht : t ∈ Icc s (s+1)) :
    Tendsto (fun n => gap 0 1 ((d.R n).profile t) (U t)) atTop (𝓝 0) := by
  have hc := zero_le_one.trans d.labels.constants.one
  have hb := d.labels.scale.pos
  have uniform : TendstoUniformlyOn (fun n τ => gap 0 1 ((d.R n).profile (s+τ)) (U (s+τ)))
      (fun _ => 0) atTop (Icc (0:ℝ) 1) := by
    refine uniform_L1 (mass := fun n τ => (d.R n).sound (s+τ))
      (paths := fun n τ => (d.R n).profile (s+τ)) d.formula d.nonneg hc
      (by positivity : 0 ≤ 2*b) d.patch d.small le_rfl ?_ d.labels.vanish
      (by simpa only [add_zero] using d.initial)
    filter_upwards [d.paths bound,bound] with n path cap
    exact ⟨path.tracking,fun τ _ => (cap _
      (Nat.le_of_lt_succ ((d.R n).stage (s+τ)).isLt)).1⟩
  have he : t-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  simpa only [add_sub_cancel] using uniform.tendsto_at he

def view (ω : State → ℝ) (w : Bool) (u : Profile) : ℝ → ℝ :=
  fun x => ω (u (if w then x else -x))

theorem weights (bound : OneStep.Bounded d.R b k) (ht : t ∈ Icc s (s+1))
    {S : Set State} {ω : State → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (lip : ∀ x ∈ S, ∀ y ∈ S, |ω x - ω y| ≤ H * dist x y)
    (exactState : ∀ x, U t x ∈ S)
    (states : ∀ᶠ n in atTop, ∀ x, (d.R n).profile t x ∈ S)
    (w : Bool) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ I : Decay.Piece, FiniteStrips.Short I →
      FiniteStrips.Close (view ω w ((d.R n).profile t)) (view ω w (U t)) I δ := by
  apply FiniteStrips.weight_close hH lip (d.exactSlice t ht).profile.bv _
    exactState states (d.gap_at bound ht) w δ hδ
  have he : t-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  filter_upwards [d.paths bound] with n path
  simpa only [add_sub_cancel] using (path.small _ he).1

end RunInput

namespace Sound
open FiniteStrips (Run Short Ends Model Limit Close)
open RunInput (view Selected)
open ArcTransfer (exactWaves rowWaves)
open OneStep (coarse)
open Decay (Piece)

variable {p : Coefficients} {w : Bool} {d : RunInput L F U A K s b k c}
  {ht : t ∈ Icc s (s+1)} {r : Tracking} {z : d.Selected t ht}

/-- Each mesh is a subsequence of the same unit-time execution that
produced the signed limits. The interpretation of the endpoints and
the test intervals is fixed before asking for an accuracy. -/
structure Sequence (p : Coefficients) (r : Tracking) (w : Bool)
    {d : RunInput L F U A K s b k c} {ht : t ∈ Icc s (s+1)} (z : d.Selected t ht) where
  ε : ℕ → ℝ
  index : ℕ → ℕ
  cofinal : Tendsto index atTop atTop
  covers : r.mesh s t = range ε
  pos : ∀ n, 0 < ε n
  vanish : Tendsto ε atTop (𝓝 0)
  frame : ∀ n, Frame p b k (r.pair p b k s t) 0 (ε n) (r.run s t (ε n))
  sample : ∀ n, Frame.Start F (U s) w (r.pair p b k s t) 0 (ε n) (r.run s t (ε n))
  initial : ∀ᵐ x : ℝ, r.initial s x
  full : ∀ᵐ x : ℝ, r.good s t x
  ends : ∀ x, r.good s t x → z.goodAt w x
  exact : ∀ I, r.exact t I = exactWaves (d.exactSlice t ht) w I
  read : ∀ I, Short I → Ends (r.good s t) I → ∀ᶠ n in atTop,
    (r.run s t (ε n)).waves I t = rowWaves (d.row (z.index (index n)) t) w I
  coeff : 3 * (d.C + d.C^3) * (coarse d.C)^2 ≤ 8 * p.C
  region : Set State
  ω : State → ℝ
  H : ℝ
  nonneg : 0 ≤ H
  lip : ∀ x ∈ region, ∀ y ∈ region, |ω x - ω y| ≤ H * dist x y
  inBox : ∀ a ∈ ({s,t} : Set ℝ), ∀ x, U a x ∈ region
  approx : ∀ a ∈ ({s,t} : Set ℝ), ∀ᶠ n in atTop, ∀ x, (d.R n).profile a x ∈ region
  weight : ∀ a ∈ ({s,t} : Set ℝ), r.weight a = view ω w (U a)
  value : ∀ a ∈ ({s,t} : Set ℝ), ∀ᶠ n in atTop,
    (r.run s t (ε n)).weight a = view ω w ((d.R (z.index (index n))).profile a)

namespace Sequence
variable (h : Sequence p r w z)
include h

theorem positive : ∀ e ∈ r.mesh s t, 0 < e := by
  rw [h.covers]
  rintro _ ⟨n,rfl⟩
  exact h.pos n

theorem fine (δ : ℝ) (hd : 0 < δ) : ∃ e ∈ r.mesh s t, e < δ := by
  obtain ⟨n,hn⟩ := (h.vanish.eventually_lt_const hd).exists
  exact ⟨_,h.covers.symm ▸ mem_range_self n,hn⟩

theorem limit (I : Piece) (hi : Short I) (he : Ends (r.good s t) I)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[r.mesh s t] 0,
      let v := (r.run s t e).waves I t
      Limit v (r.exact t I) (p.C * (2*b)^2 * v.V + δ) := by
  have le : 3 * Limits.factor d.C (coarse d.C * b) ≤ p.C * (2*b)^2 := by
    unfold Limits.factor
    linarith only [mul_le_mul_of_nonneg_right h.coeff (sq_nonneg b)]
  apply ArcTransfer.eventually_mesh h.covers.le h.positive
  have good : Ends (z.goodAt w) I := ⟨h.ends _ he.1,h.ends _ he.2⟩
  filter_upwards [h.cofinal.eventually (z.onArc w I hi good δ hd),h.read I hi he] with n hn hr
  rw [hr,h.exact]
  have hv : 0 ≤ (rowWaves (d.row (z.index (h.index n)) t) w I).V := by
    rw [rowWaves,ArcTransfer.waves_V]
    exact add_nonneg measureReal_nonneg measureReal_nonneg
  have he' := add_le_add_left (mul_le_mul_of_nonneg_right le hv) δ
  exact ⟨hn.net.trans he',hn.mass.trans (add_le_add_right he' _)⟩

theorem close (bound : OneStep.Bounded d.R b k) {a : ℝ} (ha : a ∈ ({s,t} : Set ℝ))
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[r.mesh s t] 0, ∀ I : Piece, Short I →
      Close ((r.run s t e).weight a) (r.weight a) I δ := by
  have inside : a ∈ Icc s (s+1) := by
    rcases ha with (rfl|ha)
    · exact left_mem_Icc.mpr (by linarith)
    rwa [mem_singleton_iff.mp ha]
  apply ArcTransfer.eventually_mesh h.covers.le h.positive
  have hh := d.weights bound inside h.nonneg h.lip (h.inBox _ ha) (h.approx _ ha) w δ hd
  filter_upwards [(z.increasing.tendsto_atTop.comp h.cofinal).eventually hh,h.value _ ha] with n hn hv
  rw [hv,h.weight _ ha]
  exact hn


theorem inputs (ha : A s ≤ b) (hk : K s ≤ k) (time : s < t)
    (simple : PhysicalTimes.Simple G F (U s)) :
    FiniteStrips.Inputs (r.pair p b k s t) 0 := by
  have start : s ∈ Icc s (s+1) := left_mem_Icc.mpr (by linarith)
  have noAtoms := SliceLink.noAtoms w simple (d.exactSlice s start).profile
  have bound := d.labels.bounded ha hk
  refine ⟨time,h.initial,fun _ _ => rfl,h.positive,h.fine,?_,?_,?_,h.limit⟩
  · refine eventually_mem_nhdsWithin.mono fun e he => ?_
    change e ∈ r.mesh s t at he
    rw [h.covers] at he
    obtain ⟨n,rfl⟩ := he
    exact (h.frame n).localData (h.sample n) noAtoms (fun _ => rfl)
  · intro δ hd
    exact h.close (a := s) bound (by simp) δ hd
  intro I hi _ δ hd
  exact (h.close (a := t) bound (by simp) δ hd).mono fun _ hh => hh I hi

theorem geometry (ha : A s ≤ b) (hk : K s ≤ k) (time : s < t)
    (simple : PhysicalTimes.Simple G F (U s)) :
    Geometry p (r.pair p b k s t) b k 1 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · intro i hi
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)]
    exact h.inputs ha hk time simple
  · intro i hi e he _
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    change e ∈ r.mesh s t at he
    rw [h.covers] at he
    obtain ⟨n,rfl⟩ := he
    exact (h.frame n).fields.2.2
  intro i hi e he _
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  change e ∈ r.mesh s t at he
  rw [h.covers] at he
  obtain ⟨n,rfl⟩ := he
  exact ⟨(h.frame n).fronts⟩

theorem edge (ha : A s ≤ b) (hk : K s ≤ k) (time : s < t)
    (simple : PhysicalTimes.Simple G F (U s)) :
    r.SolverEdge p b k s t F U w :=
  ⟨h.geometry ha hk time simple,h.full,fun x hx good => (h.ends x good).2 hx,
    fun I _ => by rw [h.exact,ArcTransfer.exact_net]⟩


end Sequence
end Sound
end PeriodicEuler
end
end
