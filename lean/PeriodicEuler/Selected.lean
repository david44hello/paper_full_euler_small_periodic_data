-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ArcTransfer
public import PeriodicEuler.MeshIndex
public import PeriodicEuler.RestartRun

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace RunInput
open FiniteStrips (Limit Short Ends)
open OneStep (coarse)
open ArcTransfer

variable {G : Gas} {base : State} {L : Localize.LineSolver G base} {F : RiemannSolver}
  {U : Flow} {A K : ℝ → ℝ} {s b l c t : ℝ}
  (d : RunInput L F U A K s b l c)

/-- A single subsequence of the same front tracking rows. Its good
points work for both orientations in all lifts, and exclude the
negative atoms of the actual solver. -/
structure Selected (t : ℝ) (ht : t ∈ Icc s (s+1)) where
  index : ℕ → ℕ
  increasing : StrictMono index
  points : Set ℝ
  full : ∀ᵐ x : ℝ, x ∈ points
  cuts : AllCuts (d.exactSlice t ht) (fun n => d.row (index n) t) points
    (3 * Limits.factor d.C (coarse d.C * b))

theorem selected (ha : A s ≤ b) (hk : K s ≤ l) :
    ∀ᵐ t : ℝ, ∀ ht : t ∈ Icc s (s+1), Nonempty (d.Selected t ht) := by
  filter_upwards [d.intervals (d.labels.bounded ha hk)] with t h
  intro ht
  obtain ⟨τ,hτ,g,hg,cuts⟩ := h ht
  exact ⟨τ,hτ,g,hg,cuts⟩

namespace Selected
open Sound.SliceLink

variable {d} {ht : t ∈ Icc s (s+1)} (z : d.Selected t ht)

def goodAt (w : Bool) (x : ℝ) :=
  x ∈ good z.points ∧
    (x ∈ Ioc (0:ℝ) 1 → (wave w (F.sounds (U t))).toJordanDecomposition.negPart {project w x} = 0)

theorem all (w : Bool) : ∀ᵐ x : ℝ, z.goodAt w x :=
  (good_ae z.full).and (ae_clear w _)

theorem onArc (w : Bool) (I : Decay.Piece) (hi : Short I) (he : Ends (z.goodAt w) I)
    (δ : ℝ) (hd : 0 < δ) : ∀ᶠ n in atTop,
    let v := rowWaves (d.row (z.index n) t) w I
    Limit v (exactWaves (d.exactSlice t ht) w I)
      (3 * Limits.factor d.C (coarse d.C * b) * v.V + δ) :=
  z.cuts.limits w I hi ⟨he.1.1,he.2.1⟩ δ hd

theorem terminal {r : Sound.Tracking} (w : Bool)
    (ends : r.good s t = z.goodAt w)
    (observed : ∀ I, r.exact t I = exactWaves (d.exactSlice t ht) w I) :
    r.SolverSlice F U w s t := by
  refine ⟨by rw [ends]; exact z.all w,?_,?_⟩
  · rw [ends]
    exact fun _ hx h => h.2 hx
  intro I _
  rw [observed,exact_net]

/-- The relabeling of the mesh need not preserve any finite prefix.
The only size requirement is that all run estimates be paid at that
mesh, which may be coarser than the original tracking tolerances. -/
theorem limits (w : Bool) {X : FiniteStrips.Model} {i : ℕ} {ε : ℕ → ℝ}
    (coeff : 3 * Limits.factor d.C (coarse d.C * b) ≤ X.C * X.A^2)
    (cover : X.mesh i ⊆ range ε) (pos : ∀ e ∈ X.mesh i, 0 < e)
    (ends : ∀ x, X.good (i+1) x → z.goodAt w x)
    (exact_id : ∀ I, Short I → Ends (X.good (i+1)) I →
      X.exact (i+1) I = exactWaves (d.exactSlice t ht) w I)
    (row_id : ∀ I, Short I → Ends (X.good (i+1)) I → ∀ᶠ n in atTop,
      (X.run i (ε n)).waves I (X.T (i+1)) = rowWaves (d.row (z.index n) t) w I) :
    ∀ I, Short I → Ends (X.good (i+1)) I → ∀ δ > 0,
      ∀ᶠ e in 𝓝[X.mesh i] 0,
        let v := (X.run i e).waves I (X.T (i+1))
        Limit v (X.exact (i+1) I) (X.C * X.A^2 * v.V + δ) :=
  z.cuts.model_limits w coeff cover pos (fun x h => (ends x h).1) exact_id row_id

end Selected
end RunInput
end PeriodicEuler
end
end
