-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WallLocal
public import PeriodicEuler.PassageTests

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle.Driver.End.PoolFrame
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (a : PoolFrame z b) (w : Bool)
    {ι : Type} {v : Dense.Run ι} {J : Finset ι} {c : ℝ}
    (family : ι → Bool) (shape : ι → Compete.End)
    (g : SourceSplit.Survey z.drawing a.n c v J)
    (tag : ι) (A K C H : ℝ)

local notation "W" => g.window (z.prefix_layout a.s b) tag A K C H
local notation "S" => a.scene family shape g tag A K C H

/-- Every physical edit gives a point end, even when no contact arrives. -/
theorem edit_valid (i : ℕ) (hi : i < a.n) :
    a.Valid w (Compete.End.point (Int.fract (z.drawing.site i)) (g.r.time i)) := by
  rw [g.time i hi]
  let e : z.PrefixIndex a.s b := ⟨i,hi⟩
  exact ⟨a.q.pool_passage_good a.start a.hb a.small w a.s _ e e le_rfl,
    ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
    fun lt => (lt_irrefl (z.drawing.time (i+1)) lt).elim⟩

/-- Both hits give mesh dates. The first edit witnesses the incoming contact. -/
theorem segment_valid {l : ℝ} {i k : ℕ} (hi : i ∈ (W).hits l) (hk : k ∈ (W).hits l)
    (lt : g.r.time i < g.r.time k) :
    a.Valid w ⟨l,g.r.time i,g.r.time k⟩ := by
  have first : i < a.n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have last : k < a.n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  obtain ⟨rfl,contact⟩ := (g.hit (z.prefix_layout a.s b) tag A K C H i first l).mp hi
  rw [g.time i first,g.time k last] at lt ⊢
  let e : z.PrefixIndex a.s b := ⟨i,first⟩
  obtain ⟨time,site⟩ := a.stamp e
  refine ⟨?_,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,fun _ => ⟨e,time.symm,site.symm,contact⟩⟩
  exact (a.q.asPool a.start a.hb a.small).good w
    (a.q.pool_prefix_mem a.start a.hb a.small w a.s first)
    (a.q.pool_prefix_mem a.start a.hb a.small w a.s last) lt.le

/-- Labels reading all valid ends supply every point and contact comparison. -/
theorem provides (accepts : (S).Accepts v)
    (all : ∀ w E, a.Valid w E → ∃ r, shape r = E ∧ (S).Reads v r w) :
    Division.Provides S v where
  accepts := accepts
  point i hi w := all w _ (a.edit_valid w g i hi)
  segment _ _ _ hi _ hk lt w := all w _ (a.segment_valid w g tag A K C H hi hk lt)

end Cycle.Driver.End.PoolFrame
end PeriodicEuler
end
end
