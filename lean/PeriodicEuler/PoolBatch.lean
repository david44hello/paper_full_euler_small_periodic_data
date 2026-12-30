-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageRows
public import PeriodicEuler.LongBudget

@[expose] public section
noncomputable section
namespace PeriodicEuler
set_option autoImplicit false

namespace Dense.Run
variable {ι : Type*}

/-- Change the families admitted to the mass estimate, keeping each strip fixed. -/
def redistribute (v : Dense.Run ι) (P : Finset ι → Prop) (empty : P ∅)
    (mass : ∃ A : ℝ, ∀ J, P J → ∑ j ∈ J, (v.V j + v.S j) ≤ A) : Dense.Run ι :=
  { v with disjoint := P, empty := empty, mass := mass }

variable (s : Dense.Scale) (d D V S : ι → ℝ) (width_nonneg : ∀ j, 0 ≤ D j)
    (short : ∀ j, D j ≤ s.L * (d j + s.c₀ / s.B * (V j + S j + s.ε)))

/-- Before proving the family mass bound, allow only the empty family. -/
def temporary : Dense.Run ι where
  toScale := s
  d := d
  D := D
  V := V
  S := S
  disjoint J := J = ∅
  empty := rfl
  mass := by
    refine ⟨0, ?_⟩
    rintro J rfl
    simp
  width_nonneg := width_nonneg
  short := short

include width_nonneg short in
theorem exists_temporary :
    ∃ v : Dense.Run ι, v.toScale = s ∧ v.d = d ∧ v.D = D ∧ v.V = V ∧ v.S = S ∧
      ∀ J, v.disjoint J ↔ J = ∅ :=
  ⟨temporary s d D V S width_nonneg short, rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl⟩

end Dense.Run

section
variable {ι : Type*} {v : Dense.Run ι} (P : Finset ι → Prop) (empty : P ∅)
    (mass : ∃ A : ℝ, ∀ J, P J → ∑ j ∈ J, (v.V j + v.S j) ≤ A)

/-- Keep the original cut and packet allocation on the same set of labels. -/
def LongBudget.Sections.reuse {s : LongBudget.Sample v.ε} {I : Finset ι}
    (a : LongBudget.Sections v s I) :
    LongBudget.Sections (v.redistribute P empty mass) s I :=
  ⟨a.f, a.cut, a.apart, a.initial, a.width, a.read⟩

/-- A reading uses only the strip at the given label, in the very same scene. -/
theorem Compete.Scene.Reads.reuse {ℓ : Type*} {w : SourceSplit.Window ι ℓ}
    {d : Compete.Scene w} {j : ι} {f : Bool} (h : d.Reads v j f) :
    d.Reads (v.redistribute P empty mass) j f :=
  ⟨h.toLocal, h.size, h.initial, h.source⟩

end

namespace SourceSplit.Survey
variable {ι : Type} {v : Dense.Run ι} (P : Finset ι → Prop) (empty : P ∅)
    (mass : ∃ A : ℝ, ∀ J, P J → ∑ j ∈ J, (v.V j + v.S j) ≤ A)
    {D : PrefixLink.CrossingGeometry.Diagram} {n : ℕ} {m : ℝ} {J : Finset ι}
    (a : Survey D n m v J)

/-- Keep the assigned strips and their bands, including all incidence data. -/
def reuse : Survey D n m (v.redistribute P empty mass) J :=
  ⟨a.r, a.time, a.edit, a.P, a.source, a.cuts, a.band, a.apart, a.incident⟩

theorem window_reuse (lay : D.Layout n) (tag : ι) (A K C H : ℝ) :
    (a.reuse P empty mass).window lay tag A K C H = a.window lay tag A K C H :=
  rfl

end SourceSplit.Survey
end PeriodicEuler
end
end
