-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Width

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

private def CutGridFor (s b : ℝ) (E : Set ℝ) : Prop :=
  ∃ g : Width.Grid s b, (∀ i < g.size, g.cut i < g.cut (i+1)) ∧
    (∀ i < g.size, ∀ x ∈ g.cell i, x ∉ E) ∧
    (∀ i < g.size, i ≠ 0 → g.cut i ∈ E)

private theorem cutGrid_empty {s b : ℝ} (hsb : s < b) :
    CutGridFor s b ∅ := by
  let f : ℕ → ℝ := fun i => if i = 0 then s else b
  have hm : Monotone f := by
    intro i j hij
    by_cases hj : j = 0
    · have he : i = j := by omega
      exact le_of_eq (congrArg f he)
    · by_cases hi : i = 0
      · simpa [f, hi, hj] using hsb.le
      · simp [f, hi, hj]
  let g : Width.Grid s b :=
    { size := 1
      cut := f
      mono := hm
      first := by simp [f]
      last := by simp [f] }
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i hi
    change i < 1 at hi
    have he : i = 0 := by omega
    subst i
    simpa [g, f] using hsb
  · intro i hi x hx
    simp
  · intro i hi hne
    change i < 1 at hi
    omega

private theorem cutGrid_insert_outside {s b a : ℝ} {E : Set ℝ}
    (h : CutGridFor s b E) (ha : a ≤ s ∨ b ≤ a) :
    CutGridFor s b (insert a E) := by
  obtain ⟨g, hstrict, hcell, hcut⟩ := h
  refine ⟨g, hstrict, ?_, ?_⟩
  · intro i hi x hx hmem
    rcases Set.mem_insert_iff.mp hmem with he | he
    · subst x
      change g.cut i < a ∧ a < g.cut (i+1) at hx
      have hsa : s < a := calc
        s = g.cut 0 := g.first.symm
        _ ≤ g.cut i := g.mono (Nat.zero_le i)
        _ < a := hx.1
      have hab : a < b := calc
        a < g.cut (i+1) := hx.2
        _ ≤ g.cut g.size := g.mono (by omega)
        _ = b := g.last
      rcases ha with ha | ha
      · exact (not_lt_of_ge ha) hsa
      · exact (not_lt_of_ge ha) hab
    · exact hcell i hi x hx he
  · intro i hi hne
    exact Set.mem_insert_iff.mpr (Or.inr (hcut i hi hne))

private theorem cutGrid_join {s t b : ℝ} {E : Set ℝ}
    (ht : t ∈ E) (hl : CutGridFor s t E) (hr : CutGridFor t b E) :
    CutGridFor s b E := by
  obtain ⟨l, lstrict, lcell, lcut⟩ := hl
  obtain ⟨r, rstrict, rcell, rcut⟩ := hr
  let f : ℕ → ℝ := fun i =>
    if i < l.size then l.cut i else r.cut (i - l.size)
  have fr (i : ℕ) (hi : l.size ≤ i) :
      f i = r.cut (i - l.size) := by
    simp only [f, ite_eq_right (not_lt.mpr hi)]
  have fl (i : ℕ) (hi : i ≤ l.size) :
      f i = l.cut i := by
    rcases lt_or_eq_of_le hi with h | h
    · simp only [f, ite_eq_left h]
    · subst i
      rw [fr l.size le_rfl, Nat.sub_self, r.first, l.last]
  have fm : Monotone f := by
    intro i j hij
    rcases le_total j l.size with hj | hj
    · rw [fl i (hij.trans hj), fl j hj]
      exact l.mono hij
    · rcases le_total l.size i with hi | hi
      · rw [fr i hi, fr j hj]
        exact r.mono (Nat.sub_le_sub_right hij l.size)
      · rw [fl i hi, fr j hj]
        calc
          l.cut i ≤ l.cut l.size := l.mono hi
          _ = t := l.last
          _ = r.cut 0 := r.first.symm
          _ ≤ r.cut (j - l.size) := r.mono (Nat.zero_le _)
  have hlast : f (l.size + r.size) = b := by
    rw [fr (l.size + r.size) (by omega),
      show l.size + r.size - l.size = r.size by omega]
    exact r.last
  let g : Width.Grid s b :=
    { size := l.size + r.size
      cut := f
      mono := fm
      first := (fl 0 (Nat.zero_le _)).trans l.first
      last := hlast }
  have pieces (i : ℕ) (hi : i < l.size + r.size) :
      f i < f (i+1) ∧
      ∀ x ∈ Ioo (f i) (f (i+1)), x ∉ E := by
    by_cases h : i < l.size
    · rw [fl i h.le, fl (i+1) (by omega)]
      exact ⟨lstrict i h, lcell i h⟩
    · have hj : i - l.size < r.size := by omega
      rw [fr i (by omega), fr (i+1) (by omega),
        show i + 1 - l.size = i - l.size + 1 by omega]
      exact ⟨rstrict (i - l.size) hj, rcell (i - l.size) hj⟩
  refine ⟨g, fun i hi => (pieces i hi).1,
    fun i hi => (pieces i hi).2, ?_⟩
  intro i hi hne
  change i < l.size + r.size at hi
  change f i ∈ E
  rcases lt_trichotomy i l.size with h | h | h
  · rw [fl i h.le]
    exact lcut i h hne
  · subst i
    rw [fl l.size le_rfl, l.last]
    exact ht
  · rw [fr i h.le]
    exact rcut (i - l.size) (by omega) (by omega)

private theorem cutGrid_finite {E : Set ℝ} (fin : E.Finite) :
    ∀ s b : ℝ, s < b → CutGridFor s b E := by
  classical
  induction E, fin using Set.Finite.induction_on with
  | empty =>
    intro s b hsb
    exact cutGrid_empty hsb
  | @insert a E _ _ ih =>
    intro s b hsb
    rcases lt_or_ge s a with hsa | has
    · rcases lt_or_ge a b with hab | hba
      · exact cutGrid_join (t := a) (by simp)
          (cutGrid_insert_outside (ih s a hsa) (Or.inr le_rfl))
          (cutGrid_insert_outside (ih a b hab) (Or.inl le_rfl))
      · exact cutGrid_insert_outside (ih s b hsb) (Or.inr hba)
    · exact cutGrid_insert_outside (ih s b hsb) (Or.inl has)

/-- All interior cuts are drawn from the supplied finite set. -/
theorem Width.Grid.refine {s b : ℝ} (lt : s < b) {E : Set ℝ} (fin : E.Finite) :
    ∃ g : Width.Grid s b, (∀ i < g.size, g.cut i < g.cut (i+1)) ∧
      (∀ i < g.size, ∀ x ∈ g.cell i, x ∉ E) ∧
      (∀ i < g.size, i ≠ 0 → g.cut i ∈ E) := by
  exact cutGrid_finite fin s b lt

end PeriodicEuler
end
end
