-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StartSection

@[expose] public section
noncomputable section
open Set Filter
namespace PeriodicEuler
open Width Localize
set_option autoImplicit false

namespace UnitRuns.Full.EndPoint

/-- An interval missing the interior cuts lies in one cell, even if some
of the cuts are repeated. -/
private theorem between_cuts {a b l r : ℝ} (g : Grid a b) (lo : a ≤ l) (lt : l < r)
    (hi : r ≤ b) (clear : ∀ i < g.size, i ≠ 0 → g.cut i ∉ Ioo l r) :
    ∃ j : Fin g.size, Ioo l r ⊆ g.cell j := by
  suffices ∀ i ≤ g.size, r ≤ g.cut i → ∃ j : Fin g.size, Ioo l r ⊆ g.cell j from
    this _ le_rfl (hi.trans g.last.ge)
  intro i
  induction i with
  | zero =>
    intro _ h
    exact (lt.not_ge (h.trans (g.first.le.trans lo))).elim
  | succ i ih =>
    intro hsize h
    rcases le_or_gt (g.cut i) l with left | left
    · exact ⟨⟨i,hsize⟩,Ioo_subset_Ioo left h⟩
    have ne : i ≠ 0 := fun e => left.not_ge (e ▸ g.first.le.trans lo)
    exact ih (Nat.le_of_succ_le hsize) (le_of_not_gt fun bad => clear i hsize ne ⟨left,bad⟩)

/-- If the gap between two tracks has nonzero slope, its hits on the
integer lattice form a finite set. With zero slope every hit persists. -/
private theorem affine_hits {l r : ℝ} {f g : ℝ → ℝ} (c v : ℝ)
    (line : ∀ u ∈ Ioo l r, f u - g u = c + v*u) :
    ∀ᶠ u in cofinite, u ∈ Ioo l r → ∀ k : ℤ, f u = g u + k →
      ∀ z ∈ Ioo l r, f z = g z + k := by
  by_cases hv : v = 0
  · subst v
    refine Eventually.of_forall fun u hu k hit z hz => sub_eq_iff_eq_add'.mp ?_
    simpa only [line z hz,line u hu,zero_mul] using (sub_eq_iff_eq_add'.mpr hit)
  let gap (u : ℝ) := c + v*u
  have bound := isCompact_Icc.image (s := Icc l r) (show Continuous gap by unfold gap; fun_prop)
  obtain ⟨a,ha⟩ := bound.bddBelow
  obtain ⟨b,hb⟩ := bound.bddAbove
  have fin := (Set.finite_Icc ⌈a⌉ ⌊b⌋).image (fun k : ℤ => ((k : ℝ) - c) / v)
  filter_upwards [fin.eventually_cofinite_notMem] with u avoid
  intro hu k hit
  have eq : gap u = k := (line u hu).symm.trans (sub_eq_iff_eq_add'.mpr hit)
  have mem : (k : ℝ) ∈ gap '' Icc l r := ⟨u,Ioo_subset_Icc_self hu,eq⟩
  exfalso
  apply avoid
  refine ⟨k,⟨Int.ceil_le.mpr (ha mem),Int.le_floor.mpr (hb mem)⟩,?_⟩
  dsimp only
  rw [← eq]
  unfold gap
  rw [add_sub_cancel_left,mul_comm v u,mul_div_cancel_right₀ _ hv]

private theorem fixed_order {l r : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (tie : ∀ u ∈ Ioo l r, f u = g u → ∀ z ∈ Ioo l r, f z = g z) :
    (∀ u ∈ Ioo l r, g u < f u) ∨ (∀ u ∈ Ioo l r, f u < g u) ∨
      (∀ u ∈ Ioo l r, f u = g u) := by
  by_cases gt : ∀ u ∈ Ioo l r, g u < f u
  · exact .inl gt
  by_cases lt : ∀ u ∈ Ioo l r, f u < g u
  · exact .inr (.inl lt)
  push Not at gt lt
  obtain ⟨u,hu,le⟩ := gt
  obtain ⟨v,hv,ge⟩ := lt
  obtain ⟨z,hz,eq⟩ := isPreconnected_Ioo.intermediate_value₂ hu hv
    hf.continuousOn hg.continuousOn le ge
  exact .inr (.inr (tie z hz eq))

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    {p : h.EndPoint n e} {w : Bool} {x y : ℝ} {E : Set ℝ}

/-- No extra cuts are needed to stay in a single forward flight. Every
interior cut of the division is a ticket time and the slot is ordinary. -/
theorem Partition.forward_cell (a : p.Partition w x y E) {d : ℕ} (hd : d < a.grid.size)
    (pos : a.grid.cut d < a.grid.cut (d+1)) :
    ∃ j : Fin p.division.grid.size, ∀ u ∈ a.grid.cell d, u-t ∈ p.division.grid.cell j := by
  have lo := a.grid.first.ge.trans (a.grid.mono (Nat.zero_le d))
  have hi := (a.grid.mono hd).trans a.grid.last.le
  obtain ⟨j,sub⟩ := between_cuts p.division.grid (sub_nonneg.mpr lo)
    (sub_lt_sub_right pos t) (sub_le_sub hi le_rfl) (by
      intro i hsize ne bad
      have mem : t + p.division.grid.cut i ∈ a.grid.cell d :=
        ⟨sub_lt_iff_lt_add'.mp bad.1,lt_sub_iff_add_lt'.mp bad.2⟩
      have clear := (a.ordinary hd mem).2
      rw [add_sub_cancel_left] at clear
      exact clear (p.division.hit i hsize ne))
  exact ⟨j,fun u hu => sub ⟨sub_lt_sub_right hu.1 t,sub_lt_sub_right hu.2 t⟩⟩

/-- A single interior time determines the cell uniquely. -/
theorem Partition.forward_cell_unique (a : p.Partition w x y E) {d : ℕ} (hd : d < a.grid.size)
    (pos : a.grid.cut d < a.grid.cut (d+1)) :
    ∃! j : Fin p.division.grid.size, ∀ u ∈ a.grid.cell d, u-t ∈ p.division.grid.cell j := by
  obtain ⟨j,hj⟩ := a.forward_cell hd pos
  obtain ⟨u,hu⟩ := Set.nonempty_Ioo.mpr pos
  refine ⟨j,hj,?_⟩
  intro i hi
  have left := hi u hu
  have right := hj u hu
  apply Fin.ext
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact right.1.not_ge (left.2.le.trans (p.division.grid.mono lt))
  · exact left.1.not_ge (right.2.le.trans (p.division.grid.mono lt))

private def track (p : h.EndPoint n e) (w : Bool) (j : Fin p.division.grid.size) (i : ℕ)
    (u : ℝ) : ℝ :=
  if w then (p.division.cell j).coord i (u-t) else -(p.division.cell j).coord i (u-t)

private theorem track_line (p : h.EndPoint n e) (w : Bool) (j : Fin p.division.grid.size) (i : ℕ) :
    ∃ a v : ℝ, ∀ u, track p w j i u = a + v*u := by
  let c := p.division.cell j
  refine ⟨track p w j i 0,if w then c.f.v i else -c.f.v i,?_⟩
  intro u
  cases w <;> simp only [track,c,Cycle.Driver.End.Cell.coord,Bool.false_eq_true,ite_false,ite_true] <;>
    ring

/-- Test both boundaries against every live label, extending each cell's
coordinate affinely so that no choice of a common grid is needed here. -/
private def Partition.persistent (a : p.Partition w x y E) (u : ℝ) : Prop :=
  ∀ d : Fin a.grid.size, ∀ j : Fin p.division.grid.size, ∀ z ∈ ({x,y} : Set ℝ),
    ∀ i ∈ (p.division.cell j).f.F.labels, u ∈ a.grid.cell d → ∀ k : ℤ,
      p.curve w u z = track p w j i u + k →
      ∀ v ∈ a.grid.cell d, p.curve w v z = track p w j i v + k

private theorem Partition.persistent_cofinite (a : p.Partition w x y E) :
    ∀ᶠ u in cofinite, a.persistent u := by
  unfold persistent
  refine eventually_all.mpr fun d => eventually_all.mpr fun j =>
    (eventually_all_finite (Set.toFinite ({x,y} : Set ℝ))).mpr fun z hz =>
    (eventually_all_finset _).mpr fun i _ => ?_
  by_cases pos : a.grid.cut d < a.grid.cut (d.val+1)
  · have line : ∃ c v : ℝ, EqOn (fun u => p.curve w u z) (fun u => c + v*u)
        (Icc (a.grid.cut d) (a.grid.cut (d.val+1))) := by
      rcases Set.mem_insert_iff.mp hz with rfl | hy
      · exact (a.affine d d.isLt pos).1
      rw [Set.mem_singleton_iff.mp hy]
      exact (a.affine d d.isLt pos).2
    obtain ⟨c,v,eq⟩ := line
    obtain ⟨b,r,phys⟩ := track_line p w j i
    refine affine_hits (f := fun u => p.curve w u z) (g := track p w j i) (c-b) (v-r) ?_
    intro u hu
    have he : p.curve w u z = c + v*u := eq (Ioo_subset_Icc_self hu)
    rw [he,phys]
    ring
  exact Eventually.of_forall fun u hu => (pos (hu.1.trans hu.2)).elim

/-- On one open slot, use the same forward cell for both boundaries and
all integer copies. The order is fixed separately for each comparison. -/
def StripOrder (p : h.EndPoint n e) (w : Bool) (x y : ℝ) (I : Set ℝ) : Prop :=
  ∃ j : Fin p.division.grid.size, (∀ u ∈ I, u-t ∈ p.division.grid.cell j) ∧
    ∀ z ∈ ({x,y} : Set ℝ), ∀ i ∈ (p.division.cell j).f.F.labels, ∀ k : ℤ,
      let q := fun u => (if w then (p.division.cell j).coord i (u-t)
                         else -(p.division.cell j).coord i (u-t)) + k
      (∀ u ∈ I, q u < p.curve w u z) ∨ (∀ u ∈ I, p.curve w u z < q u) ∨
        (∀ u ∈ I, p.curve w u z = q u)

/-- Include the interior cuts of the first partition and the isolated hits
modulo one on its affine pieces, together with any prescribed finite set. -/
theorem strip_breaks_with (p : h.EndPoint n e) (w : Bool) (x y : ℝ) {F : Set ℝ} (fin : F.Finite) :
    ∃ E : Set ℝ, E.Finite ∧ F ⊆ E ∧ ∀ (a : p.Partition w x y E), ∀ d < a.grid.size,
      a.grid.cut d < a.grid.cut (d+1) → p.StripOrder w x y (a.grid.cell d) := by
  obtain ⟨first⟩ := p.partition w x y finite_empty
  let cuts := range (fun d : Fin first.grid.size => first.grid.cut d)
  have fc : cuts.Finite := finite_range _
  let bad := {u | ¬first.persistent u}
  have fb : bad.Finite := eventually_cofinite.mp first.persistent_cofinite
  refine ⟨F ∪ (cuts ∪ bad),fin.union (fc.union fb),subset_union_left,?_⟩
  intro a d hd pos
  obtain ⟨j,cell⟩ := a.forward_cell hd pos
  have lo := a.grid.first.ge.trans (a.grid.mono (Nat.zero_le d))
  have hi := (a.grid.mono hd).trans a.grid.last.le
  obtain ⟨r,sub⟩ := between_cuts first.grid lo pos hi (by
    intro i hi _ mem
    exact (a.clear d hd _ mem).2 (.inr (.inl ⟨⟨i,hi⟩,rfl⟩)))
  refine ⟨j,cell,?_⟩
  intro z hz i hi k
  have hf : Continuous (fun u => p.curve w u z) :=
    (PeriodicLift.curve_lip (p.division.slabs w) 0 e z).continuous
  have hg : Continuous (fun u => track p w j i u + k) := by
    obtain ⟨b,v,line⟩ := track_line p w j i
    simp only [line]
    fun_prop
  refine fixed_order hf hg ?_
  intro u hu hit v hv
  have good : first.persistent u :=
    not_not.mp fun bad => (a.clear d hd u hu).2 (.inr (.inr bad))
  exact good r j z hz i hi (sub hu) k hit v (sub hv)

/-- A finite set of strip breakpoints for arbitrary terminal positions. -/
theorem strip_breaks (p : h.EndPoint n e) (w : Bool) (x y : ℝ) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ (a : p.Partition w x y E), ∀ d < a.grid.size,
      a.grid.cut d < a.grid.cut (d+1) → p.StripOrder w x y (a.grid.cell d) := by
  obtain ⟨E,fin,_,order⟩ := p.strip_breaks_with w x y finite_empty
  exact ⟨E,fin,order⟩

end UnitRuns.Full.EndPoint

end PeriodicEuler
end
end
