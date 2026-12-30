-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PointBand
public import PeriodicEuler.PoolSuffix
public import PeriodicEuler.SlabRegular
public import PeriodicEuler.SlabUnique
public import PeriodicEuler.AffineCell
public import PeriodicEuler.CutGrid
public import PeriodicEuler.SlotRare

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open Backward
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {f : Profile}
    {p : Sampling.Plan m.F f} {n : ℕ} {d : Driver m p n} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (w : Bool) (i : ℕ)

/-- Keep the terminal side and remove the terminal integer only once. -/
theorem split_follow (P : Cut) {t : ℝ} (ht : t ≤ q.date i) :
    (q.pointSplit w i t P).x =
      (follow ((q.slabs w).drop i) ⟨Int.fract P.x, P.right⟩ (q.date i - t)).x + ⌊P.x⌋ := by
  simp only [pointSplit, PeriodicLift.split, AssignedStrips.shift,
    PeriodicLift.walk_x _ _ (sub_nonneg.mpr ht)]

/-- The window for testing the row is independent of the starting level. -/
theorem split_normalized_mem (P : Cut) {t : ℝ} (ht : t ∈ Icc 0 (q.date i)) :
    (q.pointSplit w i t P).x - ⌊P.x⌋ ∈ Icc (-m.J) (1 + m.J) := by
  rw [q.split_follow w i P ht.2, add_sub_cancel_right]
  have hJ := zero_le_one.trans m.one
  have travel := follow_travel (ds := (q.slabs w).drop i) hJ
    (fun D hD => ((q.lifted_drop_slabs w i).windows D hD).speed)
    ⟨Int.fract P.x, P.right⟩ (sub_nonneg.mpr ht.2)
  have time : q.date i - t ≤ 1 :=
    (sub_le_sub (q.point_date_mem i).2 ht.1).trans q.duration_le_one
  have bound := abs_le.mp (travel.trans (mul_le_of_le_one_right hJ time))
  constructor <;> linarith only [bound.1, bound.2, Int.fract_nonneg P.x, Int.fract_lt_one P.x]

/-- Lipschitz continuity includes the constant extensions at both ends. -/
theorem split_lip (s : ℝ) (P : Cut) :
    Lip (fun u => (q.pointSplit w i (u-s) P).x) := by
  let ds := (q.slabs w).drop i
  let A : Cut := ⟨Int.fract P.x, P.right⟩
  have walk (t : ℝ) : (PeriodicLift.walk ds A t).x = (follow ds A (max t 0)).x := by
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, follow_start]
      cases ds with
      | nil => rfl
      | cons => rw [PeriodicLift.walk, ite_eq_left h]
    rw [max_eq_left h, PeriodicLift.walk_x _ _ h]
  have idLip : Lip (fun u => u) := ⟨1, LipschitzWith.of_dist_le_mul (by simp)⟩
  have time : Lip (fun u => max (q.date i - (u-s)) 0) :=
    ((Lip.const _).sub (idLip.sub (Lip.const _))).max (Lip.const _)
  have path : Lip (fun u => (follow ds A (max (q.date i - (u-s)) 0)).x) :=
    ⟨_, (follow_lip ds A).choose_spec.comp time.choose_spec⟩
  change Lip (fun u => (PeriodicLift.walk ds A (q.date i - (u-s))).x + ⌊P.x⌋)
  simp only [walk]
  exact path.add (Lip.const _)

theorem split_continuous (s : ℝ) (P : Cut) :
    Continuous (fun u => (q.pointSplit w i (u-s) P).x) :=
  (q.split_lip w i s P).continuous

/-- The prefix from level i down to the top of row j lasts exactly the
difference of the two dates. The position formula includes both joins. -/
theorem split_trace_closed (P : Cut) (j : Fin q.grid.size) (hi : i ≤ j.rev.val)
    {t : ℝ} (ht : t ∈ Icc (q.grid.cut j) (q.grid.cut (j.val+1))) :
    (q.pointSplit w i t P).x =
      Backward.trace (q.lifts j w).slab.c (q.lifts j w).slab.fs
        (land (((q.slabs w).drop i).take (j.rev.val-i)) ⟨Int.fract P.x, P.right⟩)
        (q.grid.cut (j.val+1) - t) + ⌊P.x⌋ := by
  let pre := ((q.slabs w).drop i).take (j.rev.val-i)
  have parts : (q.slabs w).drop i = pre ++ (q.slabs w).drop j.rev.val := by
    rw [← Nat.add_sub_of_le hi] -- use the two successive drops
    simp only [pre, ← List.drop_drop, List.take_append_drop]
  have dur := q.elapsed_drop_slabs w i
  rw [parts, PeriodicLift.elapsed_append, q.elapsed_drop_slabs, q.date_rev] at dur
  have time : q.date i - t = elapsed pre + (q.grid.cut (j.val+1) - t) := by
    rw [← dur, add_sub_assoc]
  have pos : t ≤ q.date i := sub_nonneg.mp (time.symm ▸
    add_nonneg (elapsed_nonneg pre) (sub_nonneg.mpr ht.2))
  have len : q.grid.cut (j.val+1) - t ≤ (q.lifts j w).slab.T := by
    rw [(q.lifts j w).length]
    exact sub_le_sub_left ht.1 _
  rw [q.split_follow w i P pos, time]
  nth_rw 1 [parts]
  rw [follow_append _ _ _ (sub_nonneg.mpr ht.2),
    List.drop_eq_getElem_cons (show j.rev.val < (q.slabs w).length by simpa using j.rev.isLt),
    q.getElem_slabs_rev w j, follow]
  rcases len.eq_or_lt with eq | lt
  · rw [eq, ite_eq_right (lt_irrefl _), sub_self, follow_start]
    rfl
  rw [ite_eq_left lt]
  rfl

private theorem split_forward {D : Backward.Slab} {s r u : ℝ} {k : ℤ} {y g : ℝ → ℝ}
    (reg : Regular D.c D.fs g (r - (u-s)))
    (eq : y =ᶠ[𝓝 u] fun t => g (r - (t-s)) + k) :
    ∃ c V : ℝ, y =ᶠ[𝓝 u] (fun t => c + V*t) ∧ D.ForwardAt s r k y u V := by
  have rev : Continuous (fun t : ℝ => r - (t-s)) := by fun_prop
  have pull {h : ℝ → ℝ} (he : g =ᶠ[𝓝 (r - (u-s))] h) :
      y =ᶠ[𝓝 u] fun t => h (r - (t-s)) + k := by
    filter_upwards [eq, (rev.tendsto u).eventually he] with t ht h'
    exact ht.trans (congrArg (fun x : ℝ => x + k) h')
  have data : ∃ a V : ℝ, (g =ᶠ[𝓝 (r - (u-s))] fun t => a - V*t) ∧
      D.ForwardAt s r k y u V := by
    rcases reg with ⟨gap, a, line⟩ | ⟨e, he, rare, ride⟩
    · refine ⟨a, _, line, Or.inl ?_⟩
      rw [eq.eq_of_nhds, add_sub_cancel_right]
      exact ⟨gap, rfl⟩
    exact ⟨e.x, e.v, ride, Or.inr ⟨e, he, rare, rfl, pull ride⟩⟩
  obtain ⟨a, V, line, law⟩ := data
  refine ⟨a - V*(r+s) + k, V, ?_, law⟩
  filter_upwards [pull line] with t ht
  rw [ht]
  ring

/-- One finite exceptional set in physical time suffices for all rows
below the chosen terminal cut, in either orientation. -/
theorem split_regular (s : ℝ) (P : Cut) :
    ∀ᶠ u in cofinite, ∀ j : Fin q.grid.size, u-s ∈ q.grid.cell j → u-s < q.date i →
      ∃ c V : ℝ, (fun t => (q.pointSplit w i (t-s) P).x) =ᶠ[𝓝 u] (fun t => c + V*t) ∧
        (q.lifts j w).slab.ForwardAt s (q.grid.cut (j.val+1)) ⌊P.x⌋
          (fun t => (q.pointSplit w i (t-s) P).x) u V := by
  refine eventually_all.mpr fun j => ?_
  let A := land (((q.slabs w).drop i).take (j.rev.val-i)) ⟨Int.fract P.x, P.right⟩
  have reg := (q.lifts j w).slab.diagram.regular A
  have inj : Function.Injective (fun u : ℝ => q.grid.cut (j.val+1) - (u-s)) :=
    fun _ _ h => sub_left_inj.mp (sub_right_inj.mp h)
  filter_upwards [inj.tendsto_cofinite.eventually reg] with u hu
  intro cell before
  have hi : i ≤ j.rev.val := by
    have lt : j.val < q.grid.size - i :=
      lt_of_not_ge fun h => cell.1.not_ge (before.le.trans (q.grid.mono h))
    rw [Fin.val_rev]
    omega
  have inside : q.grid.cut (j.val+1) - (u-s) ∈ Ioo 0 (q.lifts j w).slab.T := by
    rw [(q.lifts j w).length]
    exact ⟨sub_pos.mpr cell.2, sub_lt_sub_left cell.1 _⟩
  apply split_forward (hu inside)
  have sub : Continuous (fun t : ℝ => t-s) := continuous_id.sub continuous_const
  filter_upwards [(sub.tendsto u).eventually (isOpen_Ioo.eventually_mem cell)] with t ht
  exact q.split_trace_closed w i P j hi (Ioo_subset_Icc_self ht)

/-- Test the very same position and velocity in the physical row, with
the sign of the orientation restored. -/
theorem split_row_end (s : ℝ) (P : Cut) {L : Localize.LineSolver G base}
    (fans : LineModels L) (j : Fin q.grid.size) {u V : ℝ}
    (cell : u-s ∈ q.grid.cell j) (before : u-s < q.date i)
    (law : (q.lifts j w).slab.ForwardAt s (q.grid.cut (j.val+1)) ⌊P.x⌋
      (fun t => (q.pointSplit w i (t-s) P).x) u V) :
    Width.GridRegular.RowEnd G (z.physicalRows s fans u) w ((z.physicalRun s).profile u)
      (if w then (q.pointSplit w i (u-s) P).x else -(q.pointSplit w i (u-s) P).x)
      (if w then V else -V) := by
  have ht := q.grid.sub j.isLt (Ioo_subset_Icc_self cell)
  have win := q.split_normalized_mem w i P ⟨ht.1, before.le⟩
  have row := q.row_end w j s fans (u-s) cell _ V win ⌊P.x⌋ (by
    rcases law with ⟨miss, speed⟩ | ⟨g, hg, rare, vel, ride⟩
    · exact Or.inl ⟨fun g hg => (miss g hg).symm, speed⟩
    exact Or.inr ⟨g, hg, rare, vel, eq_sub_of_add_eq ride.eq_of_nhds.symm⟩)
  rw [add_sub_cancel, sub_add_cancel] at row
  exact row

/-- The physical trajectory is locally affine off a finite set, including
when the terminal cut agrees with a front. -/
theorem split_polygonal (s : ℝ) (P : Cut) :
    ∀ᶠ u in cofinite, u ∈ Ioo s (s + q.date i) →
      ∃ c V : ℝ, (fun t => (q.pointSplit w i (t-s) P).x) =ᶠ[𝓝 u] fun t => c + V*t := by
  have inj : Function.Injective (fun t : ℝ => q.date i - (t-s)) :=
    fun _ _ h => sub_left_inj.mp (sub_right_inj.mp h)
  have lines := follow_polygonal ((q.slabs w).drop i) ⟨Int.fract P.x, P.right⟩
  rw [q.elapsed_drop_slabs] at lines
  filter_upwards [inj.tendsto_cofinite.eventually lines] with u hu
  intro ht
  have lt : u-s < q.date i := sub_lt_iff_lt_add'.mpr ht.2
  obtain ⟨a, V, line⟩ := hu ⟨sub_pos.mpr lt, sub_lt_self _ (sub_pos.mpr ht.1)⟩
  have rev : Continuous (fun t : ℝ => q.date i - (t-s)) := by fun_prop
  refine ⟨a - V*(q.date i+s) + ⌊P.x⌋, V, ?_⟩
  filter_upwards [(rev.tendsto u).eventually line, Iio_mem_nhds ht.2] with t hline htime
  rw [q.split_follow w i P (sub_lt_iff_lt_add'.mpr htime).le, hline]
  ring

/-- The same finite set works for any further subdivision. Continuity
extends each affine formula to both endpoints. -/
theorem split_affine_breakpoints (s : ℝ) (P : Cut) :
    ∃ F : Set ℝ, F.Finite ∧ ∀ a r : ℝ, s ≤ a → a < r → r ≤ s + q.date i →
      (∀ u ∈ Ioo a r, u ∉ F) →
      ∃ c V : ℝ, EqOn (fun t => (q.pointSplit w i (t-s) P).x) (fun t => c + V*t) (Icc a r) := by
  let good (u : ℝ) := u ∈ Ioo s (s + q.date i) →
    ∃ c V : ℝ, (fun t => (q.pointSplit w i (t-s) P).x) =ᶠ[𝓝 u] fun t => c + V*t
  refine ⟨{u | good u}ᶜ, q.split_polygonal w i s P, ?_⟩
  intro a r lo lt hi clear
  apply Width.affine_on_cell lt (q.split_continuous w i s P).continuousOn
  intro u hu
  have ok : good u := not_not.mp (clear u hu)
  exact ok ⟨lo.trans_lt hu.1, hu.2.trans_le hi⟩

private theorem split_cell {s a r : ℝ} (lo : s ≤ a) (lt : a < r) (hi : r ≤ s + q.date i)
    (clear : ∀ j : Fin q.grid.size, s + q.grid.cut j ∉ Ioo a r) :
    ∃ j : Fin q.grid.size, ∀ u ∈ Ioo a r, u-s ∈ q.grid.cell j := by
  suffices ∀ k ≤ q.grid.size, r ≤ s + q.grid.cut k →
      ∃ j : Fin q.grid.size, ∀ u ∈ Ioo a r, u-s ∈ q.grid.cell j from
    this _ (Nat.sub_le _ _) hi
  intro k
  induction k with
  | zero =>
    intro _ h
    rw [q.grid.first, add_zero] at h
    exact (lt.not_ge (h.trans lo)).elim
  | succ k ih =>
    intro hk h
    rcases le_or_gt (s + q.grid.cut k) a with left | left
    · exact ⟨⟨k,hk⟩, fun _ hu =>
        ⟨lt_sub_iff_add_lt'.mpr (left.trans_lt hu.1), sub_lt_iff_lt_add'.mpr (hu.2.trans_le h)⟩⟩
    exact ih (Nat.le_of_succ_le hk) (le_of_not_gt fun bad => clear ⟨k,hk⟩ ⟨left,bad⟩)

/-- A common subdivision for two cuts and any prescribed finite set of
additional times. Each open piece lies in one actual row, and at every
interior sample its two closed affine formulas have the row's velocities. -/
theorem split_partition (hi : i < q.grid.size) (s : ℝ) (P Q : Cut)
    {E : Set ℝ} (fin : E.Finite) :
    ∃ g : Width.Grid s (s + q.date i), ∀ k < g.size,
      g.cut k < g.cut (k+1) ∧ ∃ j : Fin q.grid.size,
        (∀ u ∈ g.cell k, u ∉ E ∧ u-s ∈ q.grid.cell j ∧ u-s < q.date i) ∧
        ∀ A ∈ ({P, Q} : Set Cut), ∃ c V : ℝ,
          EqOn (fun t => (q.pointSplit w i (t-s) A).x) (fun t => c + V*t)
            (Icc (g.cut k) (g.cut (k+1))) ∧
          ∀ u ∈ g.cell k, (q.lifts j w).slab.ForwardAt s (q.grid.cut (j.val+1)) ⌊A.x⌋
            (fun t => (q.pointSplit w i (t-s) A).x) u V := by
  have pos : 0 < q.date i := by
    have h := q.date_strictAntiOn hi.le (le_refl q.grid.size) hi
    simpa only [date, Nat.sub_self, q.grid.first] using h
  let good (u : ℝ) := ∀ j : Fin q.grid.size, u-s ∈ q.grid.cell j → u-s < q.date i →
    ∀ A ∈ ({P, Q} : Set Cut), ∃ c V : ℝ,
      (fun t => (q.pointSplit w i (t-s) A).x) =ᶠ[𝓝 u] (fun t => c + V*t) ∧
      (q.lifts j w).slab.ForwardAt s (q.grid.cut (j.val+1)) ⌊A.x⌋
        (fun t => (q.pointSplit w i (t-s) A).x) u V
  have reg : ∀ᶠ u in cofinite, good u := by
    filter_upwards [q.split_regular w i s P, q.split_regular w i s Q] with u hP hQ
    intro j cell before A hA
    rcases mem_insert_iff.mp hA with rfl | hA
    · exact hP j cell before
    rw [mem_singleton_iff.mp hA]
    exact hQ j cell before
  have bad : {u | good u}ᶜ.Finite := reg
  have cuts := Set.finite_range (fun j : Fin q.grid.size => s + q.grid.cut j)
  obtain ⟨g, strict, clear, _⟩ := Width.Grid.refine (lt_add_of_pos_right s pos)
    (fin.union (cuts.union bad))
  refine ⟨g, fun k hk => ?_⟩
  have lo := g.first.ge.trans (g.mono (Nat.zero_le k))
  have up := (g.mono hk).trans g.last.le
  obtain ⟨j, row⟩ := q.split_cell i lo (strict k hk) up (fun l hl =>
    clear k hk _ hl (.inr (.inl ⟨l, rfl⟩)))
  have before (u : ℝ) (hu : u ∈ g.cell k) : u-s < q.date i :=
    sub_lt_iff_lt_add'.mpr (hu.2.trans_le up)
  refine ⟨strict k hk, j, fun u hu => ⟨fun h => clear k hk u hu (.inl h),
    row u hu, before u hu⟩, ?_⟩
  intro A hA
  have localLaw (u : ℝ) (hu : u ∈ g.cell k) := by
    have ok : good u := not_not.mp fun h => clear k hk u hu (.inr (.inr h))
    exact ok j (row u hu) (before u hu) A hA
  obtain ⟨c, V, line⟩ := Width.affine_on_cell (strict k hk)
    (q.split_continuous w i s A).continuousOn (fun u hu => by
      obtain ⟨a, W, eq, _⟩ := localLaw u hu
      exact ⟨a, W, eq⟩)
  refine ⟨c, V, line, ?_⟩
  intro u hu
  obtain ⟨a, W, eq, law⟩ := localLaw u hu
  have near : (fun t => (q.pointSplit w i (t-s) A).x) =ᶠ[𝓝 u] fun t => c + V*t := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht using line (Ioo_subset_Icc_self ht)
  have der (a V : ℝ) : HasDerivAt (fun t => a + V*t) V u := by
    simpa only [mul_one] using ((hasDerivAt_id' u).const_mul V).const_add a
  have same := (near.hasDerivAt_iff.mpr (der c V)).unique (eq.hasDerivAt_iff.mpr (der a W))
  exact same.symm ▸ law

end Cycle.Driver.End.Division
end PeriodicEuler
end
end
