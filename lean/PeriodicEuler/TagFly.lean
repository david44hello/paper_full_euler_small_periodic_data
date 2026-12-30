-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagPlan

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Crossings

namespace TagRows

/-- Continue on the lift already used by the lane. -/
private def flyTrack (p : Track) (T w : ℝ) : Track :=
  ⟨fun t => p.x (min t T) + w * max 0 (t - T), p.σ⟩

private theorem fly_moves {p : Track} {lo hi T w δ : ℝ}
    (h : Diagram.Moves lo hi T p) (ht : 0 ≤ T) (hw : w ∈ Icc lo hi) :
    Diagram.Moves lo hi (T + δ) (flyTrack p T w) := by
  constructor
  · have cap : ContinuousOn (fun t => min t T) (Icc 0 (T + δ)) :=
      (continuous_id.min continuous_const).continuousOn
    have rest : Continuous (fun t => w * max 0 (t - T)) :=
      continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))
    exact (h.continuous.comp cap (fun _ ha => ⟨le_min ha.1 ht, min_le_right _ _⟩)).add
      rest.continuousOn
  · intro s t hs hst _
    have old : lo * (min t T - min s T) ≤ p.x (min t T) - p.x (min s T) ∧
        p.x (min t T) - p.x (min s T) ≤ hi * (min t T - min s T) := by
      have le : min s T ≤ min t T := min_le_min hst.le le_rfl
      rcases le.eq_or_lt with eq | lt
      · simp [eq]
      · exact h.speed _ _ (le_min hs ht) lt (min_le_right _ _)
    have extra : 0 ≤ max 0 (t - T) - max 0 (s - T) :=
      sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_right hst.le T))
    have parts (u : ℝ) : min u T + max 0 (u - T) = u := by
      rcases le_total u T with hu | hu
      · rw [min_eq_left hu, max_eq_left (sub_nonpos.mpr hu), add_zero]
      · rw [min_eq_right hu, max_eq_right (sub_nonneg.mpr hu), add_sub_cancel]
    have elapsed : t - s = (min t T - min s T) + (max 0 (t - T) - max 0 (s - T)) := by
      rw [← add_sub_add_comm, parts, parts]
    dsimp only [flyTrack]
    rw [add_sub_add_comm, ← mul_sub, elapsed, mul_add lo, mul_add hi]
    exact ⟨add_le_add old.1 (mul_le_mul_of_nonneg_right hw.1 extra),
      add_le_add old.2 (mul_le_mul_of_nonneg_right hw.2 extra)⟩

private theorem sample_head (t : ℝ) (a : Lane) (l : List Lane) :
    sample t (a :: l) = (a.1, (snapshot t a.2).rep) :: sample t l := rfl

/-- With the cuts aligned, consume exactly one lane per physical occurrence. -/
private theorem extend_aligned {b : Band} {fam : Names} {N : ℕ} {l : List Lane}
    {F : Scene ℕ} {f : Data} {ids : List ℕ} {label : Label} {v : Speed} {T δ : ℝ}
    (ht : 0 ≤ T) (hd : 0 < δ) (h : Bound b fam N T l)
    (agree : sample T l = showRow F f ids label)
    (speed : ∀ i ∈ ids, (f i).kind.isSome →
      v i ∈ Icc (b.lo (fam (label i))) (b.hi (fam (label i)))) :
    ∃ r : List Lane, Bound b fam N (T + δ) r ∧ Extends T l r ∧
      sample (T + δ) r = showRow ((F.withSpeeds v).move δ) f ids label := by
  induction ids generalizing l with
  | nil =>
    have empty : l = [] := by simpa [sample, showRow] using agree
    subst l
    exact ⟨[], ⟨by simp, by simp⟩, fun _ _ => rfl, rfl⟩
  | cons i ids ih =>
    have tailSpeed := fun j (hj : j ∈ ids) => speed j (List.mem_cons_of_mem i hj)
    cases hi : (f i).kind with
    | none =>
      have skip (G : Scene ℕ) : showRow G f (i :: ids) label = showRow G f ids label := by
        simp [showRow, hi]
      rw [skip] at agree ⊢
      exact ih h agree tailSpeed
    | some a =>
      rw [cons hi] at agree ⊢
      cases l with
      | nil => cases agree
      | cons p l =>
        rw [sample_head] at agree
        obtain ⟨head, tail⟩ := List.cons.inj agree
        have sub : Bound b fam N T l :=
          ⟨fun z hz => h.limit z (List.mem_cons_of_mem p hz),
           fun z hz => h.moves z (List.mem_cons_of_mem p hz)⟩
        obtain ⟨r, hr, he, last⟩ := ih sub tail tailSpeed
        simp only [snapshot, Front.rep, Prod.mk.injEq, Front.mk.injEq] at head
        obtain ⟨name, pos, sign⟩ := head
        have hv := speed i (by simp) (by simp [hi])
        rw [← name] at hv
        refine ⟨(p.1, flyTrack p.2 T (v i)) :: r, ⟨?_, ?_⟩, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact h.limit p (by simp)
          · exact hr.limit z hz
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact fly_moves (h.moves p (by simp)) ht hv
          · exact hr.moves z hz
        · intro t htime
          rw [sample_head, sample_head, he t htime]
          simp [flyTrack, snapshot, min_eq_left htime.2, max_eq_left (sub_nonpos.mpr htime.2)]
        · have moved : Int.fract (p.2.x T + v i * δ) = Int.fract (F.x i + v i * δ) := by
            rw [Int.fract_eq_fract, add_sub_add_right_eq_sub]
            exact Int.fract_eq_fract.mp pos
          rw [sample_head, last]
          simp only [flyTrack, snapshot, Front.rep, min_eq_right (le_add_of_nonneg_right hd.le),
            add_sub_cancel_left, max_eq_right hd.le, name, sign, moved]
          rfl

private theorem rotate_bound {b : Band} {fam : Names} {N : ℕ} {T : ℝ} {l : List Lane}
    (h : Bound b fam N T l) (n : ℕ) : Bound b fam N T (l.rotate n) :=
  ⟨fun z hz => h.limit z (List.mem_rotate.mp hz),
   fun z hz => h.moves z (List.mem_rotate.mp hz)⟩

/-- Extend the active row through one free flight, restoring its original cut
so that all previous samples agree as lists. -/
theorem extend_row {b : Band} {fam : Names} {N : ℕ} {l : List Lane}
    {F : FreeFlight.Scene ℕ} {f : Data} {ids : List ℕ} {label : Label} {v : Speed} {T δ : ℝ}
    (h : Bound b fam N T l) (ht : 0 ≤ T) (hd : 0 < δ)
    (agree : Rot (sample T l) (showRow F f ids label))
    (speed : ∀ i ∈ ids, (f i).kind.isSome →
      v i ∈ Set.Icc (b.lo (fam (label i))) (b.hi (fam (label i)))) :
    ∃ r : List Lane, Bound b fam N (T+δ) r ∧ Extends T l r ∧
      Rot (sample (T+δ) r) (showRow ((F.withSpeeds v).move δ) f ids label) := by
  obtain ⟨n, hn⟩ := agree
  have aligned : sample T (l.rotate n) = showRow F f ids label := by
    unfold sample
    rw [List.map_rotate]
    exact hn
  obtain ⟨r, hr, he, last⟩ := extend_aligned ht hd (rotate_bound h n) aligned speed
  obtain ⟨m, undo⟩ := List.IsRotated.forall l n
  refine ⟨r.rotate m, rotate_bound hr m, ?_, ?_⟩
  · intro t htime
    have eq := he t htime
    unfold sample at eq ⊢
    rw [List.map_rotate, eq, ← List.map_rotate, undo]
  · rw [← last]
    exact (List.IsRotated.forall r m).map (fun z => (z.1, (snapshot (T+δ) z.2).rep))

end TagRows
end Cycle

end PeriodicEuler
end
end
