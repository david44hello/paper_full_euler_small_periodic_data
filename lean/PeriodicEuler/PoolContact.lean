-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlotReading
public import PeriodicEuler.Compete

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle.Driver.End

open ShortChoice.Sites (signed incoming)
open UnitInteractions (Event)
set_option autoImplicit false

/-- A simplified solver copies the contact. For an accurate resolution the
chart radius makes the cubic relative error strictly smaller than one. -/
private theorem resolved_contact {Ω : Set State} {δ L : ℝ} {e : Event}
    (r : PrefixLink.Resolution Ω δ L e) (scale : Interaction.Scale L δ) (hk : e.k ≠ 0) :
    e.y = 0 ∧ e.z = 0 ∧ e.l ≠ 0 := by
  cases r.solver scale le_rfl with
  | different _ zero | same _ zero => exact (hk zero).elim
  | contact hy hz _ bound =>
    refine ⟨hy, hz, ?_⟩
    cases r with
    | simplified _ _ _ out => rwa [out]
    | accurate data =>
      have hx : |e.x| ≤ δ := by
        cases data with
        | contact _ _ f => exact (le_add_of_nonneg_right (abs_nonneg _)).trans f.small
        | different _ zero | same _ zero => exact (hk zero).elim
      have cube : |e.x| ^ 3 ≤ δ / 2 := by
        refine (pow_le_pow_left₀ (abs_nonneg _) hx 3).trans ?_
        rw [pow_succ]
        linarith only [mul_le_mul_of_nonneg_right scale.square scale.nonneg,
          mul_le_mul_of_nonneg_right scale.radius scale.nonneg]
      have coeff : 44 * L ^ 2 * |e.x| ^ 3 < 1 := by
        linarith only [scale.small, mul_le_mul_of_nonneg_left cube (sq_nonneg L)]
      intro zero
      rw [zero, zero_sub, abs_neg] at bound
      linarith only [bound, mul_lt_mul_of_pos_right coeff (abs_pos.mpr hk)]

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {n : ℕ} {d : Driver m p n} (z : d.End) {i j : ℕ}

/-- A hit is detected on the incoming side, excluding two-sound creation. -/
theorem contact_live (hi : i < z.data.size) (hk : (z.drawing.event i).k ≠ 0) :
    (z.drawing.event i).y = 0 ∧ (z.drawing.event i).z = 0 ∧ (z.drawing.event i).l ≠ 0 :=
  resolved_contact (z.tracks.log.resolution i hi) d.A.D.p.scale hk

private theorem contact_fixed : ContactRoster.Fixed z.drawing z.data.size :=
  fun i hi _ hf => z.tracks.stationary hi hf _
    ⟨sub_nonneg.mpr (z.tracks.layout.forward i hi), le_rfl⟩

/-- The incoming slot reads the stationary row at the event site. -/
theorem contact_incoming (hi : i < z.data.size) :
    signed (z.drawing.stage i .contact) (Int.fract (z.drawing.site i)) =
      (z.drawing.event i).k :=
  incoming z.tracks.layout z.contact_fixed hi (z.tracks.log.labels i hi)

/-- Keep the signed contact at its circular position through every edit,
including intermediate stages of a simultaneous group. -/
theorem contact_at_stage (hi : i < z.data.size) (hk : (z.drawing.event i).k ≠ 0)
    (hij : i ≤ j) (hj : j ≤ z.data.size) :
    signed (z.drawing.stage j .contact) (Int.fract (z.drawing.site i)) ≠ 0 := by
  induction hij with
  | refl => rwa [z.contact_incoming hi]
  | @step a _ ih =>
    have live := ih (Nat.le_of_succ_le hj)
    have step := ShortChoice.Sites.edit (D := z.drawing) z.tracks.layout z.contact_fixed
      hj (z.tracks.log.labels a hj) (Int.fract (z.drawing.site i))
    by_cases site : Int.fract (z.drawing.site a) = Int.fract (z.drawing.site i)
    · have input := z.contact_incoming (i := a) hj
      rw [site] at input
      rw [ite_eq_left site, input] at step
      rw [input] at live
      rw [sub_left_inj.mp step]
      exact (z.contact_live hj live).2.2
    rw [ite_eq_right site] at step
    rwa [sub_eq_zero.mp step]

/-- Every subsequent physical event at this site has an incoming contact. -/
theorem contact_persists (hi : i < z.data.size) (hk : (z.drawing.event i).k ≠ 0)
    (hij : i < j) (hj : j < z.data.size)
    (site : Int.fract (z.drawing.site j) = Int.fract (z.drawing.site i)) :
    (z.drawing.event j).k ≠ 0 := by
  have live := z.contact_at_stage hi hk hij.le hj.le
  rw [← site, z.contact_incoming hj] at live
  exact live

/-- Simultaneous events have distinct sites, so repeated hits are strictly
ordered in physical time as well as in the log. -/
theorem same_site_time_lt (hij : i < j) (hj : j < z.data.size)
    (site : Int.fract (z.drawing.site j) = Int.fract (z.drawing.site i)) :
    z.drawing.time (i+1) < z.drawing.time (j+1) := by
  refine (z.tracks.layout.time_le (Nat.succ_le_succ hij.le) hj).lt_of_ne ?_
  intro eq
  exact hij.ne (z.tracks.layout.distinct i (hij.trans hj) j hj (Prod.ext eq site.symm))

/-- In a prefix listing precisely the live hits, a hit at or before the
lower tip suffices to account for every edit on the open passage. -/
theorem contact_listed {ι ℓ : Type*} {w : SourceSplit.Window ι ℓ}
    (s : Compete.Scene w) {q : ℓ × ℕ} {a : ι} (hn : w.n ≤ z.data.size)
    (sites : ∀ x < w.n, s.site x = Int.fract (z.drawing.site x))
    (hits : ∀ x < w.n, x ∈ w.hits q.1 ↔
      s.site x = s.contact q.1 ∧ (z.drawing.event x).k ≠ 0)
    (first : ∃ i ∈ w.hits q.1, w.r.time i ≤ w.lo q a) : s.Listed q a := by
  classical
  obtain ⟨i, hit, start⟩ := first
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp hit).1
  obtain ⟨loc, live⟩ := (hits i hi).mp hit
  intro j hj inside site
  have lt : i < j := by
    by_contra! le
    have time := start.trans_lt inside.1
    rw [s.time i hi, s.time j hj] at time
    exact time.not_ge (add_le_add_right (s.layout.time_le (Nat.succ_le_succ le) hi) _)
  refine (hits j hj).mpr ⟨site, z.contact_persists (hi.trans_le hn) live lt (hj.trans_le hn) ?_⟩
  rw [← sites j hj, ← sites i hi, loc, site]

end Cycle.Driver.End
end PeriodicEuler
end
end
