-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CyclePassing

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End
open Crossings PrefixLink.CrossingGeometry

variable {G : Gas} {base : State} {m : GasSolver G base} {U : Profile}
  {plan : Sampling.Plan m.F U} {j : ℕ} {d : Driver m plan j}

theorem Piecewise.join {f g : Track} {k : Family} {z : d.End} {t u r : ℝ}
    (p : z.Piecewise k t (u-t) f) (q : z.Piecewise k u (r-u) g)
    (eq : (snapshot (u-t) f).rep = (snapshot 0 g).rep) :
    ∃ h : Track, z.Piecewise k t (r-t) h ∧
      (∀ a ∈ Icc t u, (snapshot (a-t) h).rep = (snapshot (a-t) f).rep) ∧
      (∀ a ∈ Icc u r, (snapshot (a-t) h).rep = (snapshot (a-u) g).rep) := by
  obtain ⟨l,hl,tl,pl⟩ := p
  obtain ⟨b,hb,tb,pb⟩ := q
  have hu := sub_nonneg.mp (hl.duration.trans_eq tl)
  have hr := sub_nonneg.mp (hb.duration.trans_eq tb)
  have time : t + Leg.duration l = u := by rw [tl,add_sub_cancel]
  simp only [Front.rep,snapshot,Front.mk.injEq] at eq
  have site : Int.fract (f.x 0 + Leg.displacement l (Leg.duration l)) = Int.fract (g.x 0) := by
    rw [tl,← pl _ ⟨sub_nonneg.mpr hu,le_rfl⟩]
    exact eq.1
  have full : z.Follows k f.σ t (f.x 0) (l++b) := by
    apply hl.append
    rw [time,eq.2]
    exact hb.shift site.symm
  have total : Leg.duration (l++b) = r-t := by
    rw [(Leg.join full.positive 0 le_rfl).1,tl,tb]; ring
  let h : Track := ⟨fun a => f.x 0 + Leg.displacement (l++b) a,f.σ⟩
  have zero : h.x 0 = f.x 0 := by
    change f.x 0 + Leg.displacement (l++b) 0 = _
    rw [(Leg.join full.positive 0 le_rfl).2.2,add_zero]
  have bzero : Leg.displacement b 0 = 0 := (Leg.join (l := []) (r := b) hb.positive 0 le_rfl).2.2
  refine ⟨h,⟨l++b,by rw [zero]; exact full,total,fun a _ => by rw [zero]⟩,?_,?_⟩
  · intro a ha
    have h₀ := sub_nonneg.mpr ha.1
    have h₁ : a-t ≤ u-t := sub_le_sub ha.2 le_rfl
    have atTime : h.x (a-t) = f.x (a-t) := by
      change f.x 0 + Leg.displacement (l++b) (a-t) = _
      rw [(Leg.join full.positive (a-t) h₀).2.1,tl,max_eq_left (sub_nonpos.mpr h₁),
        bzero,add_zero,← pl _ ⟨h₀,h₁⟩]
    rw [snapshot,snapshot,atTime]
  intro a ha
  have lo := sub_nonneg.mpr ha.1
  have hi : a-u ≤ r-u := sub_le_sub ha.2 le_rfl
  have step := Leg.join full.positive (a-t) (sub_nonneg.mpr (hu.trans ha.1))
  have elapsed : a-t-Leg.duration l = a-u := by rw [tl]; ring
  have rest := hl.stop (a-t) (tl.trans_le (sub_le_sub ha.1 le_rfl))
  have atTime : Int.fract (h.x (a-t)) = Int.fract (g.x (a-u)) := by
    change Int.fract (f.x 0 + Leg.displacement (l++b) (a-t)) = _
    rw [step.2.1,elapsed,max_eq_right lo,rest,← add_assoc,pb _ ⟨lo,hi⟩]
    rw [Int.fract_eq_fract,add_sub_add_right_eq_sub]
    exact Int.fract_eq_fract.mp site
  simp only [snapshot,Front.rep,atTime,show h.σ = g.σ from eq.2]

end Cycle.Driver.End

end PeriodicEuler
end
end
