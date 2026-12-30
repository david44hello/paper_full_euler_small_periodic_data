-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CyclePassing

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Passes
open FreeFlight PrefixLink.CrossingGeometry Crossings

variable {G : Gas} {base : State} {m : GasSolver G base}
    {U : Profile} {plan : Sampling.Plan m.F U} {j : ℕ} {d : Driver m plan j}
    {z : d.End} {k : Family} {n : ℕ} {t δ : ℝ} {x : Memory} {F : Scene ℕ} {v : Speed}

/-- Each displayed label follows a single leg at its adjusted speed.
The same list of tracks gives the observed row throughout the flight. -/
theorem fly (p : d.A.Chosen d.γ n t x F ∅)
    (tune : SafeAdjustment G d.A.c d.γ d.A.ε F x.entries v) (pos : 0 < δ)
    (land : z.Lands x ((F.withSpeeds v).move δ) (t+δ))
    (l : List ℕ) (sub : ∀ i ∈ l, i ∈ F.labels)
    (observed : ∀ a ∈ Ioc 0 δ, z.Observed k (t+a)
      (display ((F.withSpeeds v).move a) x.entries l k)) :
    z.Passes k t (t+δ) (display F x.entries l k)
      (display ((F.withSpeeds v).move δ) x.entries l k) := by
  let pick (i : ℕ) : Option Track := match (x.entries i).kind with
    | none => none
    | some a => if a.1 = k then some ⟨fun s => F.x i + v i * s,a.2⟩ else none
  have snap (s : ℝ) : (l.filterMap pick).map (snapshot s) =
      display ((F.withSpeeds v).move s) x.entries l k := by
    rw [List.map_filterMap,display]
    apply congrArg (fun g : ℕ → Option Front => l.filterMap g)
    funext i
    cases side : (x.entries i).kind with
    | none => simp [pick,side]
    | some a =>
      by_cases h : a.1 = k <;> simp [pick,side,h,snapshot,Scene.move,Scene.track,Scene.withSpeeds]
  refine ⟨le_add_of_nonneg_right pos.le,l.filterMap pick,⟨0,?_⟩,⟨0,?_⟩,?_,?_⟩
  · rw [List.rotate_zero,snap]
    simp [display,Scene.move,Scene.track,Scene.withSpeeds]
  · rw [List.rotate_zero,add_sub_cancel_left,snap]
  · rw [add_sub_cancel_left]
    intro f hf
    obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp hf
    cases side : (x.entries i).kind with
    | none => simp [pick,side] at eq
    | some a =>
      obtain ⟨q,σ⟩ := a
      by_cases h : q = k
      · subst q
        simp [pick,side] at eq
        subst f
        refine ⟨[⟨δ,v i⟩],.cons p tune pos land (sub i hi) side (by simp) (.nil _ _),
          by simp [Leg.duration],?_⟩
        intro s hs
        simp [Leg.displacement,min_eq_left hs.2]
      simp [pick,side,h] at eq
  intro u hu
  rw [snap]
  have time : u-t ∈ Ioc 0 δ := ⟨sub_pos.mpr hu.1,sub_le_iff_le_add'.mpr hu.2⟩
  simpa only [add_sub_cancel] using observed (u-t) time

end Cycle.Driver.End.Passes
end PeriodicEuler
end
end
