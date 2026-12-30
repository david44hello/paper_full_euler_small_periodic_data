-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleJoin

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Crossings

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m} {e : Ticket}

/-- The mixed solver transmits the physical front at the same site. The cut
places that front before all bystanders on both sides of the edit. -/
theorem Ticket.Cut.mixed (c : Ticket.Cut A e) (valid : e.Valid A)
    (hp : e.physical = false) (k : Family) :
    PrefixLink.CrossingGeometry.Cyclic (c.inputs k) (c.outputs k) := by
  have head : (display e.before e.trace e.heads k).map Front.rep =
      (display (e.after A) e.next e.names k).map Front.rep := by
    obtain ⟨a,one,two,names,packet,_⟩ := valid.extra hp
    have same := valid.incoming.same
    simp only [Scene.site_zero] at same
    by_cases hk : a.1 = k <;>
      simp [display,Ticket.heads,one,two,hk,Ticket.after,result,replace,Ticket.next,splice,
        names,packet,Mixed.names,Mixed.output,Front.rep,same]
  have rest (l : List ℕ) (sub : ∀ i ∈ l, i ∈ c.rest) :
      display e.before e.trace l k = display (e.after A) e.next l k := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have old := (c.away_rest valid (sub i List.mem_cons_self)).2.1
      have tail := ih (fun j hj => sub j (List.mem_cons_of_mem _ hj))
      simp only [display,List.filterMap_cons,Ticket.after,Ticket.next,splice,result,replace,
        ite_eq_right old] at tail ⊢
      rw [tail]
  refine ⟨0,?_⟩
  have tail := rest c.rest (fun _ => id)
  simp only [List.rotate_zero,Ticket.Cut.inputs,Ticket.Cut.outputs,display,
    List.filterMap_append,List.map_append] at head tail ⊢
  rw [head,tail]

namespace Driver.End.Connects
variable {U : Profile} {plan : Sampling.Plan m.F U} {j : ℕ} {d : Driver m plan j}
    {z : d.End} {k : Family} {n : ℕ} {t δ : ℝ} {x : Memory} {F : Scene ℕ} {v : Speed}

/-- Each displayed occurrence follows one leg with its own adjusted speed. -/
theorem fly (p : d.A.Chosen d.γ n t x F ∅)
    (tune : SafeAdjustment G d.A.c d.γ d.A.ε F x.entries v) (pos : 0 < δ)
    (land : z.Lands x ((F.withSpeeds v).move δ) (t+δ))
    (l : List ℕ) (sub : ∀ i ∈ l, i ∈ F.labels) :
    z.Connects k t (t+δ) (display F x.entries l k)
      (display ((F.withSpeeds v).move δ) x.entries l k) := by
  have step (i : ℕ) (hi : i ∈ F.labels) (σ : ℝ) (side : (x.entries i).kind = some (k,σ)) :
      z.Reaches k t (t+δ) (Front.rep ⟨F.x i,σ⟩)
        (Front.rep ⟨((F.withSpeeds v).move δ).x i,σ⟩) := by
    refine ⟨[⟨δ,v i⟩],.cons p tune pos land hi side ?_ (.nil _ _),
      by simp [Leg.duration],rfl,?_⟩
    · simp [Front.rep]
    simp [Front.rep,Leg.duration,Leg.displacement,Scene.move,Scene.track,Scene.withSpeeds]
  refine ⟨0,?_⟩
  rw [List.rotate_zero]
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    have tail := ih (fun j hj => sub j (List.mem_cons_of_mem _ hj))
    cases side : (x.entries i).kind with
    | none => simpa [display,side] using tail
    | some a =>
      obtain ⟨q,σ⟩ := a
      by_cases h : q = k
      · subst q
        simpa [display,side] using
          List.Forall₂.cons (step i (sub i List.mem_cons_self) σ side) tail
      simpa [display,side,h] using tail

/-- Changing the cut of a scene takes no time. -/
theorem of_orders {s : Pending} {y w : Speed} {l r : List ℕ} {f : Data}
    (a : Order F v s y l) (b : Order F v s w r) (hs : F.Pending s) :
    z.Connects k t t (display F f l k) (display F f r k) :=
  of_cyclic (display_rotate (a.rotation b hs) k)

end Driver.End.Connects
end Cycle
end PeriodicEuler
end
end
