-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortLabel
public import PeriodicEuler.TerminalBoth
public import PeriodicEuler.TerminalIdentity
public import PeriodicEuler.TerminalFamily

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
open Localize JointChoice
open AssignedStrips (terminals TerminalApart initialSection)
set_option autoImplicit false

namespace UnitRuns.Full
namespace Observation
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k B : ℝ} {n : ℕ}
    {h : Full s U t b k} {ready : (plan s).ShortReady B b k}

/-- A terminal is a point competitor. Its strip and both launch readings
belong to the common run for all observations on this mesh. -/
theorem assigned (o : h.Observation ready n) (w : Bool) :
    Nonempty (o.p.division.Assigned t o.p.ordinary w (ShortLabel.run h ready n)) := by
  let q := o.p.division
  let v := ShortLabel.readings h ready n
  let e : ↥(terminals (q.charts w)) ↪ h.ShortLabel ready n :=
    ⟨fun P => ShortLabel.competitor o w (q.poolPoint w P.val) (o.frame.point_valid w P), by
      intro P Q eq
      exact q.terminal_embedding w (ShortLabel.competitor.inj eq).2.2⟩
  have point (P) : v.d (e P) = 0 := sub_self (q.date P.val.level)
  have width (P) : v.D (e P) = q.pointWidth w P.val := o.frame.point_width w P
  have initial (P) : v.V (e P) =
      ∑ f ∈ initialSection (q.charts w) P.val, |q.strength w f| := o.frame.point_initial w P
  have source (P) : v.S (e P) = (q.portion t o.p.ordinary w P.val).source o.frame.n :=
    o.frame.point_source w P
  refine ⟨⟨⟨e, point, ?_⟩, initial, source⟩⟩
  intro T apart
  change ShortLabel.Joint h ready n (T.map e)
  rcases T.eq_empty_or_nonempty with rfl | ⟨P, _⟩
  · rw [Finset.map_empty]
    exact ShortLabel.empty h ready n
  -- A default terminal is needed only outside the mapped family.
  let label := Function.extend e id (fun _ => P)
  have read (Q) : label (e Q) = Q := e.injective.extend_apply _ _ Q
  have relabel (p : h.ShortLabel ready n → ↥(terminals (q.charts w)) → Prop)
      (hp : ∀ Q, p (e Q) Q) : ∀ i ∈ T.map e, p i (label i) := by
    intro i hi
    obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp hi
    rw [read]
    exact hp Q
  have back := relabel (fun i Q => e Q = i) (fun _ => rfl)
  have inj : InjOn label (T.map e : Set (h.ShortLabel ready n)) := by
    intro i hi j hj eq
    exact (back i hi).symm.trans ((congrArg e eq).trans (back j hj))
  have sep : TerminalApart ((T.map e).image label) := by
    have same : (T.map e).image label = T := by
      rw [Finset.map_eq_image, Finset.image_image, show label ∘ e = id from funext read,
        Finset.image_id]
    rw [same]
    exact apart
  have D := relabel (fun i Q => v.D i = q.pointWidth w Q.val) width
  have V := relabel (fun i Q => v.V i =
    ∑ f ∈ initialSection (q.charts w) Q.val, |q.strength w f|) initial
  have S := relabel (fun i Q => v.S i = (q.portion t o.p.ordinary w Q.val).source o.frame.n) source
  refine ⟨⟨o, ⟨q.terminalSurvey t o.p.ordinary w o.frame.start o.frame.small (h.chosen n)
    v (T.map e) label inj sep D S⟩⟩, ?_⟩
  exact fun flip => q.terminalBoth w o.frame.start o.frame.small v (T.map e) label inj sep D V rfl flip

end Observation

/-- A single run serves every terminal observation on this mesh and both
orientations. The proof uses only the tests for one short step. -/
theorem terminal_assignments {G : Gas} {base : State} {m : GasSolver G base}
    {L : LineInput G base} {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k B : ℝ} (h : Full s U t b k)
    (ready : (plan s).ShortReady B b k) (n : ℕ) :
    ∀ v ∈ Ioo t (t + (plan s).θ B), ∀ f : (h.driver n).endState.FlightAt (v-t),
      let q := h.division n (Ioo_subset_Ioc_self f.ordinary.1)
      ∀ w, Nonempty (q.Assigned t f.ordinary w (ShortLabel.run h ready n)) := by
  intro v hv f q w
  let o : h.Observation ready n := ⟨v,⟨f.ordinary,q⟩,hv⟩
  exact o.assigned w

end UnitRuns.Full
end PeriodicEuler
end
end
