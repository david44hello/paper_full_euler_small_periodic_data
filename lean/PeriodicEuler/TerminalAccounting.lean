-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TerminalLedger
public import PeriodicEuler.SlabBounds

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End.Division
open AssignedStrips (terminals TerminalLabels initialFronts)
open TerminalCharge
open PrefixLink.CrossingGeometry
open ShortChoice.Sites Width.LiveTransit
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {b : ℝ} (q : z.Division 0 b) (s : ℝ) (hb : z.OrdinaryTime b) (w : Bool)

theorem charge_matches (i : z.PrefixIndex s b) :
    ((q.charges s hb w).vertex i).Matches (z.drawing.event i) := by
  rw [q.vertex]
  let a := q.chargeSite s hb w i
  have recd := z.tracks.log.record i (z.toIndex i).isLt
  have lab := recd.labels z.tracks.log.mesh
  have input : a.vertex.incoming = z.drawing.input i (PassageWindow.family w) :=
    (q.event_input s hb w i).trans (recd.incoming _).symm
  have output : a.vertex.fan.val.map a.vertex.σ = z.drawing.output i (PassageWindow.family w) :=
    a.full.trans (q.event_output s hb w i)
  have sum : ∑ j ∈ a.vertex.fan, a.vertex.σ j =
      (z.drawing.output i (PassageWindow.family w)).sum := congrArg Multiset.sum output
  have alt : PassageWindow.family w = z.tracks.diagram.primary i ∨
      PassageWindow.family w = z.tracks.diagram.secondary i := by
    cases w <;> cases h : z.tracks.diagram.primaryFast i <;>
      simp [PassageWindow.family, Diagram.primary, Diagram.secondary,h]
  change a.vertex.Matches (z.tracks.diagram.event i)
  rw [Charge.Vertex.Matches,input,sum,show z.drawing = z.tracks.diagram from rfl]
  rcases alt with eq|eq
  · left
    rw [eq,lab.xy,recd.primary]
    simp [UnitInteractions.front]
    split <;> simp_all
  right
  rw [eq,lab.z,recd.secondary]
  exact ⟨rfl,(InitialFans.outgoing_spec z.tracks.log.mesh _ _).2⟩

variable {ι : Type} {v : Dense.Run ι} (labels : TerminalLabels (q.charts w) v)
    (tag : ι) (A K C : ℝ)

/-- The terminal account uses the physical prefix and the actual
contact positions. Only strip charges are read from this window.
Passages and competitors for arbitrary layouts are handled separately. -/
def accountWindow (hb : z.OrdinaryTime b) (labels : TerminalLabels (q.charts w) v)
    (tag : ι) (A K C : ℝ) : SourceSplit.Window ι ℝ where
  n := ((z.physicalRun s).stage (s+b)).val
  event := z.drawing.event
  sound := z.drawing.history.sounds
  r := q.charges s hb w
  P := Function.extend labels.label
    (fun X => q.portion s hb w X.val) (fun _ => ⟨0,0,fun _ _ => none⟩)
  contacts := Width.LiveTransit.labels z.drawing ((z.physicalRun s).stage (s+b)).val
  k i := signed (z.drawing.stage i .contact)
  contact i := some (Int.fract (z.drawing.site i))
  family := z.drawing.primaryFast
  count := 0
  lo _ _ := 0
  hi _ _ := 0
  tip _ _ _ := 0
  interval _ _ i := i
  point _ := tag
  bigger _ := tag
  A := A
  K := K
  c := C
  H := 0

theorem account_read (P : ↥(terminals (q.charts w))) :
    (q.accountWindow s w hb labels tag A K C).P (labels.label P) = q.portion s hb w P.val :=
  labels.label.injective.extend_apply (fun X => q.portion s hb w X.val)
    (fun _ => ⟨0,0,fun _ _ => none⟩) P

theorem account_incidence (P : TerminalLabels (q.charts w) v) :
    P.Incidence (q.accountWindow s w hb P tag A K C) := by
  intro i hi c _
  let k : z.PrefixIndex s b := ⟨i,hi⟩
  refine ⟨Site.tag (q.charts w) (q.point w (z.edit k)) c,?_⟩
  intro X hx
  rw [account_read] at hx
  exact ((q.cut_spec s hb w k _ c).mp hx).2.2

theorem initial_le :
    (initialFronts (q.charts w)).val.map (q.strength w) ≤
      (q.accountWindow s w hb labels tag A K C).sound 0 := by
  have start := q.initial_roster w hb.1.1
  change (StripMoves.initial (q.charts w)).map (q.strength w) ≤
    roster (z.drawing.stage 0 .fast) + roster (z.drawing.stage 0 .slow)
  rw [start]
  cases w
  · exact Multiset.le_add_left _ _
  exact Multiset.le_add_right _ _

/-- On the empty family no incidence hypothesis is needed. For every
other family, TerminalLabels.accounting uses the pointwise cuts. -/
theorem account {γ : ℝ} (ctrl : StripProduct.Control z.drawing z.data.size A K γ C) :
    (q.accountWindow s w hb labels tag A K C).Accounting v ∅ := by
  let N := ((z.physicalRun s).stage (s+b)).val
  let D := z.drawing.truncate z.data.size N C
  have sub : N ≤ z.data.size := z.stage_le_encounters _ _
  have ctl : StripProduct.Control D N A K γ C := ctrl.truncate sub
  have fixed : ContactRoster.Fixed D N :=
    ContactRoster.Fixed.truncate (d := z.drawing) (n := z.data.size)
      (fun i hi f hf => z.tracks.stationary hi hf _ ⟨sub_nonneg.mpr (ctrl.layout.forward i hi),le_rfl⟩) sub C
  let r := D.toRun N (fun _ => 0) 0
  have read : D.Reads r := D.reads_toRun _ _ _
  have fits : ∀ i ≤ r.last, r.Fits A K i := ctl.caps
  have phys := Diagram.physical ctl.layout ctl.labels read
  have schedules := Diagram.schedules ctl.layout read (le_refl N) fits ctl.labels
    (ctl.positive.trans_le ctl.speed) (fun i hi _ => ⟨γ,ctl.positive,ctl.motion i hi⟩)
  let sites := Width.LiveTransit.labels z.drawing N
  have cap := (ctl.caps 0 (Nat.zero_le _)).2
  refine ⟨phys.unitPrefix le_rfl fits ctl.solver,schedules.crossings,
    (Crossings.mass_nonneg _).trans cap,ctl.one,ctl.small,?_,?_,
    fun i hi => q.charge_matches s hb w ⟨i,hi⟩,by simp,?_⟩
  · exact (Finset.sum_le_sum fun x _ => abs_signed _ x).trans ((site_sum _ sites).trans cap)
  · intro i hi
    change (∑ x ∈ sites, |signed (D.stage (i+1) .contact) x - signed (D.stage i .contact) x|) ≤
      (D.event i).M
    refine le_trans (Finset.sum_le_sum (g := fun x =>
      if Int.fract (D.site i) = x then (D.event i).M else 0) fun x _ => ?_) ?_
    · rw [ShortChoice.Sites.edit ctl.layout fixed hi (ctl.labels i hi)]
      split <;> simp [UnitInteractions.Event.M]
    rw [Finset.sum_ite_eq]
    split <;> first | exact le_rfl | exact abs_nonneg _
  intro i hi
  simp [Charge.Strip.DisjointAt]

end Cycle.Driver.End.Division

end PeriodicEuler
end
end
