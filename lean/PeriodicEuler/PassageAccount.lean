-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageRows
public import PeriodicEuler.TerminalAccounting
public import PeriodicEuler.ShortChoice
public import PeriodicEuler.PoolContact

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace SourceSplit.Survey
open PrefixLink.CrossingGeometry ShortChoice.Sites
open Width.LiveTransit (site_sum)
set_option autoImplicit false

variable {ι : Type} {D : Diagram} {n : ℕ} {m A K γ C : ℝ}
    {v : Dense.Run ι} {J : Finset ι}
    {G : Gas} {base : State} {baseSolver : GasSolver G base}

/-- The physical schedule controls the whole prefix. The survey identifies
the charged vertices and the disjoint strips on that same prefix. -/
theorem accounting (s : Survey D n m v J) (tag : ι) (H : ℝ)
    (ctrl : StripProduct.Control D n A K γ C) (fixed : ContactRoster.Fixed D n) :
    (s.window ctrl.layout tag A K C H).Accounting v J := by
  let r := D.toRun n (fun _ => 0) 0
  have read : D.Reads r := D.reads_toRun _ _ _
  have fits : ∀ i ≤ r.last, r.Fits A K i := ctrl.caps
  have phys := Diagram.physical ctrl.layout ctrl.labels read
  have schedules := Diagram.schedules ctrl.layout read (le_refl n) fits ctrl.labels
    (ctrl.positive.trans_le ctrl.speed) (fun i hi _ => ⟨γ,ctrl.positive,ctrl.motion i hi⟩)
  have cap := (ctrl.caps 0 (Nat.zero_le _)).2
  let sites := (s.window ctrl.layout tag A K C H).contacts
  refine ⟨phys.unitPrefix le_rfl fits ctrl.solver,schedules.crossings,
    (Crossings.mass_nonneg _).trans cap,ctrl.one,ctrl.small,?_,?_,s.edit,s.source,s.cuts⟩
  · exact (Finset.sum_le_sum fun x _ => abs_signed _ x).trans ((site_sum _ sites).trans cap)
  intro i hi
  change (∑ x ∈ sites, |signed (D.stage (i+1) .contact) x - signed (D.stage i .contact) x|) ≤
    (D.event i).M
  refine le_trans (Finset.sum_le_sum (g := fun x =>
    if Int.fract (D.site i) = x then (D.event i).M else 0) fun x _ => ?_) ?_
  · rw [ShortChoice.Sites.edit ctrl.layout fixed hi (ctrl.labels i hi)]
    split <;> simp [UnitInteractions.Event.M]
  rw [Finset.sum_ite_eq]
  split <;> first | exact le_rfl | exact abs_nonneg _

/-- Every live cut lies in a passage or at a tip. The chart's lower
speed converts the survey span into the required duration bound. -/
theorem placement (q : ShortChoice.Plan baseSolver) (s : Survey D n q.chart.cMin v J)
    (tag : ι) (ctrl : StripProduct.Control D n A K γ C) (fixed : ContactRoster.Fixed D n) :
    (s.window ctrl.layout tag A K C q.duration).Placement v J := by
  refine ShortChoice.Sites.placement q ctrl.layout fixed ctrl.labels rfl
    (fun _ _ _ _ => rfl) ?_ ?_ rfl ?_
  · intro x _ i hi
    have lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact ((s.hit ctrl.layout tag A K C q.duration i lt x).mp hi).1
  · exact fun _ hj _ hi cut k => s.locate ctrl.layout tag A K C q.duration hj hi cut k
  · exact fun p _ j _ => (s.span ctrl.layout tag A K C q.duration q.chart.min_pos p j).1

/-- The plan allows both passage indices used by the survey window. -/
theorem two_le_passages (q : ShortChoice.Plan baseSolver) : 2 ≤ q.passages := by
  unfold ShortChoice.Plan.passages Width.LiveTransit.copies
  apply Nat.succ_le_succ
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact le_add_of_nonneg_right (mul_nonneg zero_le_two (zero_le_one.trans q.speed_one))

end SourceSplit.Survey
end PeriodicEuler
end
end
