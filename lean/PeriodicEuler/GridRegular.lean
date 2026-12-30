-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SubflightLaws
public import PeriodicEuler.LiveTransit
public import PeriodicEuler.PhysicalPath

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PeriodicEuler
namespace Width.GridRegular

open PrefixLink.CrossingGeometry Crossings Subflight LiveTransit

set_option autoImplicit false

/-! Physical rows for Lemma 3.3. Use a single chart on the run. Read the
front laws once in each open time cell, in physical spatial order, then
orient the whole grid. The observations at the grid cuts are already
in the requested orientation and may use incoming waves. -/

variable {G : Gas} {base l : State} {m : GasSolver G base} {a : PhysicalChart G base}
  {r : OneStep.Run} {s b u z A K v C ε c R t : ℝ} {w : Bool}
  {p : Subflight} {row : RunInput.Row} {I : Set ℝ}

/-- This choice depends only on the solver, before selecting any slot,
strip, mesh or orientation. An existing physical chart works as well. -/
def chart (m : GasSolver G base) : PhysicalChart G base :=
  (m.estimates.regular base (Metric.mem_closedBall_self m.positive.le)).exists_sqrtChart.some

/-- The sound budget is taken from the spatial diagram at the observed
stage, even when several stages have the same time. -/
structure Cap (r : OneStep.Run) (A : ℝ) : Prop where
  unit : A ∈ Icc (0 : ℝ) 1
  sound : ∀ t, r.sound t ≤ A

theorem Cap.of_control {d : Diagram} {n : ℕ}
    (h : StripProduct.Control d n A K v C) (read : d.Reads r) (last : r.last ≤ n) :
    Cap r A := by
  have h₀ := h.caps 0 (Nat.zero_le _)
  have ha := (add_nonneg (mass_nonneg _) (mass_nonneg _)).trans h₀.1
  have hk := (mass_nonneg _).trans h₀.2
  have hc : 1 ≤ 32 * C ^ 2 := by nlinarith only [h.one]
  refine ⟨⟨ha, (le_add_of_nonneg_right hk).trans
    ((le_mul_of_one_le_left (add_nonneg ha hk) hc).trans h.small)⟩, ?_⟩
  intro t
  have hj : (r.stage t).val ≤ r.last := Nat.le_of_lt_succ (r.stage t).isLt
  exact (read.sound _ hj).trans_le (h.caps _ (hj.trans last)).1

/-- The same inputs as Period.of_execution give the grid budget. -/
theorem Cap.of_execution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {d : Diagram} {δ L B k α β : ℝ}
    (run : d.Execution r Ω δ L C B k) (scale : OneStep.Scale B k c)
    (num : PrefixLink.Constants L δ C c) (ha : α ≤ B) (hk : β ≤ k)
    (he : ε ≤ B^2 / 2) (sample : r.Sample α β ε) : Cap r (2*B) := by
  obtain ⟨_,ctrl⟩ := StripProduct.Control.of_execution run scale num ha hk he sample
  exact .of_control ctrl run.reads le_rfl

/-- One readout of the whole path, shared by every strip in either
family. Its interval may contain the time grid strictly. -/
structure Rows (a : PhysicalChart G base) (m : GasSolver G base)
    (r : OneStep.Run) (u z : ℝ) where
  L : Localize.LineSolver G base
  models : LineFans L
  row : ℝ → RunInput.Row
  R : ℝ
  c : ℝ
  ε : ℝ
  data : ∀ t ∈ Icc u z, FanReadout.RowData models (a.subflightBox m).states R c ε r t (row t)
  anchor : ∀ t ∈ Icc u z, r.profile t 0 ∈ (a.subflightBox m).states
  periodic : ∀ t ∈ Icc u z, Function.Periodic (r.profile t) 1
  history : AffineRows.Flights r.profile u z

namespace Rows

/-- The path can use a smaller state region and its own mesh tolerance. -/
def ofPath {L : Localize.LineSolver G base} {fans : LineModels L} {rows : ℝ → RunInput.Row}
    (h : PhysicalPath fans r rows u C ε) (sub : h.region ⊆ (a.subflightBox m).states) :
    Rows a m r u (u+1) where
  L := L
  models := fans.models
  row := rows
  R := fans.cone
  c := h.speed
  ε := h.δ
  data t ht :=
    let d := h.data t ht
    ⟨d.source, fun i => ⟨sub (d.states i).1, sub (d.states i).2⟩, d.lifts,
      d.sound, d.contacts, d.extra, d.trace⟩
  anchor t ht := sub (h.anchor t ht)
  periodic := h.periodic
  history := h.history.affine

variable (h : Rows a m r u z)

theorem mesh : 0 ≤ h.ε := by
  have d := h.data u (left_mem_Icc.mpr h.history.ordered)
  apply le_trans _ d.extra
  refine Finset.sum_nonneg fun i _ => ?_
  unfold FrontConvergence.Front.extra
  split <;> first | exact dist_nonneg | exact le_rfl

def bounds (cap : Cap r A) : FlightBounds :=
  a.flightBounds ((a.subflightBox m).constant |h.c|) cap.unit h.mesh zero_le_one

include h in
theorem inside (ht : t ∈ Icc u z) (x : ℝ) :
    r.profile t x ∈ (a.subflightBox m).states :=
  (h.data t ht).inside (h.periodic t ht) (h.anchor t ht) x

include h in
/-- The step trace works for any scalar readout of the state, including
the spatial weight and its reflection. -/
theorem integrable (ht : t ∈ Icc u z) (f : State → ℝ) (w : Bool) (x y : ℝ) :
    IntervalIntegrable (fun m => f (r.profile t (oriented w m))) volume x y := by
  have per : Function.Periodic (fun m => f (r.profile t m)) 1 :=
    fun m => congrArg f (h.periodic t ht m)
  have unit : IntervalIntegrable (fun m => f (r.profile t m)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    let term (i : Fin (h.row t).m) :=
      let q := (h.row t).front i
      (Ici (periodLift (q.x : Circle))).indicator (fun _ => f q.right - f q.left)
    have hi (i) : IntegrableOn (term i) (Ioc (0 : ℝ) 1) volume :=
      (integrable_const _).indicator measurableSet_Ici
    apply (Integrable.add (integrable_const (f (r.profile t 0)))
      (integrable_finsetSum Finset.univ fun i _ => hi i)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa only [Pi.add_apply,term,indicator,mem_Ici,EntropyStep.Jump.trace,RunInput.Row.jumps,
      List.map_ofFn,List.sum_ofFn,Function.comp_apply] using
        ((h.data t ht).trace f x (Ioc_subset_Icc_self hx)).symm
  cases w with
  | true => exact per.intervalIntegrable₀ one_ne_zero unit x y
  | false =>
    simpa [oriented] using (per.intervalIntegrable₀ one_ne_zero unit (-y) (-x)).symm.comp_sub_left 0

end Rows

/-- An endpoint either travels at the characteristic speed of its
assigned state or follows a rarefaction in the actual row. The side of
the latter may be chosen independently at either end. -/
def End (G : Gas) (row : RunInput.Row) (w : Bool) (l : State) (v : ℝ) : Prop :=
  v = oriented w (G.soundSpeed l) ∨
    ∃ j, row.family j = w ∧ readKind (row.front j).kind = .rare ∧
      v = (row.front j).speed ∧ (l = (row.front j).left ∨ l = (row.front j).right)

open LaunchSpeeds (characteristic) in
private theorem rare_read {L : Localize.LineSolver G base} {models : LineFans L}
    {f : FrontConvergence.Front} (src : FanReadout.Source models R c ε w f)
    (kind : readKind f.kind = .rare)
    (hl : G.soundSpeed f.left ∈ Icc a.cMin a.cMax)
    (hr : G.soundSpeed f.right ∈ Icc a.cMin a.cMax) :
    |velocity f.right - velocity f.left| ≤ 2*ε ∧
    oriented w f.speed ∈ Icc a.cMin a.cMax := by
  cases src with
  | residual => contradiction
  | @wave g δ v edge mesh fits adj =>
    obtain ⟨x,l,r,k,d⟩ := g
    change InitialFans.Edge G base δ l (k,d) r at edge
    change G.soundSpeed l ∈ Icc a.cMin a.cMax at hl
    change G.soundSpeed r ∈ Icc a.cMin a.cMax at hr
    cases edge with
    | shock drop =>
      cases k <;> simp [FanReadout.physical,drop,readKind] at kind
    | stationary => simp [FanReadout.physical,readKind] at kind
    | rare rise size strength _ law =>
      refine ⟨?_,?_⟩
      · change |velocity r - velocity l| ≤ _
        rw [strength,abs_of_pos rise]
        exact size.trans mesh
      · rcases law with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;>
          simp only [LaunchSpeeds.Front.Fits, LaunchSpeeds.Front.interval, characteristic,
            rise.not_gt, FanReadout.family, FanReadout.physical, oriented, reduceCtorEq,
            ite_false, ite_true, mem_Ioo] at fits ⊢ <;>
          constructor <;> linarith only [fits.1, fits.2, hl.1, hl.2, hr.1, hr.2]

theorem End.laws {L : Localize.LineSolver G base} {models : LineFans L}
    (e : End G row w l v)
    (d : FanReadout.RowData models (a.subflightBox m).states R c ε r t row)
    (mem : l ∈ (a.subflightBox m).states) :
    PhysicalEnd G (a.subflightBox m).states ε w l v ∧
      oriented w v ∈ Icc a.cMin a.cMax := by
  rcases e with he | ⟨j,rfl,hk,rfl,side⟩
  · refine ⟨Or.inl he,?_⟩
    cases w <;> simpa [he,oriented] using a.speed_mem ((a.subflightBox m).subset mem)
  · obtain ⟨hl,hr⟩ := d.states j
    have edge := PhysicalEdge.of_source (d.source j)
    rw [hk] at edge
    have ⟨size,speed⟩ := rare_read (a := a) (d.source j) hk
      (a.speed_mem ((a.subflightBox m).subset hl)) (a.speed_mem ((a.subflightBox m).subset hr))
    have both := PhysicalEnd.of_rare hl hr edge size
    exact ⟨side.elim (fun h => h.symm ▸ both.1) (fun h => h.symm ▸ both.2),speed⟩

/-- A label can be encountered in many slots. In one slot a strip of
length at most one contains at most one of its lifts, provided that at
a full turn the two ends do not both include the seam. -/
theorem injective_of_lifts {n : ℕ} {x y : ℝ}
    (e : Fin n ↪ LocalFans.Lift row) (short : y ≤ x + 1)
    (mem : ∀ i, LocalFans.pos row (e i) 0 ∈ Icc x y)
    (seam : y = x + 1 → ∀ i j, LocalFans.pos row (e i) 0 = x →
      LocalFans.pos row (e j) 0 = y → (e i).1 ≠ (e j).1) :
    Function.Injective (fun i => (e i).1) := by
  have le (i j : Fin n) (eq : (e i).1 = (e j).1) : (e i).2 ≤ (e j).2 := by
    by_contra! h
    have hgap : LocalFans.pos row (e j) 0 + 1 ≤ LocalFans.pos row (e i) 0 := by
      have hz : ((e j).2 : ℝ) + 1 ≤ (e i).2 := by exact_mod_cast h
      simp only [LocalFans.pos,eq,mul_zero,add_zero,add_assoc]
      exact add_le_add_right hz _
    have h₁ := (mem j).1
    have h₂ := (mem i).2
    exact seam (by linarith) j i (by linarith) (by linarith) eq.symm
  intro i j he
  exact e.injective (Prod.ext he (le_antisymm (le i j he) (le j i he.symm)))

/-- Open spatial gaps persist at a time cut. A different right trace
there would force a positive L¹ discrepancy on a fixed spatial interval
as the time approaches the cut. -/
theorem Rows.closedGap (h : Rows a m r u z) {i : ℕ}
    (trace : ∀ t ∈ I, ∀ x ∈ Ioo (p.pos t i) (p.pos t (i+1)), r.profile t x = l)
    (sub : closure I ⊆ Icc u z) :
    ∀ t ∈ closure I, ∀ x ∈ Ioo (p.pos t i) (p.pos t (i+1)), r.profile t x = l := by
  have cont (i : ℕ) : Continuous (fun t => p.pos t i) := by unfold pos; fun_prop
  intro t ht x hx
  have ht' := sub ht
  have per := h.periodic t ht'
  have cr := (h.data t ht').right per x
  by_contra ne
  let d := dist (r.profile t x) l / 2
  have hd : 0 < d := half_pos (dist_pos.mpr ne)
  have close : ∀ᶠ y in 𝓝[≥] x, d < dist (r.profile t y) l :=
    ((cr.tendsto.dist tendsto_const_nhds).eventually
      (lt_mem_nhds (show d < dist (r.profile t x) l from
        half_lt_self (dist_pos.mpr ne))))
  obtain ⟨y,hy,low⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp close
  obtain ⟨q,hq,hqy⟩ := exists_between (lt_min hy hx.2)
  have posArea : 0 < (q-x) * d := mul_pos (sub_pos.mpr hq) hd
  let N := ⌈q-x⌉₊
  have small : ∀ᶠ τ in 𝓝 t, (N * h.history.rate) * |t-τ| < (q-x) * d := by
    have hc : Continuous (fun τ : ℝ => (N * h.history.rate) * |t-τ|) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using posArea))
  have near : ∀ᶠ τ in 𝓝 t, p.pos τ i < x ∧ q < p.pos τ (i+1) :=
    ((cont i).continuousAt.eventually (gt_mem_nhds hx.1)).and
      ((cont (i+1)).continuousAt.eventually (lt_mem_nhds (hqy.trans_le (min_le_right _ _))))
  have := mem_closure_iff_nhdsWithin_neBot.mp ht
  have within : ∀ᶠ τ in 𝓝[I] t, τ ∈ I := self_mem_nhdsWithin
  obtain ⟨τ,hτ,err,hx',hq'⟩ := (within.and
    ((small.and near).filter_mono nhdsWithin_le_nhds)).exists
  have hτ' := sub (subset_closure hτ)
  have gap := h.history.window_gap hq.le (Nat.le_ceil _) ht' hτ' per (h.periodic τ hτ')
  have pd : Function.Periodic (fun y => dist (r.profile t y) (r.profile τ y)) 1 := by
    intro y
    simp only [per y,h.periodic τ hτ' y]
  have hi' : IntervalIntegrable (fun y => dist (r.profile t y) (r.profile τ y)) volume x q := by
    apply pd.intervalIntegrable₀ one_ne_zero
    simp only [dist_eq_norm]
    exact ((h.history.integrable ht').sub (h.history.integrable hτ')).norm
  apply (gap.trans_lt err).not_ge
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on hq.le intervalIntegrable_const hi'
  intro y' hy'
  rw [trace τ hτ y' ⟨hx'.trans_le hy'.1,hy'.2.trans_lt hq'⟩]
  exact (show d < dist (r.profile t y') l from
    low ⟨hy'.1,hy'.2.trans_lt (hqy.trans_le (min_le_left _ _))⟩).le

theorem Rows.closedCells (h : Rows a m r u z) (cells : p.Cells r.profile I)
    (sub : closure I ⊆ Icc u z) : p.Cells r.profile (closure I) := by
  have cont (i : ℕ) : Continuous (fun t => p.pos t i) := by unfold pos; fun_prop
  refine ⟨fun _ ht i hi => le_on_closure (fun t ht => cells.ordered t ht i hi)
    (cont i).continuousOn (cont (i+1)).continuousOn ht,?_⟩
  intro t ht i hi
  exact h.closedGap (p := p) (i := i) (fun τ hτ => cells.trace τ hτ i hi) sub t ht

/-- Physical order is kept up to this point. The only exceptional first
state is an empty strip with coincident ends and no spatial gap to sample. -/
structure Sample (G : Gas) (r : OneStep.Run) (t : ℝ) (row : RunInput.Row)
    (w : Bool) (p : Subflight) : Prop where
  read : ∃ e : Fin p.n ↪ Fin row.m, p.Reads row e
  empty : p.n = 0 → p.pos t 0 = p.pos t 1 → ∃ x, p.state 0 = r.profile t x
  left : End G row w (p.state 0) (p.v 0)
  right : End G row w (p.state p.n) (p.v (p.n+1))

/-- Convert a list of spatial copies into the embedding for regular_of_row.
The seam test is vacuous on shorter strips. -/
theorem Sample.of_lifts (e : Fin p.n ↪ LocalFans.Lift row)
    (short : p.pos t (p.n+1) ≤ p.pos t 0 + 1)
    (order : ∀ i < p.n+1, p.pos t i ≤ p.pos t (i+1))
    (place : ∀ i, LocalFans.pos row (e i) 0 = p.pos t (i.val+1))
    (seam : p.pos t (p.n+1) = p.pos t 0 + 1 → ∀ i j : Fin p.n,
      p.pos t (i.val+1) = p.pos t 0 → p.pos t (j.val+1) = p.pos t (p.n+1) →
      (e i).1 ≠ (e j).1)
    (left : ∀ i, p.state i.val = (row.front (e i).1).left)
    (right : ∀ i, p.state (i.val+1) = (row.front (e i).1).right)
    (family : ∀ i, p.family i.val = row.family (e i).1)
    (kind : ∀ i, p.kind i.val = readKind (row.front (e i).1).kind)
    (speed : ∀ i, p.v (i.val+1) = (row.front (e i).1).speed)
    (empty : p.n = 0 → p.pos t 0 = p.pos t 1 → ∃ x, p.state 0 = r.profile t x)
    (lo : End G row w (p.state 0) (p.v 0))
    (hi : End G row w (p.state p.n) (p.v (p.n+1))) :
    Sample G r t row w p := by
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.n+1) : p.pos t i ≤ p.pos t j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (order j hj)
  have mem (i) : LocalFans.pos row (e i) 0 ∈ Icc (p.pos t 0) (p.pos t (p.n+1)) := by
    rw [place]
    exact ⟨mono _ _ (Nat.zero_le _) (by omega),mono _ _ (by omega) le_rfl⟩
  have inj := injective_of_lifts e short mem (fun eq i j hi hj =>
    seam eq i j ((place i).symm.trans hi) ((place j).symm.trans hj))
  exact ⟨⟨⟨_,inj⟩,left,right,family,kind,speed⟩,empty,lo,hi⟩

def orient (base : State) (w : Bool) (p : Subflight) :=
  if w then p else p.reflect base

def flow (base : State) (w : Bool) (U : Flow) :=
  if w then U else reflectFlow base U

theorem orient_cells {U : Flow} (cells : p.Cells U I) (base : State) (w : Bool) :
    (orient base w p).Cells (flow base w U) I := by
  cases w
  · exact cells.reflect base
  · exact cells

/-- One sample suffices for the speed, jump and variation laws. The
ceiling covers the intermediate states of zero length spatial cells. -/
theorem Rows.regular_of_sample (h : Rows a m r u z) (cap : Cap r A) (small : A ≤ a.δ)
    (ht : t ∈ I) (time : t ∈ Icc u z) (cells : p.Cells r.profile I)
    (sample : Sample G r t (h.row t) w p) :
    let f := orient base w p
    f.Regular (h.bounds cap) (flow base w r.profile) (p.D G.soundSpeed a.cMax r.profile) I ∧
    (∀ j ≤ f.n, G.soundSpeed (f.state j) ≤ a.cMax) ∧
    f.v 0 ∈ Icc a.cMin a.cMax ∧ f.v (f.n+1) ∈ Icc a.cMin a.cMax := by
  obtain ⟨e,read⟩ := sample.read
  have d := h.data t time
  have first : p.state 0 ∈ (a.subflightBox m).states := by
    by_cases hn : p.n = 0
    · rcases (cells.ordered t ht 0 (Nat.zero_lt_succ _)).eq_or_lt with he | lt
      · obtain ⟨x,hx⟩ := sample.empty hn he
        rw [hx]
        exact h.inside time x
      · obtain ⟨x,hx⟩ := exists_between lt
        rw [← cells.trace t ht 0 (Nat.zero_lt_succ _) x hx]
        exact h.inside time x
    · let i : Fin p.n := ⟨0,Nat.pos_of_ne_zero hn⟩
      exact (read.left i).symm ▸ (d.states (e i)).1
  have inside : ∀ j ≤ p.n, p.state j ∈ (a.subflightBox m).states := by
    rintro (_ | j) hj
    · exact first
    · exact (read.right ⟨j,hj⟩).symm ▸ (d.states (e ⟨j,hj⟩)).2
  have ceiling (j) (hj : j ≤ p.n) :=
    (a.speed_mem ((a.subflightBox m).subset (inside j hj))).2
  obtain ⟨hl,vl⟩ := sample.left.laws d first
  obtain ⟨hr,vr⟩ := sample.right.laws d (inside _ le_rfl)
  refine ⟨a.regular_of_row m cap.unit h.mesh small d read first (cap.sound t) hl hr cells,?_⟩
  cases w with
  | true => exact ⟨ceiling,vl,vr⟩
  | false =>
    refine ⟨fun j _ => ceiling (p.n-j) (Nat.sub_le _ _),?_,?_⟩
    · simpa only [orient, oriented, Bool.false_eq_true, ite_false, reflect, Nat.sub_zero] using vr
    · simpa only [orient, oriented, Bool.false_eq_true, ite_false, reflect, Nat.sub_self] using vl

/-- The trace field describes the desired wave observations at time
cuts. Reflection applies only to the physical subflights. -/
def grid (base : State) (w : Bool) (P : FlightGrid s b) : FlightGrid s b :=
  {P with flight := fun i => orient base w (P.flight i)}

variable {P : FlightGrid s b} {h : Rows a m r u z}

/-- Geometric information on the open slots. Repeated cuts impose no
conditions, and the row used for each read can be chosen independently. -/
structure OnGrid (h : Rows a m r u z) (w : Bool) (P : FlightGrid s b) : Prop where
  time : s < b
  sub : Icc s b ⊆ Icc u z
  slot : ∀ i < P.grid.size, P.grid.cut i < P.grid.cut (i+1) →
    (P.flight i).Cells r.profile (P.grid.cell i) ∧
    ∃ t ∈ P.grid.cell i, Sample G r t (h.row t) w (P.flight i)

/-- Glue the closed pieces by induction on the cuts. -/
private theorem continuous_grid {D : ℝ → ℝ} (g : Grid s b)
    (piece : ∀ i < g.size, g.cut i < g.cut (i+1) →
      ContinuousOn D (Icc (g.cut i) (g.cut (i+1)))) :
    ContinuousOn D (Icc s b) := by
  have aux (j) (hj : j ≤ g.size) : ContinuousOn D (Icc s (g.cut j)) := by
    induction j with
    | zero => rw [g.first,Icc_self]; exact continuousOn_singleton _ _
    | succ j ih =>
      have prev := ih (Nat.le_of_succ_le hj)
      rcases (g.step j).eq_or_lt with eq | lt
      · rwa [← eq]
      · rw [← Icc_union_Icc_eq_Icc (g.first.ge.trans (g.mono (Nat.zero_le j))) lt.le]
        exact prev.union_of_isClosed (piece _ hj lt) isClosed_Icc isClosed_Icc
  simpa only [g.last] using aux _ le_rfl

namespace OnGrid
variable (g : OnGrid h w P) (cap : Cap r A) (small : A ≤ a.δ)
  {i : ℕ} (hi : i < P.grid.size) (lt : P.grid.cut i < P.grid.cut (i+1))

include g hi lt in
theorem closed : ((grid base w P).flight i).Cells (flow base w r.profile)
    (Icc (P.grid.cut i) (P.grid.cut (i+1))) := by
  have eq : closure (P.grid.cell i) = Icc (P.grid.cut i) (P.grid.cut (i+1)) :=
    closure_Ioo lt.ne
  rw [← eq]
  exact orient_cells (h.closedCells (g.slot i hi lt).1 (by
    rw [eq]
    exact (P.grid.sub hi).trans g.sub)) base w

include g cap small hi lt in
theorem laws :
    let f := (grid base w P).flight i
    f.Laws (h.bounds cap) ∧ (∀ j ≤ f.n, G.soundSpeed (f.state j) ≤ a.cMax) ∧
      f.v 0 ∈ Icc a.cMin a.cMax ∧ f.v (f.n+1) ∈ Icc a.cMin a.cMax := by
  obtain ⟨cells,t,ht,sample⟩ := g.slot i hi lt
  have facts := h.regular_of_sample cap small ht (g.sub (P.grid.sub hi
    (Ioo_subset_Icc_self ht))) cells sample
  exact ⟨facts.1.toLaws,facts.2⟩

include g cap small in
/-- Grid interface for a width specified by its endpoints. Its continuity
is a consequence of the row history and the closed cell formula. -/
theorem regular {D : ℝ → ℝ}
    (width : ∀ i < P.grid.size, P.grid.cut i < P.grid.cut (i+1) →
      EqOn D (((grid base w P).flight i).D G.soundSpeed a.cMax (flow base w r.profile))
        (Icc (P.grid.cut i) (P.grid.cut (i+1)))) :
    (grid base w P).Regular (h.bounds cap) (flow base w r.profile) D := by
  refine ⟨continuous_grid P.grid ?_, fun he => (g.time.ne he).elim, ?_⟩
  · intro i hi lt
    let f := (grid base w P).flight i
    have cont : Continuous (fun t => Real.sqrt a.cMax * ∑ j ∈ Finset.range (f.n+1),
        (f.pos t (j+1) - f.pos t j) * (f.root G.soundSpeed j)⁻¹) := by
      unfold pos
      fun_prop
    exact cont.continuousOn.congr fun t ht => (width i hi lt ht).trans
      ((g.closed hi lt).width_eq ht a.max_pos.le G.soundSpeed)
  · intro i hi lt
    exact ⟨(g.laws cap small hi lt).1, orient_cells (g.slot i hi lt).1 base w,
      fun _ ht => width i hi lt (Ioo_subset_Icc_self ht)⟩

end OnGrid

variable {T : FiniteStrips.Run} {J : Decay.Piece}

/-- One turn of the terminal lift gives the shortness test used by
Placed, in the original spatial order for either orientation. -/
theorem short_of_lift (base : State) (w : Bool)
    (short : FiniteStrips.Short J) (lift : FiniteStrips.Lift (T.curve t))
    (ends : T.curve t J.1 = (orient base w p).pos t 0 ∧
      T.curve t J.2 = (orient base w p).pos t ((orient base w p).n+1)) :
    p.pos t (p.n+1) ≤ p.pos t 0 + 1 := by
  have tr : T.curve t (J.1+1) = T.curve t J.1 + 1 := by
    simpa only [Int.cast_one] using lift.translate J.1 1
  have gap := (lift.mono short.2).trans_eq tr
  rw [ends.1,ends.2] at gap
  cases w with
  | true => exact gap
  | false =>
    change (p.reflect base).pos t (p.n+1) ≤ (p.reflect base).pos t 0 + 1 at gap
    rw [reflect_pos,reflect_pos,Nat.sub_self,Nat.sub_zero] at gap
    linarith only [gap]

/-- At a full turn, assignment by the terminal side tests rules out
taking both copies of a boundary front. No side data are needed for
fronts strictly between the two curves. -/
theorem seam_of_sides (w : Bool) (e : Fin p.n ↪ LocalFans.Lift row)
    (place : ∀ i, LocalFans.pos row (e i) 0 = p.pos t (i.val+1))
    (short : FiniteStrips.Short J)
    (side : Fin row.m → ℝ → Prop) (mono : ∀ j, Antitone (side j))
    (keep : ∀ i, p.pos t (i.val+1) = p.pos t 0 ∨ p.pos t (i.val+1) = p.pos t (p.n+1) →
      side (e i).1 (J.1 - oriented w (e i).2) ∧ ¬side (e i).1 (J.2 - oriented w (e i).2))
    (full : p.pos t (p.n+1) = p.pos t 0 + 1) (i j : Fin p.n)
    (lo : p.pos t (i.val+1) = p.pos t 0) (hi : p.pos t (j.val+1) = p.pos t (p.n+1)) :
    (e i).1 ≠ (e j).1 := by
  intro eq
  have left := keep i (.inl lo)
  have right := keep j (.inr hi)
  have lpos := (place i).trans lo
  have rpos := (place j).trans (hi.trans full)
  simp only [LocalFans.pos,eq,mul_zero,add_zero] at lpos rpos
  rw [eq] at left
  cases w <;> simp only [oriented,Bool.false_eq_true,ite_false,ite_true] at left right
  · exact left.2 (mono _ (by linarith only [short.2,lpos,rpos]) right.1)
  · exact right.2 (mono _ (by linarith only [short.2,lpos,rpos]) left.1)

/-- The width of the chosen strip uses the same velocity-independent
weight in reflected coordinates. Endpoint identification is required
on the closed slots, including interactions. -/
structure Strip (h : Rows a m r u z) (w : Bool) (P : FlightGrid s b)
    (T : FiniteStrips.Run) (J : Decay.Piece) : Prop extends OnGrid h w P where
  short : FiniteStrips.Short J
  lift : FiniteStrips.Lift (T.curve s)
  weight : ∀ t ∈ Icc s b, ∀ x,
    T.weight t x = Real.sqrt (a.cMax / G.soundSpeed (r.profile t (oriented w x)))
  ends : ∀ i < P.grid.size, P.grid.cut i < P.grid.cut (i+1) →
    ∀ t ∈ Icc (P.grid.cut i) (P.grid.cut (i+1)),
      let f := (grid base w P).flight i
      T.curve t J.1 = f.pos t 0 ∧ T.curve t J.2 = f.pos t (f.n+1)

namespace Strip

variable (g : Strip h w P T J) (cap : Cap r A) (small : A ≤ a.δ)

include g small in
/-- Directly supplies the regular field for the physical spatial integral
in FiniteStrips.Run. No continuity or bound on that integral is assumed. -/
theorem regular :
    (grid base w P).Regular (h.bounds cap) (flow base w r.profile) (T.D J) := by
  apply g.toOnGrid.regular cap small
  intro i hi lt t ht
  obtain ⟨hl,hr⟩ := g.ends i hi lt t ht
  have eq : T.weight t = fun x => Real.sqrt (a.cMax /
      G.soundSpeed (flow base w r.profile t x)) := by
    funext x
    rw [g.weight t (P.grid.sub hi ht)]
    cases w <;> rfl
  simp only [FiniteStrips.Run.D, FiniteStrips.Run.slice, FiniteStrips.width,
    FiniteStrips.mapEnds, hl, hr, eq, D, weighted, Function.comp_apply]

include g in
/-- The weight fields used with the terminal and initial slices are
uniform on the full strip, including both endpoints. -/
theorem weights (ht : t ∈ Icc s b) :
    (∀ x, 1 ≤ T.weight t x ∧ |T.weight t x| ≤ Real.sqrt (a.cMax / a.cMin)) ∧
    ∀ x y, IntervalIntegrable (T.weight t) volume x y := by
  constructor
  · intro x
    rw [g.weight t ht]
    have mem := a.speed_mem ((a.subflightBox m).subset
      (h.inside (g.sub ht) (oriented w x)))
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine ⟨?_,Real.sqrt_le_sqrt (div_le_div_of_nonneg_left a.max_pos.le a.min_pos mem.1)⟩
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt ((one_le_div (a.min_pos.trans_le mem.1)).mpr mem.2)
  · rw [funext (g.weight t ht)]
    exact h.integrable (g.sub ht) (fun l => Real.sqrt (a.cMax / G.soundSpeed l)) w

private theorem advance_pos {i : ℕ} {x y : ℝ} (hxy : x ≤ y)
    (hv : p.v i ∈ Icc a.cMin a.cMax) :
    p.pos y i - p.pos x i ∈ Icc (a.cMin * (y-x)) (a.cMax * (y-x)) := by
  rw [pos,pos,add_sub_add_left_eq_sub,← sub_mul,mul_comm (y-x) (p.v i)]
  exact ⟨mul_le_mul_of_nonneg_right hv.1 (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_right hv.2 (sub_nonneg.mpr hxy)⟩

include g cap small in
theorem movement {i : ℕ} (hi : i < P.grid.size) :
    let x := P.grid.cut i
    let y := P.grid.cut (i+1)
    T.curve y J.1 - T.curve x J.1 ∈ Icc (a.cMin * (y-x)) (a.cMax * (y-x)) ∧
    T.curve y J.2 - T.curve x J.2 ∈ Icc (a.cMin * (y-x)) (a.cMax * (y-x)) := by
  dsimp only
  rcases (P.grid.step i).eq_or_lt with eq | lt
  · simp [eq]
  obtain ⟨hl,hr⟩ := g.ends i hi lt _ (left_mem_Icc.mpr lt.le)
  obtain ⟨hl',hr'⟩ := g.ends i hi lt _ (right_mem_Icc.mpr lt.le)
  rw [hl,hr,hl',hr']
  have ⟨_,_,vl,vr⟩ := g.toOnGrid.laws cap small hi lt
  exact ⟨advance_pos lt.le vl,advance_pos lt.le vr⟩

/-- The two speed bounds come from the same chart as the integral. The
initial length bound follows from order and translation of the lift. -/
def edges (g : Strip h w P T J) (cap : Cap r A) (small : A ≤ a.δ) (upper : a.cMax ≤ C) :
    Edges (grid base w P) (h.bounds cap) a.cMin C where
  left t := T.curve t J.1
  right t := T.curve t J.2
  speed := a.min_pos
  advance _ hi := (g.movement cap small hi).1.1
  forward i hi := sub_nonneg.mp ((mul_nonneg a.min_pos.le
    (sub_nonneg.mpr (P.grid.step i))).trans (g.movement cap small hi).2.1)
  upper i hi := (g.movement cap small hi).2.2.trans
    (mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr (P.grid.step i)))
  short := by
    have tr : T.curve s (J.1+1) = T.curve s J.1 + 1 := by
      simpa only [Int.cast_one] using g.lift.translate J.1 1
    exact sub_le_iff_le_add'.mpr ((g.lift.mono g.short.2).trans_eq tr)
  ends i hi lt t he := g.ends i hi lt t (by
    rcases he with rfl | rfl
    · exact left_mem_Icc.mpr lt.le
    · exact right_mem_Icc.mpr lt.le)
  ceiling _ hi lt := (g.toOnGrid.laws cap small hi lt).2.1

/-- Only the clock and the two transit roster identifications are
needed beyond the geometry, the row data and the numerical comparisons. -/
def data (g : Strip h w P T J) (cap : Cap r A) (small : A ≤ a.δ)
    (q : Period (h.bounds cap)) (upper : a.cMax ≤ q.C)
    (clock : Clock q.diagram q.n P.grid)
    (read : clock.Readout (P := grid base w P)
      ((g.edges cap small upper).strip (g.regular cap small) g.time) q.travel) :
    Data q (flow base w r.profile) a.cMin s b (T.D J) where
  grid := grid base w P
  time := g.time
  regular := g.regular cap small
  clock := clock
  edges := g.edges cap small upper
  read := read

end Strip

/-- All eligible intervals may use different refinements. The period,
chart, error constants, floor, oriented flow and physical run are shared. -/
def family {X : FiniteStrips.Model} {i : ℕ}
    (cap : Cap r A) (small : A ≤ a.δ) (q : Period (h.bounds cap)) (upper : a.cMax ≤ q.C)
    (P : ∀ J, Sound.eligible X i J → FlightGrid (X.T i) (X.T (i+1)))
    (g : ∀ J hj, Strip h w (P J hj) T J)
    (clock : ∀ J hj, Clock q.diagram q.n (P J hj).grid)
    (read : ∀ J hj, (clock J hj).Readout (P := grid base w (P J hj))
      (((g J hj).edges cap small upper).strip ((g J hj).regular cap small) (g J hj).time) q.travel) :
    FamilyData q (flow base w r.profile) a.cMin X i T :=
  fun J hj => (g J hj).data cap small q upper (clock J hj) (read J hj)

section Gaps

/-! A way to verify the open slots using just positions and one physical
sample. Between two consecutive affine cuts the spacetime region is
convex. At an ordinary point off the lifted fronts the state is locally
constant. The path history removes the exceptional times. -/

variable {i : ℕ} {x y : ℝ}

private theorem gap_convex (p : Subflight) (i : ℕ) (s b : ℝ) :
    Convex ℝ {q : ℝ × ℝ | q.1 ∈ Ioo s b ∧ q.2 ∈ Ioo (p.pos q.1 i) (p.pos q.1 (i+1))} := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩ ⟨u,y⟩ ⟨hu,hy⟩ k j hk hj one
  refine ⟨convex_Ioo s b ht hu hk hj one,?_⟩
  have eq (l : ℕ) : p.pos (k*t+j*u) l = k * p.pos t l + j * p.pos u l := by
    unfold pos
    linear_combination -p.x l * one
  change k*x+j*y ∈ Ioo (p.pos (k*t+j*u) i) (p.pos (k*t+j*u) (i+1))
  rw [eq,eq]
  have mix {a b c d : ℝ} (ab : a < b) (cd : c < d) : k*a+j*c < k*b+j*d := by
    rcases hk.eq_or_lt with he | pos
    · have hj' : 0 < j := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ab.le hk)
        (mul_lt_mul_of_pos_left cd hj')
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ab pos)
        (mul_le_mul_of_nonneg_left cd.le hj)
  exact ⟨mix hx.1 hy.1,mix hx.2 hy.2⟩

private theorem constant_gap (h : Rows a m r u z) (F : Finset ℝ) (lt : s < b)
    (sub : Icc s b ⊆ Icc u z)
    (wide : ∀ t ∈ Ioo s b, p.pos t i < p.pos t (i+1))
    (off : ∀ t ∈ Ioo s b, t ∉ F → ∀ x ∈ Ioo (p.pos t i) (p.pos t (i+1)),
      ∀ᶠ q : ℝ × ℝ in 𝓝 (t,x), r.profile q.1 q.2 = r.profile t x) :
    ∃ l, ∀ t ∈ Ioo s b, ∀ x ∈ Ioo (p.pos t i) (p.pos t (i+1)), r.profile t x = l := by
  induction F using Finset.induction_on generalizing s b with
  | empty =>
    let S := {q : ℝ × ℝ | q.1 ∈ Ioo s b ∧ q.2 ∈ Ioo (p.pos q.1 i) (p.pos q.1 (i+1))}
    have : PreconnectedSpace S :=
      isPreconnected_iff_preconnectedSpace.mp (gap_convex p i s b).isPreconnected
    have loc : IsLocallyConstant (fun q : S => r.profile q.val.1 q.val.2) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro q
      exact (continuous_subtypeVal.tendsto q).eventually
        (off _ q.property.1 (Finset.notMem_empty _) _ q.property.2)
    obtain ⟨τ,hτ⟩ := Set.nonempty_Ioo.mpr lt
    obtain ⟨y,hy⟩ := Set.nonempty_Ioo.mpr (wide τ hτ)
    exact ⟨r.profile τ y,fun t ht x hx =>
      loc.apply_eq_of_preconnectedSpace ⟨(t,x),ht,hx⟩ ⟨(τ,y),hτ,hy⟩⟩
  | @insert t F _ ih =>
    have step {x y : ℝ} (xy : x < y) (hx : s ≤ x) (hy : y ≤ b) (out : t ∉ Ioo x y) :
        ∃ l, ∀ τ ∈ Icc x y, ∀ m ∈ Ioo (p.pos τ i) (p.pos τ (i+1)), r.profile τ m = l := by
      have sub' := (Icc_subset_Icc hx hy).trans sub
      have small := Ioo_subset_Ioo hx hy
      obtain ⟨l,hl⟩ := ih xy sub' (fun τ hτ => wide τ (small hτ)) (fun τ hτ ne =>
        off τ (small hτ) (by
          rw [Finset.mem_insert]
          exact not_or.mpr ⟨fun eq => out (eq ▸ hτ),ne⟩))
      have hc := h.closedGap (p := p) (i := i) hl (by rwa [closure_Ioo xy.ne])
      rw [closure_Ioo xy.ne] at hc
      exact ⟨l,hc⟩
    by_cases hin : t ∈ Ioo s b
    · obtain ⟨l,hl⟩ := step hin.1 le_rfl hin.2.le (by simp)
      obtain ⟨k,hk⟩ := step hin.2 hin.1.le le_rfl (by simp)
      obtain ⟨x,hx⟩ := Set.nonempty_Ioo.mpr (wide t hin)
      have eq := (hk t ⟨le_rfl,hin.2.le⟩ x hx).symm.trans (hl t ⟨hin.1.le,le_rfl⟩ x hx)
      refine ⟨l,?_⟩
      intro τ hτ x hx
      rcases le_total τ t with hτt | htτ
      · exact hl τ ⟨hτ.1.le,hτt⟩ x hx
      · exact (hk τ ⟨htτ,hτ.2.le⟩ x hx).trans eq
    · obtain ⟨l,hl⟩ := step lt le_rfl le_rfl hin
      exact ⟨l,fun τ hτ => hl τ (Ioo_subset_Icc_self hτ)⟩

/-- Adjacent cuts in order at both endpoints either coincide throughout
the slot or enclose a positive gap at every interior time. -/
private theorem order_gap (hs : p.pos s i ≤ p.pos s (i+1))
    (hb : p.pos b i ≤ p.pos b (i+1)) :
    (∀ t ∈ Ioo s b, p.pos t i = p.pos t (i+1)) ∨
    (∀ t ∈ Ioo s b, p.pos t i < p.pos t (i+1)) := by
  unfold pos at *
  rcases lt_trichotomy (p.v i) (p.v (i+1)) with h | h | h
  · exact .inr fun t ht => by linarith only [hs,mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr h)]
  · rw [h] at hs ⊢
    rcases (le_of_add_le_add_right hs).eq_or_lt with eq | lt
    · exact .inl fun _ _ => by rw [eq]
    · exact .inr fun _ _ => add_lt_add_left lt _
  · exact .inr fun t ht => by linarith only [hb,mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr h)]

/-- A single spatial sample, with integer translates. In a front-free
strip one point of its gap supplies the state. If the strip has collapsed
the chosen trace may be observed anywhere in the row. -/
structure Placed (G : Gas) (r : OneStep.Run) (t : ℝ) (row : RunInput.Row)
    (w : Bool) (p : Subflight) where
  e : Fin p.n ↪ LocalFans.Lift row
  place : ∀ i, LocalFans.pos row (e i) 0 = p.pos t (i.val+1)
  short : p.pos t (p.n+1) ≤ p.pos t 0 + 1
  seam : p.pos t (p.n+1) = p.pos t 0 + 1 → ∀ i j : Fin p.n,
    p.pos t (i.val+1) = p.pos t 0 → p.pos t (j.val+1) = p.pos t (p.n+1) →
    (e i).1 ≠ (e j).1
  left : ∀ i, p.state i.val = (row.front (e i).1).left
  right : ∀ i, p.state (i.val+1) = (row.front (e i).1).right
  family : ∀ i, p.family i.val = row.family (e i).1
  kind : ∀ i, p.kind i.val = readKind (row.front (e i).1).kind
  speed : ∀ i, p.v (i.val+1) = (row.front (e i).1).speed
  empty : p.n = 0 → ∃ x, p.state 0 = r.profile t x ∧
    (p.pos t 0 < p.pos t 1 → x ∈ Ioo (p.pos t 0) (p.pos t 1))
  lo : End G row w (p.state 0) (p.v 0)
  hi : End G row w (p.state p.n) (p.v (p.n+1))

theorem Placed.sample (d : Placed G r t row w p) (order : ∀ i < p.n+1, p.pos t i ≤ p.pos t (i+1)) :
    Sample G r t row w p :=
  .of_lifts d.e d.short order d.place d.seam d.left d.right d.family d.kind d.speed
    (fun hn _ => (d.empty hn).imp fun _ hx => hx.1) d.lo d.hi

private theorem Placed.point (d : Placed G r t row w p)
    (gaps : LocalFans.InGaps row 0 (r.profile t))
    (hi : i < p.n+1) (wide : p.pos t i < p.pos t (i+1))
    (clear : ∀ q, LocalFans.pos row q 0 ∉ Ioo (p.pos t i) (p.pos t (i+1))) :
    ∃ x ∈ Ioo (p.pos t i) (p.pos t (i+1)), r.profile t x = p.state i := by
  obtain ⟨x,hx⟩ := Set.nonempty_Ioo.mpr wide
  cases i with
  | zero =>
    by_cases hn : p.n = 0
    · obtain ⟨y,hy,hy'⟩ := d.empty hn
      exact ⟨y,hy' wide,hy.symm⟩
    let j : Fin p.n := ⟨0,Nat.pos_of_ne_zero hn⟩
    refine ⟨x,hx,(gaps.left (d.e j) x ?_ ?_).trans (d.left j).symm⟩
    · rw [d.place]; exact hx.2
    · intro q hq
      rw [d.place]
      exact le_of_not_gt fun bad => clear q ⟨hx.1.trans hq,bad⟩
  | succ i =>
    let j : Fin p.n := ⟨i,by omega⟩
    refine ⟨x,hx,(gaps.right (d.e j) x ?_ ?_).trans (d.right j).symm⟩
    · rw [d.place]; exact hx.1.le
    · intro q hq
      rw [d.place]
      exact le_of_not_gt fun bad => clear q ⟨bad,hq.trans_lt hx.2⟩

variable {L : Localize.LineSolver G base} {fans : LineModels L} {rows : ℝ → RunInput.Row}
  {path : PhysicalPath fans r rows u C ε}

/-- A purely geometric check away from events, plus one placed row. -/
structure Slot (path : PhysicalPath fans r rows u C ε) (w : Bool) (p : Subflight)
    (s b : ℝ) : Prop where
  first : ∀ i < p.n+1, p.pos s i ≤ p.pos s (i+1)
  last : ∀ i < p.n+1, p.pos b i ≤ p.pos b (i+1)
  clear : ∀ t ∈ Ioo s b, t ∉ path.events → ∀ i < p.n+1, ∀ q,
    LocalFans.pos (rows t) q 0 ∉ Ioo (p.pos t i) (p.pos t (i+1))
  sample : ∃ t ∈ Ioo s b, t ∉ path.events ∧ Nonempty (Placed G r t (rows t) w p)

theorem Slot.read (d : Slot path w p s b) (box : path.region ⊆ (a.subflightBox m).states)
    (sub : Icc s b ⊆ Icc u (u+1)) :
    p.Cells r.profile (Ioo s b) ∧ ∃ t ∈ Ioo s b, Sample G r t (rows t) w p := by
  obtain ⟨τ,hτ,ok,⟨sample⟩⟩ := d.sample
  have lt := hτ.1.trans hτ.2
  have interior : Ioo s b ⊆ Ioo u (u+1) :=
    Ioo_subset_Ioo (sub (left_mem_Icc.mpr lt.le)).1 (sub (right_mem_Icc.mpr lt.le)).2
  have order (t) (ht : t ∈ Ioo s b) (i) (hi : i < p.n+1) : p.pos t i ≤ p.pos t (i+1) := by
    rcases order_gap (d.first i hi) (d.last i hi) with eq | strict
    · exact (eq t ht).le
    · exact (strict t ht).le
  refine ⟨⟨order,?_⟩,τ,hτ,sample.sample (order τ hτ)⟩
  intro t ht i hi x hx
  rcases order_gap (d.first i hi) (d.last i hi) with eq | wide
  · exact ((hx.1.trans hx.2).ne (eq t ht)).elim
  obtain ⟨l,trace⟩ := constant_gap (Rows.ofPath path box) path.events lt sub wide (by
    intro y hy good m hm
    have ord := path.gaps y (interior hy) good
    have near := ord.in_gap (path.lifts y (interior hy) good)
      (y := m) (fun q he => d.clear y hy good i hi q (he.symm ▸ hm))
    have tend : Tendsto (fun q : ℝ × ℝ => (q.1-y,q.2)) (𝓝 (y,m)) (𝓝 (0,m)) := by
      simpa using (show Continuous (fun q : ℝ × ℝ => (q.1-y,q.2)) by fun_prop).tendsto (y,m)
    simpa only [add_sub_cancel,add_zero] using tend.eventually near)
  have gaps : LocalFans.InGaps (rows τ) 0 (r.profile τ) := by
    simpa only [add_zero] using (path.gaps τ (interior hτ) ok).states.self_of_nhds
  obtain ⟨y,hy,val⟩ := sample.point gaps hi (wide τ hτ) (d.clear τ hτ ok i hi)
  exact (trace t ht x hx).trans ((trace τ hτ y hy).symm.trans val)

/-- Assemble the open slots from physical path data. The grid may
refine the flight history arbitrarily and may have repeated cuts. -/
theorem OnGrid.ofPath (time : s < b) (sub : Icc s b ⊆ Icc u (u+1))
    (box : path.region ⊆ (a.subflightBox m).states)
    (slots : ∀ i < P.grid.size, P.grid.cut i < P.grid.cut (i+1) →
      Slot path w (P.flight i) (P.grid.cut i) (P.grid.cut (i+1))) :
    OnGrid (Rows.ofPath path box) w P :=
  ⟨time,sub,fun i hi lt => (slots i hi lt).read box ((P.grid.sub hi).trans sub)⟩

end Gaps
end Width.GridRegular
end PeriodicEuler
end
end
