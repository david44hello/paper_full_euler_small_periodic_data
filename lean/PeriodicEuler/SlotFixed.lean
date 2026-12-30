-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlotTravel
public import PeriodicEuler.SlotEnds
public import PeriodicEuler.StrandSeparation

@[expose] public section
noncomputable section
open Set Filter
open scoped Classical Topology
namespace PeriodicEuler
open Crossings PrefixLink.CrossingGeometry
open InitialBoundary (orient)
set_option autoImplicit false

namespace Width.LiveTransit

/-- Reflect positions before taking representatives. The contact roster
omits the zero jumps, which contribute zero to every site. -/
private theorem contact_site (r : RunInput.Row) (w : Bool) (y : ℝ) :
    site (if w then ContactRoster.contacts r else mirrorFronts (ContactRoster.contacts r)) y =
      ∑ j : Fin r.m, if Int.fract (orient w (r.front j).x) = y
        then RunInput.contact (r.front j) else 0 := by
  let g (f : Front) := if Int.fract (orient w f.x) = y then |f.σ| else 0
  have read (l : List Front) :
      site (if w then l else mirrorFronts l) y = (l.map g).sum := by
    cases w
    · simp only [Bool.false_eq_true, ite_false, site, mirrorFronts, List.map_reverse, List.map_map]
      exact (List.reverse_perm _).sum_eq
    rfl
  have zero (f : Front) : (if f.σ ≠ 0 then g f else 0) = g f := by
    by_cases hz : f.σ = 0
    · simp [g,hz]
    exact ite_eq_left hz
  have mass (f : FrontConvergence.Front) : |Drift.stationary f| = RunInput.contact f := by
    cases hf : f.kind <;> simp [Drift.stationary,RunInput.contact,hf]
  let row := List.ofFn fun j => (⟨(r.front j).x, Drift.stationary (r.front j)⟩ : Front)
  have sum := List.sum_map_ite (fun f : Front => f.σ ≠ 0) g (fun _ => 0) row
  rw [read]
  simp only [zero,List.sum_map_zero,add_zero] at sum
  simpa only [row,List.map_ofFn,List.sum_ofFn,Function.comp_def,g,mass,
    ContactRoster.contacts] using sum.symm

private theorem shift_unique {l r x : ℝ} (short : r ≤ l+1) {a b : ℤ}
    (ha : x + a ∈ Ioo l r) (hb : x + b ∈ Ioo l r) : a = b := by
  have le {i j : ℤ} (hi : x + i ∈ Ioo l r) (hj : x + j ∈ Ioo l r) : i ≤ j := by
    by_contra! lt
    have step : (j : ℝ) + 1 ≤ i := by exact_mod_cast lt
    linarith only [short,hi.2,hj.1,step]
  exact le_antisymm (le ha hb) (le hb ha)

open TransitRows

/-- At a nonzero site the clock locates the copy by its integer shift.
On a short open interval there is at most one such shift for each front. -/
private theorem Clock.sum_at_sample {d : Diagram} {n i : ℕ} {s b v δ l r : ℝ}
    {g : Grid s b} (c : Clock d n g) (S : Strip g v δ) (hi : i < g.size)
    {ι : Type} [Fintype ι] (x weight : ι → ℝ)
    (distinct : Function.Injective fun j => Int.fract (x j))
    (read : ∀ y, site (d.stage (c.stage i) .contact) y =
      ∑ j, if Int.fract (x j) = y then weight j else 0)
    (short : r ≤ l+1)
    (inside : ∀ j, weight j ≠ 0 → ∀ k : ℤ,
      x j + k ∈ Icc (S.L (i+1)) (S.R i) ↔ x j + k ∈ Ioo l r) :
    (∑ q ∈ (c.stationary S).active i, |(c.stationary S).σ i q.1|) =
      ∑ j, if ∃ k : ℤ, x j + k ∈ Ioo l r then weight j else 0 := by
  have amp (q : Stationary.Copy ℝ) :
      |(c.stationary S).σ i q.1| = ∑ j, if Int.fract (x j) = q.1 then weight j else 0 := by
    simp only [stationary,ite_eq_left hi,abs_of_nonneg (site_nonneg _ _)]
    exact read _
  simp_rw [amp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases nz : weight j = 0
  · simp [nz]
  have mass : site (d.stage (c.stage i) .contact) (Int.fract (x j)) = weight j := by
    rw [read, Finset.sum_eq_single j, ite_eq_left rfl]
    · exact fun a _ ne => ite_eq_right (fun eq => ne (distinct eq))
    · simp
  have lift (a : ℤ) : Int.fract (x j) + a = x j + ((a - ⌊x j⌋ : ℤ) : ℝ) := by
    rw [Int.fract,Int.cast_sub]
    ring
  have hit (q : Stationary.Copy ℝ) (hq : q ∈ (c.stationary S).active i)
      (eq : Int.fract (x j) = q.1) :
      x j + ((q.2 - ⌊x j⌋ : ℤ) : ℝ) ∈ Ioo l r := by
    apply (inside j nz _).mp
    rw [← lift,eq]
    exact (((c.stationary S).active_iff hi q).mp hq).2
  split
  · rename_i he
    obtain ⟨a,ha⟩ := he
    let q : Stationary.Copy ℝ := ⟨Int.fract (x j),a + ⌊x j⌋⟩
    have mem : q ∈ (c.stationary S).active i := by
      refine (Finset.mem_filter.mp ((c.active_iff S hi q).mpr ⟨?_,mass.symm ▸ nz⟩)).1
      change Int.fract (x j) + ((a + ⌊x j⌋ : ℤ) : ℝ) ∈ _
      rw [lift,add_sub_cancel_right]
      exact (inside j nz a).mpr ha
    rw [Finset.sum_eq_single_of_mem q mem,ite_eq_left (show Int.fract (x j) = q.1 from rfl)]
    rintro ⟨y,k⟩ hk ne
    apply ite_eq_right
    intro eq
    have same : k - ⌊x j⌋ = a := shift_unique short (hit _ hk eq) ha
    exact ne (by change Int.fract (x j) = y at eq; rw [← eq,sub_eq_iff_eq_add.mp same])
  · rename_i none
    exact Finset.sum_eq_zero fun q hq => ite_eq_right fun eq => none ⟨_,hit q hq eq⟩

end Width.LiveTransit

namespace UnitRuns.Full.EndPoint.Partition
open Localize Width Width.LiveTransit Width.TransitRows

/-- For an advancing boundary, persistent equality with a fixed site
would force equal values at the two cuts. A one-sided comparison extends
weakly to each cut, including an arrival exactly at that cut. -/
private theorem fixed_comparison {l r τ X : ℝ} {f : ℝ → ℝ}
    (hτ : τ ∈ Ioo l r) (cont : Continuous f) (step : f l < f r)
    (order : (∀ u ∈ Ioo l r, X < f u) ∨ (∀ u ∈ Ioo l r, f u < X) ∨
      (∀ u ∈ Ioo l r, f u = X)) :
    X ≠ f τ ∧ (f τ < X ↔ f r ≤ X) ∧ (X < f τ ↔ X ≤ f l) := by
  have lt := hτ.1.trans hτ.2
  have left : l ∈ closure (Ioo l r) := by rw [closure_Ioo lt.ne]; exact left_mem_Icc.mpr lt.le
  have right : r ∈ closure (Ioo l r) := by rw [closure_Ioo lt.ne]; exact right_mem_Icc.mpr lt.le
  have lo (le : ∀ u ∈ Ioo l r, X ≤ f u) : X ≤ f l :=
    le_on_closure le continuousOn_const cont.continuousOn left
  have hi (le : ∀ u ∈ Ioo l r, f u ≤ X) : f r ≤ X :=
    le_on_closure le cont.continuousOn continuousOn_const right
  rcases order with a | a | a
  · have le := lo fun u hu => (a u hu).le
    exact ⟨(a τ hτ).ne,iff_of_false (a τ hτ).not_gt (le.trans_lt step).not_ge,
      iff_of_true (a τ hτ) le⟩
  · have le := hi fun u hu => (a u hu).le
    exact ⟨(a τ hτ).ne',iff_of_true (a τ hτ) le,
      iff_of_false (a τ hτ).not_gt (step.trans_le le).not_ge⟩
  exact (step.not_ge ((hi fun u hu => (a u hu).le).trans (lo fun u hu => (a u hu).ge))).elim

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    {p : h.EndPoint n e} {w : Bool} {x y τ z : ℝ} {E : Set ℝ}
    (a : p.Partition w x y E) {i : ℕ}

private theorem stage_site (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i) (Y : ℝ) :
    site ((period h n e w).diagram.stage (a.clock.stage i) .contact) Y =
      ∑ j : Fin (h.rows n τ).m, if Int.fract (orient w ((h.rows n τ).front j).x) = Y
        then RunInput.contact ((h.rows n τ).front j) else 0 := by
  have same := (h.driver n).endState.contacts t fans (a.ordinary hi hτ)
  rw [a.stage hi hτ,← contact_site,period,h.slabPeriod_diagram]
  cases w
  · exact site_same same.mirror _
  exact site_same same _

/-- Both actual curves advance strictly. In particular the weak right
edge inequality in TransitRows.Strip suffices for these partitions. -/
theorem boundary_advance (hi : i < a.grid.size) (pos : a.grid.cut i < a.grid.cut (i+1))
    (order : p.StripOrder w x y (a.grid.cell i)) (hz : z ∈ ({x,y} : Set ℝ)) :
    p.curve w (a.grid.cut i) z < p.curve w (a.grid.cut (i+1)) z := by
  obtain ⟨j,cell,_⟩ := order
  have regular := p.division.curve_velocity w j (h.anchor n) t z
  have often : ∃ᶠ u in cofinite, u ∈ a.grid.cell i :=
    frequently_cofinite_mem_iff_infinite.mpr (Ioo_infinite pos)
  obtain ⟨u,hu,reg⟩ := (often.and_eventually regular).exists
  obtain ⟨_,V,_,hV,_,der,_⟩ := reg (cell u hu)
  rw [Cycle.Driver.End.Division.curve,add_sub_cancel] at der
  change HasDerivAt (fun v => p.curve w v z) V u at der
  have affine : ∃ c v : ℝ, EqOn (fun r => p.curve w r z) (fun r => c + v*r)
      (Icc (a.grid.cut i) (a.grid.cut (i+1))) := by
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact (a.affine i hi pos).1
    rw [mem_singleton_iff.mp hz]
    exact (a.affine i hi pos).2
  obtain ⟨c,v,line⟩ := affine
  have near : (fun r => p.curve w r z) =ᶠ[𝓝 u] (fun r => c + v*r) :=
    (isOpen_Ioo.eventually_mem hu).mono fun _ hr => line (Ioo_subset_Icc_self hr)
  have slope : V = v := (near.hasDerivAt_iff.mp der).unique (by
    simpa only [mul_one] using ((hasDerivAt_id' u).const_mul v).const_add c)
  exact (line (left_mem_Icc.mpr pos.le)).trans_lt
    ((add_lt_add_right (mul_lt_mul_of_pos_left pos (hV.trans_eq slope)) _).trans_eq
      (line (right_mem_Icc.mpr pos.le)).symm)

variable {j : Fin (h.rows n τ).m}

private theorem contact_speed (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (kind : ((h.rows n τ).front j).kind = .contact) :
    ((h.rows n τ).front j).speed = 0 := by
  have ht := (h.slabPath_ordinary n (a.ordinary hi hτ)).1
  let path := h.slabPath n
  have valid := ((path.data τ (Ioo_subset_Icc_self ht)).certify fans.standard
    path.coeff path.room path.sub j).valid
  simp only [FrontConvergence.Front.Valid,kind] at valid
  exact valid.1

/-- The row representative and the forward cell coordinate need only
agree modulo one. For a fixed front the same translate works throughout
the cell, including in the reflected orientation. -/
private theorem contact_comparison (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w x y (a.grid.cell i))
    (kind : ((h.rows n τ).front j).kind = .contact) (d : ℤ)
    (hz : z ∈ ({x,y} : Set ℝ))
    (step : p.curve w (a.grid.cut i) z < p.curve w (a.grid.cut (i+1)) z) :
    let X := orient w ((h.rows n τ).front j).x + d
    X ≠ p.curve w τ z ∧
      (p.curve w τ z < X ↔ p.curve w (a.grid.cut (i+1)) z ≤ X) ∧
      (X < p.curve w τ z ↔ X ≤ p.curve w (a.grid.cut i) z) := by
  apply fixed_comparison (f := fun u => p.curve w u z) hτ
    (PeriodicLift.curve_lip _ _ _ _).continuous step
  obtain ⟨m,cell,compare⟩ := order
  let c := p.division.cell m
  let labels : Cycle.GapRow ((c.f.F.withSpeeds c.f.v).move (τ-t-c.f.u)) c.f.x.entries
      (h.rows n τ) := by
    simpa only [add_sub_cancel] using c.physicalGapLabels (cell τ hτ) t fans
  let l := (labels.label j).val
  have speed : c.f.v l = 0 := (labels.speed j).symm.trans (a.contact_speed hi hτ kind)
  obtain ⟨b,eq⟩ := Cycle.Driver.End.Cell.row_pos_coord (c := c) labels (j,0)
  have eq' (u : ℝ) : ((h.rows n τ).front j).x = c.coord l (u-t) + b := by
    change LocalFans.pos _ (j,0) 0 = c.coord l (τ-t) + b at eq
    simpa only [LocalFans.pos,Int.cast_zero,add_zero,mul_zero,
      Cycle.Driver.End.Cell.coord,speed,zero_mul] using eq
  let shift := (if w then b else -b) + d
  have fixed (u : ℝ) :
      (if w then c.coord l (u-t) else -c.coord l (u-t)) + shift =
        orient w ((h.rows n τ).front j).x + d := by
    rw [eq' u]
    cases w <;> simp [orient,shift] <;> ring
  have side := compare z hz l (labels.label j).property shift
  rcases side with lt | gt | eq
  · exact .inl fun u hu => (fixed u).symm.trans_lt (lt u hu)
  · exact .inr (.inl fun u hu => (gt u hu).trans_eq (fixed u))
  exact .inr (.inr fun u hu => (eq u hu).trans (fixed u))

/-- No integer copy of an actual contact can coincide with either edge
at an interior observation. This includes contacts of zero strength. -/
theorem contact_ne (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w x y (a.grid.cell i))
    (kind : ((h.rows n τ).front j).kind = .contact) (d : ℤ) :
    orient w ((h.rows n τ).front j).x + d ≠ p.curve w τ x ∧
    orient w ((h.rows n τ).front j).x + d ≠ p.curve w τ y := by
  have miss (z) (hz : z ∈ ({x,y} : Set ℝ)) :=
    (a.contact_comparison hi hτ order kind d hz
      (a.boundary_advance hi (hτ.1.trans hτ.2) order hz)).1
  exact ⟨miss x (by simp),miss y (by simp)⟩

private theorem kind_of_contact {f : FrontConvergence.Front} (nz : RunInput.contact f ≠ 0) :
    f.kind = .contact := by
  cases hf : f.kind <;> simp_all [RunInput.contact]

/-- The nonzero summands are independent of both inclusion flags. -/
theorem contact_ne_of_ne_zero (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w x y (a.grid.cell i))
    (nz : RunInput.contact ((h.rows n τ).front j) ≠ 0) (d : ℤ) :
    orient w ((h.rows n τ).front j).x + d ≠ p.curve w τ x ∧
    orient w ((h.rows n τ).front j).x + d ≠ p.curve w τ y :=
  a.contact_ne hi hτ order (kind_of_contact nz) d

variable {v δ : ℝ}

/-- A stationary front belongs to the closed transit window precisely
when it lies strictly inside the strip at the sample. -/
theorem contact_active_iff (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w x y (a.grid.cell i)) (S : Strip a.grid v δ)
    (left : ∀ j ≤ a.grid.size, S.L j = p.curve w (a.grid.cut j) x)
    (right : ∀ j ≤ a.grid.size, S.R j = p.curve w (a.grid.cut j) y)
    (kind : ((h.rows n τ).front j).kind = .contact) (d : ℤ) :
    orient w ((h.rows n τ).front j).x + d ∈ Icc (S.L (i+1)) (S.R i) ↔
      orient w ((h.rows n τ).front j).x + d ∈ Ioo (p.curve w τ x) (p.curve w τ y) := by
  have pos := hτ.1.trans hτ.2
  have lo : p.curve w (a.grid.cut i) x < p.curve w (a.grid.cut (i+1)) x := by
    rw [← left i hi.le,← left (i+1) hi]
    exact sub_pos.mp ((mul_pos S.speed (sub_pos.mpr pos)).trans_le (S.advance i hi))
  have up := a.boundary_advance hi pos order (z := y) (by simp)
  rw [mem_Icc,mem_Ioo,left (i+1) hi,right i hi.le]
  exact and_congr (a.contact_comparison hi hτ order kind d (by simp) lo).2.1.symm
    (a.contact_comparison hi hτ order kind d (by simp) up).2.2.symm

variable {I : Decay.Piece}

/-- The stationary sum in Clock.Readout.contact, read on a single actual
row of this slot. Only agreement at the grid cuts is required of the strip. -/
theorem stationary_sum (a : p.Partition w I.1 I.2 E)
    (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (order : p.StripOrder w I.1 I.2 (a.grid.cell i)) (short : FiniteStrips.Short I)
    (S : Strip a.grid v δ)
    (left : ∀ j ≤ a.grid.size, S.L j = p.curve w (a.grid.cut j) I.1)
    (right : ∀ j ≤ a.grid.size, S.R j = p.curve w (a.grid.cut j) I.2) :
    (∑ q ∈ (a.clock.stationary S).active i, |(a.clock.stationary S).σ i q.1|) =
      ∑ j : Fin (h.rows n τ).m,
        if ∃ k : ℤ, orient w ((h.rows n τ).front j).x + k ∈
            Ioo (p.curve w τ I.1) (p.curve w τ I.2)
        then RunInput.contact ((h.rows n τ).front j) else 0 := by
  refine a.clock.sum_at_sample S hi (fun j => orient w ((h.rows n τ).front j).x)
    (fun j => RunInput.contact ((h.rows n τ).front j)) ?_ (a.stage_site hi hτ) ?_ ?_
  · obtain ⟨ht,clear⟩ := h.slabPath_ordinary n (a.ordinary hi hτ)
    intro j j' eq
    apply (h.slabPath n).distinct ht clear
    have fract : Int.fract ((h.rows n τ).front j).x = Int.fract ((h.rows n τ).front j').x := by
      cases w
      · exact (mirror_fract_eq _ _).mp eq
      exact eq
    simpa only [AddCircle.coe_fract] using congrArg (fun x : ℝ => (x : Circle)) fract
  · refine ((p.lift w τ).mono short.2).trans_eq ?_
    simpa only [Int.cast_one] using (p.lift w τ).translate I.1 1
  · intro j nz d
    exact a.contact_active_iff hi hτ order S left right (kind_of_contact nz) d

end UnitRuns.Full.EndPoint.Partition
end PeriodicEuler
end
end
