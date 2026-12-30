-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StripSampling
public import PeriodicEuler.LaunchSpeeds
public import PeriodicEuler.Backward

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology
namespace PeriodicEuler
namespace InitialBoundary

set_option autoImplicit false

open Decay (Piece)
open FiniteStrips (Short Ends Clear Upper Run Model Lift Bounds Local)
open PrefixLink.CrossingGeometry (Family)
open LaunchSpeeds (Front Initial Launch stage)
open Sound.SliceLink (arc project)
open StripSampling (family selected data defect)

/-! Proposition 3.5, comparison at the initial end of a strip.
The index in the spatial launch row distinguishes even identical pieces
of a split fan. All integer copies use the same occurrence label. -/

/-- Both velocities and positions change sign for the reflected strip. -/
def orient (w : Bool) (x : ℝ) : ℝ := if w then x else -x

theorem project_iff (w : Bool) (x y : ℝ) :
    project w y = (x : Circle) ↔ ∃ k : ℤ, orient w x + k = y := by
  have eq : project w y = (x : Circle) ↔ (y : Circle) = (orient w x : Circle) := by
    cases w <;> simp [project, orient, neg_eq_iff_eq_neg]
  rw [eq, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_sub_iff_add_eq, add_comm]

/-- Any finite set of projected sites gives a right gap, even at a site
itself. -/
theorem gap_of_nodes {w : Bool} {jump : Set ℝ} {nodes : Finset Circle}
    (cover : ∀ y ∈ jump, project w y ∈ nodes) (x : ℝ) :
    ∃ r > 0, Clear jump r x := by
  have one (q : Circle) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ y ∈ Ioc x (x + r), project w y ≠ q := by
    let z := orient w (periodLift q)
    let j := ⌊x - z⌋
    have bound : 0 < z + j + 1 - x := by
      linarith only [show x - z < (j : ℝ) + 1 from Int.lt_floor_add_one _]
    filter_upwards [Ioo_mem_nhdsGT bound] with r hr
    intro y hy he
    obtain ⟨k, hk⟩ := (project_iff w (periodLift q) y).mp
      (he.trans (AddCircle.coe_equivIoc (a := 0)).symm)
    change z + k = y at hk
    have hj : j < k := by
      have le : (j : ℝ) ≤ x - z := Int.floor_le _
      exact_mod_cast (show (j : ℝ) < k by linarith only [le, hy.1, hk])
    have le : (j : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hj
    linarith only [le, hy.2, hr.2, hk]
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hr'⟩ := (pos.and
    ((eventually_all_finset nodes).mpr (fun q _ => one q))).exists
  exact ⟨r, hr, fun y hy hj => hr' _ (cover y hj) y hy rfl⟩

variable {s : List Front} {w : Bool} {d t : ℝ} {I : Piece} {jump : Set ℝ}

/-- The occupied launch sites, with all integer translates. -/
def sites (w : Bool) (s : List Front) : Set ℝ :=
  {y | ∃ j : Fin s.length, project w y = ((s.get j).x : Circle)}

theorem gap (w : Bool) (s : List Front) (x : ℝ) : ∃ r > 0, Clear (sites w s) r x := by
  apply gap_of_nodes (w := w)
    (nodes := Finset.univ.image fun j : Fin s.length => ((s.get j).x : Circle))
  rintro y ⟨j, hj⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj.symm⟩

theorem sample_gap {F : RiemannSolver} {u : Profile} {p : Sampling.Plan F u} {n : ℕ}
    (h : jump ⊆ StripSampling.sampleSet p n w) (x : ℝ) : ∃ r > 0, Clear jump r x :=
  gap_of_nodes (w := w) (nodes := (p.grid n).mesh.nodes) (fun _ hy => h hy) x

private theorem mem_arc (w : Bool) (q : Circle) (I : Piece) :
    q ∈ arc w I ↔ ∃ y, project w y = q ∧
      (if w then y ∈ Ioc I.1 I.2 else y ∈ Ico I.1 I.2) := by
  cases w
  · change q ∈ Acoustic.arc (-I.2) (-I.1) ↔ ∃ y : ℝ, -(y : Circle) = q ∧ y ∈ Ico I.1 I.2
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨-z, by simp, le_neg.mpr hz.2, neg_lt.mpr hz.1⟩
    · rintro ⟨y, rfl, hy⟩
      exact ⟨-y, ⟨neg_lt_neg hy.2, neg_le_neg hy.1⟩, AddCircle.coe_neg (1 : ℝ)⟩
  · change q ∈ Acoustic.arc I.1 I.2 ↔ ∃ y : ℝ, (y : Circle) = q ∧ y ∈ Ioc I.1 I.2
    exact exists_congr fun _ => and_comm

/-- In reflected coordinates the physical half-open interval is closed
on the left. After a clear shift both conventions give the same test
on the old lifts. This also works at a seam and for coincident ends. -/
theorem mem_shift_iff {x : ℝ} (marked : ∀ y, project w y = (x : Circle) → y ∈ jump)
    (hd : 0 < d) (hc : Ends (Clear jump d) I) :
    (x : Circle) ∈ arc w (FiniteStrips.shift d I) ↔ ∃ k : ℤ, orient w x + k ∈ Ioc I.1 I.2 := by
  have test (y : ℝ) (hy : project w y = (x : Circle)) :
      (if w then y ∈ Ioc (FiniteStrips.shift d I).1 (FiniteStrips.shift d I).2
        else y ∈ Ico (FiniteStrips.shift d I).1 (FiniteStrips.shift d I).2) ↔ y ∈ Ioc I.1 I.2 := by
    have alt (a : ℝ) (ha : Clear jump d a) : y ≤ a ∨ a + d < y :=
      or_iff_not_imp_left.mpr fun h => lt_of_not_ge fun h' =>
        ha y ⟨not_le.mp h, h'⟩ (marked y hy)
    have hl : I.1 + d < y ↔ I.1 < y := by
      rcases alt _ hc.1 with h | h <;> constructor <;> intro <;> linarith
    have hr : I.2 + d < y ↔ I.2 < y := by
      rcases alt _ hc.2 with h | h <;> constructor <;> intro <;> linarith
    have ne (a : ℝ) (ha : Clear jump d a) : y ≠ a + d := fun he =>
      ha y ⟨by linarith only [he, hd], he.le⟩ (marked y hy)
    split
    · exact and_congr hl (not_lt.symm.trans ((not_congr hr).trans not_lt))
    · have left : I.1 + d ≤ y ↔ I.1 + d < y :=
        ⟨fun h => h.lt_of_ne (ne _ hc.1).symm, LT.lt.le⟩
      have right : y < I.2 + d ↔ y ≤ I.2 + d :=
        ⟨LT.lt.le, fun h => h.lt_of_ne (ne _ hc.2)⟩
      exact and_congr (left.trans hl)
        (right.trans (not_lt.symm.trans ((not_congr hr).trans not_lt)))
  rw [mem_arc]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨k, hk⟩ := (project_iff w x y).mp hy
    exact ⟨k, hk.symm ▸ (test y hy).mp h⟩
  · rintro ⟨k, hk⟩
    have hy := (project_iff w x _).mpr ⟨k, rfl⟩
    exact ⟨_, hy, (test _ hy).mpr hk⟩

/-! Read the two selections on the very same finite index set. -/

def term (a : Family) (g : ℝ → ℝ) (f : Front) (keep : Prop) : ℝ :=
  if f.wave.1 = a ∧ keep then g f.wave.2 else 0

def amount (s : List Front) (a : Family) (g : ℝ → ℝ) (keep : Fin s.length → Prop) : ℝ :=
  ∑ j : Fin s.length, term a g (s.get j) (keep j)

/-- Sum with multiplicity, before any coalescing of equal strengths. -/
theorem selected_sum (s : List Front) (a : Family) (g : ℝ → ℝ) (A : Set Circle) :
    ((selected A (stage s a)).map g).sum =
      amount s a g (fun j => ((s.get j).x : Circle) ∈ A) := by
  let b (f : Front) := term a g f ((f.x : Circle) ∈ A)
  have aux (l : List Front) : ((selected A (stage l a)).map g).sum = (l.map b).sum := by
    induction l with
    | nil => simp [stage, selected, PrefixLink.CrossingGeometry.roster]
    | cons f l ih =>
      by_cases ha : f.wave.1 = a <;> by_cases hx : (f.x : Circle) ∈ A <;>
        simp [stage, selected, PrefixLink.CrossingGeometry.roster, b, term, ha, hx] at ih ⊢ <;>
        rw [ih]
  rw [aux s]
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def, amount, b] using
    congrArg (fun l => (l.map b).sum) (List.ofFn_get s).symm

def readout (w : Bool) (s : List Front) (keep : Fin s.length → Prop) : FiniteStrips.Waves where
  net := amount s (family w) id keep
  mass
    | .w => amount s (family w) abs keep
    | .z => amount s (family (!w)) abs keep
    | .contact => amount s .contact abs keep

theorem read_data (w : Bool) (s : List Front) (I : Piece) :
    data (stage s) w I =
      readout w s (fun j => ((s.get j).x : Circle) ∈ arc w I) := by
  refine congrArg₂ FiniteStrips.Waves.mk ?_ (funext ?_)
  · simpa only [Multiset.map_id] using selected_sum s (family w) id (arc w I)
  intro a
  cases a with
  | w => exact selected_sum s (family w) abs (arc w I)
  | z => exact selected_sum s (family (!w)) abs (arc w I)
  | contact => exact selected_sum s .contact abs (arc w I)

/-- A single launch occurrence's contribution to the positive atom. -/
def charge (w : Bool) (x : ℝ) (f : Front) : ℝ :=
  term (family w) (fun r => max r 0) f ((f.x : Circle) = project w x)

theorem read_defect (w : Bool) (s : List Front) (x : ℝ) :
    defect (stage s) w x = ∑ j : Fin s.length, charge w x (s.get j) :=
  selected_sum s (family w) (fun r => max r 0) {project w x}

private theorem charge_nonneg (w : Bool) (x : ℝ) (f : Front) : 0 ≤ charge w x f := by
  unfold charge term
  split
  · exact le_max_right _ _
  · exact le_rfl

/-- On a shock, the front must stay on the same side of the cut as
in the shifted data. Only a positive principal piece can change sides. -/
def Exceptional (w : Bool) (I : Piece) (f : Front) : Prop :=
  f.wave.1 = family w ∧ 0 < f.wave.2 ∧
    ((f.x : Circle) = project w I.1 ∨ (f.x : Circle) = project w I.2)

private theorem term_error {a : Family} {g : ℝ → ℝ} {f : Front} {P Q : Prop}
    (hg : ∀ r, 0 < r → |g r| ≤ r)
    (same : ¬ Exceptional w I f → (P ↔ Q)) :
    |term a g f P - term a g f Q| ≤ charge w I.1 f + charge w I.2 f := by
  have hl := charge_nonneg w I.1 f
  have hr := charge_nonneg w I.2 f
  by_cases h : Exceptional w I f
  · obtain ⟨ha,hp,he⟩ := h
    have budget : f.wave.2 ≤ charge w I.1 f + charge w I.2 f := by
      rcases he with e | e
      · have eq : charge w I.1 f = f.wave.2 := by
          rw [charge, term, ite_eq_left ⟨ha,e⟩, max_eq_left hp.le]
        exact eq ▸ le_add_of_nonneg_right hr
      · have eq : charge w I.2 f = f.wave.2 := by
          rw [charge, term, ite_eq_left ⟨ha,e⟩, max_eq_left hp.le]
        exact eq ▸ le_add_of_nonneg_left hl
    apply le_trans _ budget
    unfold term
    split <;> split <;> simp only [sub_zero, zero_sub, sub_self, abs_zero, abs_neg] <;>
      first | exact hp.le | exact hg _ hp
  rw [propext (same h), sub_self, abs_zero]
  exact add_nonneg hl hr

theorem amount_error {P Q : Fin s.length → Prop}
    (same : ∀ j, ¬ Exceptional w I (s.get j) → (P j ↔ Q j))
    (a : Family) (g : ℝ → ℝ) (hg : ∀ r, 0 < r → |g r| ≤ r) :
    |amount s a g P - amount s a g Q| ≤
      defect (stage s) w I.1 + defect (stage s) w I.2 := by
  rw [amount, amount, ← Finset.sum_sub_distrib, read_defect, read_defect, ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => term_error hg (same j))

theorem readout_error {P Q : Fin s.length → Prop}
    (same : ∀ j, ¬ Exceptional w I (s.get j) → (P j ↔ Q j)) :
    Upper (readout w s P) (readout w s Q)
      (defect (stage s) w I.1 + defect (stage s) w I.2) := by
  refine ⟨amount_error same _ id (fun _ h => (abs_of_pos h).le), ?_⟩
  intro b
  have mass (a : Family) := sub_le_iff_le_add'.mp ((le_abs_self _).trans
    (amount_error same a abs fun _ h => by rw [abs_abs, abs_of_pos h]))
  cases b
  · exact mass (family w)
  · exact mass (family (!w))
  · exact mass .contact

/-! At a birth the cut is in *velocity* order. A rarefaction piece on
the cut goes on the side recorded by the split point. In physical order
the last family is fast, or the first is slow for a reflected strip. -/

variable {G : Gas} {b : State} {u : Profile} {m : GasSolver G b}
  {p : Sampling.Plan m.F u} {n : ℕ} {ε radius J c δ : ℝ}
  {V : ℕ → ℝ} {R : Run} {label : Fin s.length → ℕ} {x : ℝ} {cut : Backward.Cut}

/-- The copy k test uses the terminal point x-k, even when x itself
is the only point known to be good. At a common launch point the
right-hand labels form the suffix after a single cut in speed order. -/
structure Split (w : Bool) (s : List Front) (V : ℕ → ℝ) (R : Run) (t x : ℝ)
    (label : Fin s.length → ℕ) (cut : Backward.Cut) : Prop where
  positive : 0 < cut.x
  side : ∀ (j : Fin s.length) (k : ℤ), R.right t (label j) (x - k) ↔
    R.curve t x < orient w (s.get j).x + k ∨
    (orient w (s.get j).x + k = R.curve t x ∧ ¬ cut.passed (orient w (V j)))

/-- Minimal shock side condition. No principal shock at the endpoint
can lie between the split and the point chosen just to its right.
In particular this holds when no such shock starts at the endpoint. -/
def NoStraddle (w : Bool) (s : List Front) (V : ℕ → ℝ) (y : ℝ) (cut : Backward.Cut) : Prop :=
  ∀ j : Fin s.length, project w y = ((s.get j).x : Circle) →
    (s.get j).wave.1 = family w → (s.get j).wave.2 < 0 → cut.passed (orient w (V j))

def Endpoint (w : Bool) (s : List Front) (V : ℕ → ℝ) (R : Run) (t x : ℝ)
    (label : Fin s.length → ℕ) : Prop :=
  ∃ cut, Split w s V R t x label cut ∧ NoStraddle w s V (R.curve t x) cut

theorem Split.of_noShock (h : Split w s V R t x label cut)
    (avoid : ∀ j : Fin s.length, (s.get j).wave.1 = family w → (s.get j).wave.2 < 0 →
      project w (R.curve t x) ≠ ((s.get j).x : Circle)) :
    Endpoint w s V R t x label :=
  ⟨cut, h, fun j he ha hn => (avoid j ha hn he).elim⟩

private theorem fits (launch : Launch G s J c δ V) (j : Fin s.length) :
    (s.get j).Fits G (V j) := by
  have h := launch.fits j (Finset.mem_range.mpr j.isLt)
  rw [LaunchSpeeds.entry_eq j.isLt] at h
  exact h

/-- A characteristic continuing on the left of a shock would have
to travel at the left sound speed. The Lax interval forces it across
the speed cut. Reflection exchanges the two traces. Only this side of
the continuation rule is needed for the right shift. -/
theorem Split.of_continuation (h : Split w s V R t x label cut)
    (launch : Launch G s J c δ V)
    (follow : ∀ j : Fin s.length, project w (R.curve t x) = ((s.get j).x : Circle) →
      (s.get j).wave.1 = family w → (s.get j).wave.2 < 0 → ¬ cut.passed (orient w (V j)) →
      G.soundSpeed (if w then (s.get j).left else (s.get j).right) ≤ cut.x) :
    Endpoint w s V R t x label := by
  refine ⟨cut, h, ?_⟩
  intro j he ha hn
  by_contra np
  have le := (Backward.Cut.le_of_not_passed np).trans' (follow j he ha hn np)
  have l := fits launch j
  cases w <;> simp only [LaunchSpeeds.Front.Fits, LaunchSpeeds.Front.interval, ha,
    family, hn, LaunchSpeeds.characteristic, orient, Bool.false_eq_true, ite_true, ite_false,
    reduceCtorEq, mem_Ioo] at l le
  · linarith only [l.1, le]
  · exact l.2.not_ge le

/-- A contact or transverse sound has nonpositive oriented speed.
The positive cut passes the whole transverse part of the packet. -/
private theorem principal (launch : Launch G s J c δ V) (j : Fin s.length)
    (hp : 0 < orient w (V j)) : (s.get j).wave.1 = family w := by
  have band := launch.band j (Finset.mem_range.mpr j.isLt)
  rw [LaunchSpeeds.entry_eq j.isLt] at band
  change LaunchSpeeds.Band J (s.get j).wave.1 (V j) at band
  cases ha : (s.get j).wave.1 <;> cases w <;>
    simp only [LaunchSpeeds.Band, ha, orient, family, Bool.false_eq_true, ite_true, ite_false]
      at band hp ⊢ <;> exfalso <;> linarith

theorem Endpoint.right_iff (h : Endpoint w s V R t x label)
    (row : Initial m p n ε radius s) (launch : Launch G s J c δ V)
    (j : Fin s.length) (k : ℤ)
    (exclude : (s.get j).wave.1 = family w → 0 < (s.get j).wave.2 →
      ((s.get j).x : Circle) ≠ project w (R.curve t x)) :
    R.right t (label j) (x - k) ↔ R.curve t x < orient w (s.get j).x + k := by
  obtain ⟨cut, split, shock⟩ := h
  rw [split.side]
  refine or_iff_left ?_
  rintro ⟨he, np⟩
  have same := (project_iff w (s.get j).x _).mpr ⟨k, he⟩
  have ha := principal launch j (split.positive.trans_le (Backward.Cut.le_of_not_passed np))
  have ne := LaunchSpeeds.strength_ne (row.path.member (List.get_mem s j)).2.2
  rcases ne.lt_or_gt with hn | hp
  · exact np (shock j same ha hn)
  · exact exclude ha hp same.symm

/-- The only possible discrepancies are the two principal rarefaction
packets. The existential copy test compares the same lift on both sides. -/
theorem fronts_iff (row : Initial m p n ε radius s) (launch : Launch G s J c δ V)
    (ends : Ends (fun x => Endpoint w s V R t x label) I)
    (marked : sites w s ⊆ R.jump) (hd : 0 < d) (hc : Ends (Clear R.jump d) (R.slice I t))
    (j : Fin s.length) (h : ¬ Exceptional w (R.slice I t) (s.get j)) :
    label j ∈ R.fronts I t ↔
      ((s.get j).x : Circle) ∈ arc w (FiniteStrips.shift d (R.slice I t)) := by
  rw [mem_shift_iff (fun _ he => marked ⟨j, he⟩) hd hc]
  apply exists_congr
  intro k
  have left := ends.1.right_iff row launch j k (fun ha hp he => h ⟨ha,hp,.inl he⟩)
  have right := ends.2.right_iff row launch j k (fun ha hp he => h ⟨ha,hp,.inr he⟩)
  exact and_congr left ((not_congr right).trans not_lt)

theorem sites_subset_sampleSet (row : Initial m p n ε radius s) (w : Bool) :
    sites w s ⊆ StripSampling.sampleSet p n w := by
  rintro y ⟨j, hj⟩
  have mem := List.get_mem s j
  obtain ⟨packet, eq, nodes⟩ := row.nodes
  have mem' : s.get j ∈ (List.range (p.grid n).grid.n).flatMap packet :=
    eq ▸ mem
  obtain ⟨i, hi, hf⟩ := List.mem_flatMap.mp mem'
  have hit := (p.grid n).grid.mem_I.mpr (List.mem_range.mp hi)
  refine (p.grid n).mem_nodes.mpr ⟨i, hit, ?_⟩
  rw [hj, (nodes i hit).2.2.1 _ hf]
  rfl

/-- The incidence information at the first row. Labels are the run's
occurrence numbers. The readout uses precisely the labels between the
two terminal cuts, retaining the multiplicity of a fan. -/
structure Incidence (w : Bool) (s : List Front) (V : ℕ → ℝ) (R : Run)
    (t : ℝ) (good : ℝ → Prop) where
  label : Fin s.length → ℕ
  distinct : Function.Injective label
  endpoint : ∀ x, good x → Endpoint w s V R t x label
  observed : ∀ I, Short I → Ends good I →
    R.waves I t = readout w s (fun j => label j ∈ R.fronts I t)

variable {good : ℝ → Prop}

/-- The comparison of the actual first section with the shifted data.
There is no regularity assumption on the exact start in this step. -/
theorem Incidence.boundary (h : Incidence w s V R t good)
    (row : Initial m p n ε radius s) (launch : Launch G s J c δ V)
    (marked : sites w s ⊆ R.jump) (I : Piece) (hI : Short I) (hg : Ends good I)
    (d : ℝ) (hd : 0 < d) :
    let y := R.slice I t
    Ends (Clear R.jump d) y →
    Upper (R.waves I t) (data (p.initialStage n ε) w (FiniteStrips.shift d y))
      (defect (p.initialStage n ε) w y.1 + defect (p.initialStage n ε) w y.2) := by
  intro y clear
  rw [h.observed I hI hg, ← funext row.stage, read_data]
  exact readout_error (fronts_iff row launch
    ⟨h.endpoint _ hg.1, h.endpoint _ hg.2⟩ marked hd clear)

/-- The gap and boundary fields for a sampled run. One may mark
precisely the occupied sites or mark every sampling node. -/
theorem Incidence.toLocal {X : Model} {i : ℕ} {e : ℝ}
    (h : Incidence w s V R (X.T i) (X.good (i+1)))
    (row : Initial m p n ε radius s) (launch : Launch G s J c δ V)
    (marked : sites w s ⊆ R.jump) (cover : R.jump ⊆ StripSampling.sampleSet p n w)
    (fields : StripSampling.Fields X i e (R.withSampling p n ε w))
    (order : ∀ t, Lift (R.curve t))
    (side : ∀ t j, Antitone (R.right t j))
    (terminal : ∀ x, X.good (i+1) x → R.curve (X.T (i+1)) x = x)
    (bounded : ∀ x, |R.weight (X.T i) x| ≤ X.W)
    (integrable : ∀ x y, IntervalIntegrable (R.weight (X.T i)) volume x y)
    (bounded_end : ∀ x, R.weight (X.T (i+1)) x ≤ X.W)
    (estimates : ∀ I, Short I → Ends (X.good (i+1)) I → Bounds X i R I e)
    (cost : ∀ I, Short I → Ends (X.good (i+1)) I →
      0 ≤ R.source I ∧ 0 ≤ (R.waves I (X.T i)).V ∧ 0 ≤ (R.waves I (X.T (i+1))).V) :
    Local X i e (R.withSampling p n ε w) := by
  refine fields.toLocal order side terminal bounded integrable bounded_end ?_ cost
    (sample_gap cover) (fun _ => h.boundary row launch marked)
  intro I hI hg
  obtain ⟨a,b,c,d,f⟩ := estimates I hI hg
  exact ⟨a,b,c,d,f⟩

/-! Degenerate cases. Equal terminal points use the same side. Equal
initial positions alone may still enclose some of a newborn fan. -/

theorem empty_fronts (R : Run) (t x : ℝ) : R.fronts (x,x) t = ∅ := by
  ext j
  simp [FiniteStrips.Run.fronts]

/-- For a full period the translated right test at the second end
is precisely the preceding copy's test at the first end. This gives
one copy even for a cut running along a split rarefaction. -/
theorem Split.full_period (h : Split w s V R t x label cut) (j : Fin s.length) :
    ∃! k : ℤ, R.right t (label j) (x - k) ∧ ¬R.right t (label j) (x + 1 - k) := by
  let z := orient w (s.get j).x
  let a : Backward.Cut := ⟨R.curve t x, cut.passed (orient w (V j))⟩
  have test (k : ℤ) : R.right t (label j) (x - k) ↔ ¬ a.passed (z + k) := by
    rw [h.side]
    change (R.curve t x < z + k ∨ z + k = R.curve t x ∧ ¬ a.right) ↔
      ¬ (z + k < R.curve t x ∨ z + k = R.curve t x ∧ a.right)
    rcases lt_trichotomy (z + k) (R.curve t x) with l | e | l
    · simp [l, l.not_gt, l.ne]
    · simp [e]
    · simp [l, l.not_gt, l.ne']
  have iff (k : ℤ) :
      (R.right t (label j) (x - k) ∧ ¬R.right t (label j) (x + 1 - k)) ↔
        Backward.Inside a a.next (z + k) := by
    rw [test, show x + 1 - (k : ℝ) = x - ((k - 1 : ℤ) : ℝ) by push_cast; ring,
      test, not_not, Backward.Inside]
    have eq : z + ((k - 1 : ℤ) : ℝ) = z + k - 1 := by push_cast; ring
    simp only [eq, Backward.Cut.passed, Backward.Cut.next, sub_lt_iff_lt_add,
      sub_eq_iff_eq_add]
  obtain ⟨k, hk, hu⟩ := Backward.full_period a z
  exact ⟨k, (iff k).mpr hk, fun l hl => hu l ((iff l).mp hl)⟩

/-- Empty and full terminal pieces have exact agreement, including a
full period cut through a packet at the seam. -/
theorem Incidence.extreme_eq (h : Incidence w s V R t good)
    (row : Initial m p n ε radius s) (lift : Lift (R.curve t))
    (marked : sites w s ⊆ R.jump) (hg : Ends good I)
    (size : I.2 = I.1 ∨ I.2 = I.1 + 1) (hd : 0 < d)
    (hc : Ends (Clear R.jump d) (R.slice I t)) :
    R.waves I t = data (p.initialStage n ε) w (FiniteStrips.shift d (R.slice I t)) := by
  have short : Short I := by
    rcases size with e | e <;> constructor <;> linarith only [e]
  rw [h.observed I short hg, ← funext row.stage, read_data]
  apply congrArg (readout w s)
  funext j
  apply propext
  rw [mem_shift_iff (fun _ he => marked ⟨j, he⟩) hd hc]
  rcases size with e | e
  · simp [FiniteStrips.Run.fronts, FiniteStrips.Run.slice, FiniteStrips.mapEnds, e]
  · obtain ⟨_, split, _⟩ := h.endpoint _ hg.1
    have left : h.label j ∈ R.fronts I t := by
      unfold FiniteStrips.Run.fronts
      simp only [mem_ofPred_eq, e]
      exact (split.full_period j).exists
    refine iff_of_true left ?_
    have tr : R.curve t I.2 = R.curve t I.1 + 1 := by
      rw [e]
      simpa only [Int.cast_one] using lift.translate I.1 1
    obtain ⟨k, hk⟩ := (Backward.full_period ⟨R.curve t I.1, True⟩
      (orient w (s.get j).x)).exists
    refine ⟨k, ?_⟩
    simp only [FiniteStrips.Run.slice, FiniteStrips.mapEnds, tr, mem_Ioc]
    simpa only [Backward.Inside, Backward.Cut.next, Backward.Cut.passed, and_true,
      ← le_iff_lt_or_eq, not_le] using hk

end InitialBoundary
end PeriodicEuler
end
end
