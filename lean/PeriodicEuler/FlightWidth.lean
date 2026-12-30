-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WidthSpeeds
public import PeriodicEuler.WidthSums
public import PeriodicEuler.FiniteWidth

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace Width

set_option autoImplicit false

/-! Lemma 3.3 on a finite grid. The moving cells and the frozen sum use
the same ordered list of jumps. At interaction times the wave observations
can be chosen separately, in particular from the incoming row at the end. -/

namespace Subflight

variable (p : Subflight)

/-- Forget the distinction between shocks and rarefactions only after
reading the family of each acoustic front. -/
def toRow : WaveRow where
  size := p.n
  state := p.state
  kind i :=
    match p.kind i with
    | .shock _ | .rare => if p.family i then .w else .z
    | .contact => .contact
    | .nonphysical => .nonphysical

def signedW (i : ℕ) : ℝ :=
  match p.kind i with
  | .shock _ | .rare => if p.family i then p.velocityJump i else 0
  | _ => 0

def net := ∑ i ∈ Finset.range p.n, p.signedW i

@[simp] theorem toRow_size : p.toRow.size = p.n := rfl
@[simp] theorem toRow_state : p.toRow.state = p.state := rfl

@[simp] theorem toRow_own (i : ℕ) : p.toRow.own i = p.signedW i := by
  cases hk : p.kind i <;> cases hf : p.family i <;>
    simp [WaveRow.own, WaveRow.jump, toRow, signedW, velocityJump, hk, hf]

@[simp] theorem toRow_term (c : State → ℝ) (i : ℕ) :
    p.toRow.term c i = p.wJump c i := by
  cases hk : p.kind i <;> cases hf : p.family i <;>
    simp [WaveRow.term, WaveRow.jump, toRow, wJump, root, hk, hf]

@[simp] theorem toRow_J (cMax : ℝ) (c : State → ℝ) :
    p.toRow.J cMax c = p.J c cMax := by
  simp only [WaveRow.J, J, toRow_size, toRow_term]

@[simp] theorem toRow_net : p.toRow.net = p.net := by
  simp only [WaveRow.net, WaveRow.partialNet, net, toRow_size, toRow_own]

@[simp] theorem toRow_Vw : p.toRow.Vw = p.V true := by
  simp only [WaveRow.Vw, V, toRow_size, toRow_own]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hk : p.kind i <;> cases hf : p.family i <;> simp [signedW, sound, hk, hf]

@[simp] theorem toRow_Vz : p.toRow.Vz = p.V false := by
  simp only [WaveRow.Vz, V, toRow_size]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hk : p.kind i <;> cases hf : p.family i <;>
    simp [WaveRow.other, WaveRow.jump, toRow, velocityJump, sound, hk, hf]

@[simp] theorem toRow_Kp : p.toRow.Kp = p.K := by
  simp only [WaveRow.Kp, K, toRow_size]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hk : p.kind i <;> cases hf : p.family i <;>
    simp [WaveRow.contact, WaveRow.jump, toRow, contact, hk, hf]

@[simp] theorem toRow_extra (i : ℕ) : p.toRow.extra i = p.extra i := by
  cases hk : p.kind i <;> cases hf : p.family i <;>
    simp [WaveRow.extra, toRow, extra, hk, hf]

end Subflight

namespace WaveRow

theorem abs_net_le (p : WaveRow) : |p.net| ≤ p.Vw :=
  Finset.abs_sum_le_sum_abs p.own (Finset.range p.size)

theorem Vz_nonneg (p : WaveRow) : 0 ≤ p.Vz := by
  refine Finset.sum_nonneg fun i _ => ?_
  unfold other
  split <;> first | exact abs_nonneg _ | exact le_rfl

theorem Kp_nonneg (p : WaveRow) : 0 ≤ p.Kp := by
  refine Finset.sum_nonneg fun i _ => ?_
  unfold contact
  split <;> first | exact abs_nonneg _ | exact le_rfl

/-- The horizontal margin covers the whole secant, for either sign of n. -/
theorem InChart.hasDerivAt_F {p : WaveRow} {φ c : State → ℝ} {Ω : Set (ℝ × ℝ)}
    {g : ℝ → ℝ → ℝ} {M cMax lo hi u : ℝ}
    (v : p.InChart φ c Ω g) (hg : SqrtChart Ω g M)
    (hs : ∀ x s, (x,s) ∈ Ω → 2 * Real.sqrt cMax * deriv (g s) x ∈ Icc lo hi)
    (hu : u ∈ uIcc 0 p.net) :
    ∃ d ∈ Icc lo hi, HasDerivAt (p.F cMax φ g) d u := by
  have h : |u| ≤ |p.net| := by
    rcases mem_uIcc.mp hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [abs_of_nonneg h₁, abs_of_nonneg (h₁.trans h₂)]
    · rwa [abs_of_nonpos h₂, abs_of_nonpos (h₁.trans h₂), neg_le_neg_iff]
  have hm := v.margin 0 (Nat.zero_le _) u (h.trans p.abs_net_le)
  refine ⟨_, hs _ _ hm, ?_⟩
  have hd := (hg.diff hm).hasDerivAt.comp u ((hasDerivAt_id' u).const_add (φ (p.state 0)))
  rw [mul_one] at hd
  exact hd.const_mul (2 * Real.sqrt cMax)

end WaveRow

/-! Local input on a single open cell. H is the multiplier in V ≤ H A.
B bounds the local speed and wave laws, M the chart. L dominates the
two error constants before the final combination. -/

structure FlightBounds where
  speed : State → ℝ
  φ : State → ℝ
  Ω : Set (ℝ × ℝ)
  g : ℝ → ℝ → ℝ
  cMax : ℝ
  A : ℝ
  ε : ℝ
  B : ℝ
  H : ℝ
  M : ℝ
  L : ℝ
  c : ℝ
  C : ℝ
  max_nonneg : 0 ≤ cMax
  sound : A ∈ Icc (0 : ℝ) 1
  mesh : 0 ≤ ε
  chart : SqrtChart Ω g M
  slope : ∀ x s, (x,s) ∈ Ω → 2 * Real.sqrt cMax * deriv (g s) x ∈ Icc c C
  H_nonneg : 0 ≤ H
  H_le : H ≤ L
  speed_le : Subflight.speedConstant cMax B H ≤ L
  sum_le : 2 * Real.sqrt cMax * (M * B) ≤ L
  c_pos : 0 < c
  c_le : c ≤ C
  error_le : 2 * L * (1 + L) ≤ C

namespace Subflight

/-- The speed and wave laws share the same states, family assignments,
sound cap and nonphysical mesh budget. -/
structure Laws (p : Subflight) (a : FlightBounds) : Prop where
  motion : p.Local a.speed a.B a.A a.ε
  increments : p.toRow.Increments a.φ a.A a.B a.ε
  chart : p.toRow.InChart a.φ a.speed a.Ω a.g
  variation : p.V true + p.V false ≤ a.H * a.A

/-- On the open cell, D is the spatial integral over this subflight. -/
structure Regular (p : Subflight) (a : FlightBounds) (U : Flow)
    (D : ℝ → ℝ) (I : Set ℝ) : Prop extends p.Laws a where
  cells : p.Cells U I
  width : EqOn D (p.D a.speed a.cMax U) I

namespace Regular

variable {p : Subflight} {a : FlightBounds} {U : Flow} {D : ℝ → ℝ}
  {I : Set ℝ} (h : p.Regular a U D I)

include h

theorem nonneg {t : ℝ} (ht : t ∈ I) : 0 ≤ D t := by
  rw [h.width ht, h.cells.width_eq ht a.max_nonneg]
  refine mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i hi => ?_)
  exact mul_nonneg (sub_nonneg.mpr (h.cells.ordered t ht i (Finset.mem_range.mp hi)))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- The derivative is constant throughout the open cell. -/
theorem hasDerivAt (ho : IsOpen I) :
    ∃ d : ℝ, ∀ t ∈ I, HasDerivAt D d t := by
  refine ⟨_, fun t ht => (h.cells.hasDerivAt ho ht a.max_nonneg a.speed).congr_of_eventuallyEq ?_⟩
  filter_upwards [ho.mem_nhds ht] with u hu
  exact h.width hu

/-- Freeze the chart at the first state of this very subflight. Its
signed w sum gives the endpoint of the secant. -/
theorem piece (ho : IsOpen I) :
    ∃ q ∈ Icc a.c a.C, ∀ t ∈ I,
      |deriv D t - q * p.net| ≤ a.C * (a.A * p.V false + p.K + a.A ^ 2 * p.V true + a.ε) := by
  have hE : p.E ≤ a.ε := by
    simpa only [E, toRow_size, toRow_extra] using h.increments.mesh
  have hV := h.variation.trans (mul_le_of_le_one_right a.H_nonneg a.sound.2)
  have hw : p.V true ≤ a.L * a.A :=
    (le_add_of_nonneg_right (p.V_nonneg false)).trans
      (h.variation.trans (mul_le_mul_of_nonneg_right a.H_le a.sound.1))
  have hs := hspeed_of_subflight (J := fun _ => p.J a.speed a.cMax)
    (w := fun _ => p.V true) (z := fun _ => p.V false) (k := fun _ => p.K)
    ho h.cells a.max_nonneg (zero_le_one.trans h.increments.one) a.mesh h.motion hV hE
    a.speed_le h.width (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have ht := WaveRow.hsum a.chart h.chart h.increments a.sum_le
  rw [toRow_J, toRow_net, toRow_Vw, toRow_Vz, toRow_Kp] at ht
  have hd (u : ℝ) (hu : u ∈ uIcc 0 p.net) :=
    h.chart.hasDerivAt_F a.chart a.slope (u := u) (by rwa [toRow_net])
  refine piece_of_front_errors (N := p.net) (n := fun _ => p.net)
    (F := p.toRow.F a.cMax a.φ a.g) a.c_le a.sound a.mesh
    (a.H_nonneg.trans a.H_le) a.error_le ?_ ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => ⟨p.V_nonneg true, hw⟩) (fun _ _ => p.V_nonneg false)
    (fun _ _ => p.K_nonneg) hs (fun _ _ => ht)
  · intro u hu
    obtain ⟨_, _, h'⟩ := hd u hu
    exact h'.continuousAt.continuousWithinAt
  · intro u hu
    obtain ⟨_, _, h'⟩ := hd u (Ioo_subset_Icc_self hu)
    exact h'.differentiableAt.differentiableWithinAt
  · intro u hu
    obtain ⟨d, hmem, h'⟩ := hd u (Ioo_subset_Icc_self hu)
    exact h'.deriv.symm ▸ hmem

end Regular
end Subflight

/-- One ordered subflight per open time cell. Only the values of
`trace` at the grid cuts are used on the closed time interval. -/
structure FlightGrid (s b : ℝ) where
  grid : Grid s b
  flight : ℕ → Subflight
  trace : ℝ → WaveRow

namespace FlightGrid

variable {s b : ℝ} (P : FlightGrid s b)

open scoped Classical in
def row (t : ℝ) : WaveRow :=
  if h : ∃ i < P.grid.size, t ∈ P.grid.cell i then
    (P.flight h.choose).toRow
  else P.trace t

theorem row_on {i : ℕ} (hi : i < P.grid.size) {t : ℝ} (ht : t ∈ P.grid.cell i) :
    P.row t = (P.flight i).toRow := by
  have h : ∃ j < P.grid.size, t ∈ P.grid.cell j := ⟨i, hi, ht⟩
  rw [row, dite_eq_left h]
  have hm := h.choose_spec.2
  rcases lt_trichotomy h.choose i with hlt | he | hgt
  · exact (ht.1.not_ge (hm.2.le.trans (P.grid.mono hlt))).elim
  · rw [he]
  · exact (hm.1.not_ge (ht.2.le.trans (P.grid.mono hgt))).elim

theorem row_cut (j : ℕ) : P.row (P.grid.cut j) = P.trace (P.grid.cut j) := by
  rw [row, dite_eq_right]
  rintro ⟨i, _, hi⟩
  rcases le_or_gt j i with h | h
  · exact hi.1.not_ge (P.grid.mono h)
  · exact hi.2.not_ge (P.grid.mono h)

theorem integrable (f : WaveRow → ℝ) :
    IntervalIntegrable (fun t => f (P.row t)) volume s b :=
  P.grid.integrable_step fun i hi =>
    ⟨f (P.flight i).toRow, fun _ ht => congrArg f (P.row_on hi ht)⟩

/-- Even at the cuts no a priori bound on the chosen observations is
necessary for existence of the supremum. -/
theorem finite_image (f : WaveRow → ℝ) :
    ((fun t => f (P.row t)) '' Icc s b).Finite := by
  let F := fun t => f (P.row t)
  have aux (j : ℕ) (hj : j ≤ P.grid.size) : (F '' Icc s (P.grid.cut j)).Finite := by
    induction j with
    | zero => simp [P.grid.first]
    | succ j ih =>
      refine (((ih (Nat.le_of_succ_le hj)).insert (f (P.flight j).toRow)).insert
        (F (P.grid.cut (j+1)))).subset ?_
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with he | hlt
      · exact Or.inl (congrArg F he)
      rcases le_or_gt t (P.grid.cut j) with h | h
      · exact Or.inr (Or.inr ⟨t, ⟨ht.1, h⟩, rfl⟩)
      · exact Or.inr (Or.inl (congrArg f (P.row_on hj ⟨h, hlt⟩)))
  simpa only [P.grid.last] using aux _ le_rfl

def n (t : ℝ) := (P.row t).net
def Vw (t : ℝ) := (P.row t).Vw
def Vz (t : ℝ) := (P.row t).Vz
def Kp (t : ℝ) := (P.row t).Kp

/-- Repeated cuts require no front laws. If the interval is a singleton
there is no open cell from which to infer the sign of the width. -/
structure Regular (a : FlightBounds) (U : Flow) (D : ℝ → ℝ) : Prop where
  continuous : ContinuousOn D (Icc s b)
  singleton : s = b → 0 ≤ D s
  cell : ∀ i < P.grid.size, P.grid.cut i < P.grid.cut (i+1) →
    (P.flight i).Regular a U D (P.grid.cell i)

variable {P} {a : FlightBounds} {U : Flow} {D : ℝ → ℝ}

theorem n_on {i : ℕ} (hi : i < P.grid.size) {t : ℝ} (ht : t ∈ P.grid.cell i) :
    P.n t = (P.flight i).net := by
  rw [n, P.row_on hi ht, Subflight.toRow_net]

theorem Vw_on {i : ℕ} (hi : i < P.grid.size) {t : ℝ} (ht : t ∈ P.grid.cell i) :
    P.Vw t = (P.flight i).V true := by
  rw [Vw, P.row_on hi ht, Subflight.toRow_Vw]

theorem Vz_on {i : ℕ} (hi : i < P.grid.size) {t : ℝ} (ht : t ∈ P.grid.cell i) :
    P.Vz t = (P.flight i).V false := by
  rw [Vz, P.row_on hi ht, Subflight.toRow_Vz]

theorem Kp_on {i : ℕ} (hi : i < P.grid.size) {t : ℝ} (ht : t ∈ P.grid.cell i) :
    P.Kp t = (P.flight i).K := by
  rw [Kp, P.row_on hi ht, Subflight.toRow_Kp]

namespace Regular

/-- For the physical width it suffices to identify the two outer cuts
on open cells. Continuity handles the interaction times. -/
theorem of_weighted {l r : ℝ → ℝ}
    (hc : ContinuousOn (fun t => weighted a.cMax (a.speed ∘ U t) (l t) (r t)) (Icc s b))
    (ho : l s ≤ r s)
    (laws : ∀ i < P.grid.size, P.grid.cut i < P.grid.cut (i+1) → (P.flight i).Laws a)
    (cells : ∀ i < P.grid.size, (P.flight i).Cells U (P.grid.cell i))
    (ends : ∀ i < P.grid.size, ∀ t ∈ P.grid.cell i,
      l t = (P.flight i).pos t 0 ∧ r t = (P.flight i).pos t ((P.flight i).n + 1)) :
    P.Regular a U (fun t => weighted a.cMax (a.speed ∘ U t) (l t) (r t)) := by
  refine ⟨hc, fun _ => intervalIntegral.integral_nonneg_of_forall ho
    (fun _ => Real.sqrt_nonneg _), fun i hi hlt => ⟨laws i hi hlt, cells i hi, ?_⟩⟩
  intro t ht
  obtain ⟨hl, hr⟩ := ends i hi t ht
  simp only [Subflight.D, hl, hr]

variable (h : P.Regular a U D)

include h

/-- Nonnegativity at interaction times follows by continuity from the
interior integral, including when several cuts coincide. -/
theorem nonneg (t : ℝ) (ht : t ∈ Icc s b) : 0 ≤ D t := by
  rcases P.grid.time.eq_or_lt with he | hsb
  · have e := le_antisymm (ht.2.trans he.ge) ht.1
    exact e.symm ▸ h.singleton he
  have aux (j : ℕ) (hj : j ≤ P.grid.size) (u : ℝ) (hu : u ∈ Ioc s (P.grid.cut j)) :
      0 ≤ D u := by
    induction j with
    | zero => exact (hu.1.not_ge (hu.2.trans P.grid.first.le)).elim
    | succ j ih =>
      rcases le_or_gt u (P.grid.cut j) with h' | h'
      · exact ih (Nat.le_of_succ_le hj) ⟨hu.1, h'⟩
      have step := h'.trans_le hu.2
      have he : closure (P.grid.cell j) = Icc (P.grid.cut j) (P.grid.cut (j+1)) :=
        closure_Ioo step.ne
      have hc := h.continuous.mono (P.grid.sub hj)
      have hm : u ∈ Icc (P.grid.cut j) (P.grid.cut (j+1)) := ⟨h'.le, hu.2⟩
      exact le_on_closure (fun _ hv => (h.cell j hj step).nonneg hv)
        continuousOn_const (he.symm ▸ hc) (he.symm ▸ hm)
  have he : closure (Ioc s b) = Icc s b := closure_Ioc hsb.ne
  exact le_on_closure (fun u hu => aux _ le_rfl u (by rwa [P.grid.last]))
    continuousOn_const (he.symm ▸ h.continuous) (he.symm ▸ ht)

theorem diff (i : ℕ) (hi : i < P.grid.size) (t : ℝ) (ht : t ∈ P.grid.cell i) :
    DifferentiableAt ℝ D t := by
  obtain ⟨_, hd⟩ := (h.cell i hi (ht.1.trans ht.2)).hasDerivAt isOpen_Ioo
  exact (hd t ht).differentiableAt

/-- This also holds before any crossing data have been supplied. -/
theorem deriv_integrable : IntervalIntegrable (deriv D) volume s b := by
  apply P.grid.integrable_step
  intro i hi
  by_cases he : P.grid.cut i < P.grid.cut (i+1)
  · obtain ⟨d, hd⟩ := (h.cell i hi he).hasDerivAt isOpen_Ioo
    exact ⟨d, fun t ht => (hd t ht).deriv⟩
  · exact ⟨0, fun _ ht => (he (ht.1.trans ht.2)).elim⟩

theorem piece (i : ℕ) (hi : i < P.grid.size) :
    ∃ q ∈ Icc a.c a.C, ∀ t ∈ P.grid.cell i,
      |deriv D t - q * P.n t| ≤ a.C * (a.A * P.Vz t + P.Kp t + a.A ^ 2 * P.Vw t + a.ε) := by
  by_cases he : P.grid.cut i < P.grid.cut (i+1)
  · obtain ⟨q, hq, hd⟩ := (h.cell i hi he).piece isOpen_Ioo
    refine ⟨q, hq, fun t ht => ?_⟩
    rw [n_on hi ht, Vz_on hi ht, Kp_on hi ht, Vw_on hi ht]
    exact hd t ht
  · exact ⟨a.c, ⟨le_rfl, a.c_le⟩, fun _ ht => (he (ht.1.trans ht.2)).elim⟩

end Regular

/-- The crossing calculation is separate. Both distance potentials use
this grid, the actual supremum of D and the observations of these rows. -/
structure Crossings (P : FlightGrid s b) (a : FlightBounds) (D : ℝ → ℝ) where
  v : ℝ
  B : ℝ
  K : ℝ
  speed : 0 < v
  budget : 0 ≤ B
  contact : 0 ≤ K
  fronts : Transit P.grid P.Vz v (sSup (D '' Icc s b))
  fixed : Transit P.grid P.Kp v (sSup (D '' Icc s b))
  frontMass : fronts.mass ≤ B * a.A
  contactMass : fixed.mass ≤ B * (K + a.A ^ 2)

/-- A width run for the given continuous width and front geometry. All
four strengths, including their cut representatives, are projections of
one row. The coefficient is then chosen by `Run.theta`. -/
def Regular.toRun (h : P.Regular a U D) (x : P.Crossings a D) : Run s b D where
  grid := P.grid
  n := P.n
  Vw := P.Vw
  Vz := P.Vz
  Kp := P.Kp
  Dstar := sSup (D '' Icc s b)
  Vstar := sSup (P.Vw '' Icc s b)
  c := a.c
  C := a.C
  A := a.A
  K := x.K
  ε := a.ε
  B := x.B
  v := x.v
  c_pos := a.c_pos
  c_le := a.c_le
  sound := a.sound
  contact := x.contact
  mesh := a.mesh
  budget := x.budget
  speed := x.speed
  nonneg := h.nonneg
  supD := isLUB_csSup ⟨_, s, left_mem_Icc.mpr P.grid.time, rfl⟩
    (isCompact_Icc.image_of_continuousOn h.continuous).bddAbove
  supV := isLUB_csSup ⟨_, s, left_mem_Icc.mpr P.grid.time, rfl⟩
    (P.finite_image WaveRow.Vw).bddAbove
  net := fun t _ => (P.row t).abs_net_le
  other := fun t _ => (P.row t).Vz_nonneg
  contacts := fun t _ => (P.row t).Kp_nonneg
  intN := P.integrable WaveRow.net
  intW := P.integrable WaveRow.Vw
  intZ := P.integrable WaveRow.Vz
  intK := P.integrable WaveRow.Kp
  continuous := h.continuous
  diff := h.diff
  piece := h.piece
  fronts := x.fronts
  fixed := x.fixed
  frontMass := x.frontMass
  contactMass := x.contactMass

/-- The same coefficient works on all subintervals, including those
whose endpoints are interaction times. -/
theorem Regular.evolution (h : P.Regular a U D) (x : P.Crossings a D)
    {u w : ℝ} (hu : s ≤ u) (huw : u ≤ w) (hw : w ≤ b) :
    |D w - D u - (∫ t in u..w, (h.toRun x).theta t * P.n t)| ≤
      a.C * (2 * x.B / x.v * (x.K + a.A ^ 2) * sSup (D '' Icc s b) +
        (∫ t in u..w, a.A ^ 2 * P.Vw t) + (w - u) * a.ε) :=
  (h.toRun x).evolution hu huw hw

/-- Wave observations for the finite strip, independent of the crossing
certificate and the choice of coefficient. -/
def waves (P : FlightGrid s b) (t : ℝ) : FiniteStrips.Waves where
  net := P.n t
  mass
    | .w => P.Vw t
    | .z => P.Vz t
    | .contact => P.Kp t

theorem Regular.waves_eq (h : P.Regular a U D) (x : P.Crossings a D) :
    (h.toRun x).waves = P.waves := rfl

/-- The physical witness for `FiniteStrips.Run.width_fields` when a
strip already carries its chosen coefficient and wave observations. -/
theorem Regular.physical {X : FiniteStrips.Model} {R : FiniteStrips.Run}
    {I : Decay.Piece} {e : ℝ} (h : P.Regular a U (R.D I)) (x : P.Crossings a (R.D I))
    (hθ : EqOn (R.theta I) (h.toRun x).theta (Icc s b))
    (hw : EqOn (R.waves I) P.waves (Icc s b))
    (hc : X.c ≤ a.c) (hC : a.C ≤ X.C) (hA : a.A ≤ X.A) (he : a.ε ≤ e)
    (hρ : 2 * x.B / x.v * (x.K + X.A ^ 2) ≤ X.ρ * X.κ) :
    ∃ r : Run s b (R.D I), FiniteStrips.WidthMatch R I r ∧ FiniteStrips.WidthCaps X e r :=
  ⟨h.toRun x, ⟨hθ, fun _ ht => congrArg FiniteStrips.Waves.net (hw ht),
    fun _ ht => congrArg (fun w => w.mass .w) (hw ht),
    fun _ ht => congrArg (fun w => w.mass .z) (hw ht),
    fun _ ht => congrArg (fun w => w.mass .contact) (hw ht)⟩, ⟨hc, hC, hA, he, hρ⟩⟩

end FlightGrid

end Width
end PeriodicEuler
end
end
