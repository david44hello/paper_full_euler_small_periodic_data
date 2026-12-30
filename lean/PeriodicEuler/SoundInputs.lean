-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.BalanceWaves
public import PeriodicEuler.Family
public import PeriodicEuler.Composite
public import PeriodicEuler.Charge
public import PeriodicEuler.PrefixLink

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace PeriodicEuler
namespace Sound
set_option autoImplicit false

/-! The time choices in Remark 3.8 precede the selection of the terminal
intervals. We keep a countable set of starts even though Waves.decay can
be called with an arbitrary left endpoint and an exact run count. -/

/-- Simple jump slices have full measure. For each fixed start the
interaction times can be listed, padding outside the time interval.
The observations are finite measures in time. -/
structure Times (T : ℝ) where
  simple : ℝ → Prop
  jumps : ∀ᵐ t : ℝ, t ∈ Icc 0 T → simple t
  interaction : ℝ → ℕ → ℝ
  observation : ℝ → ℕ → Measure ℝ
  finite : ∀ x n, IsFiniteMeasure (observation x n)
  pair : ℝ → ℝ → Prop
  available : ∀ x, ∀ᵐ y : ℝ, pair x y

variable {T b k B ρ u t : ℝ} {A K : ℝ → ℝ} {M : ℕ}

namespace Times

variable (H : Times T)

/-- The observation list includes the change measure and the crossing
measures at the countably many jumps of the approximating step functions. -/
def excluded (x : ℝ) : Set ℝ :=
  range (H.interaction x) ∪ ⋃ n, {y | 0 < H.observation x n {y}}

theorem countable (x : ℝ) : (H.excluded x).Countable := by
  refine (countable_range _).union (countable_iUnion fun n => ?_)
  let := H.finite x n
  exact Measure.countable_meas_pos_of_disjoint_iUnion (As := fun y : ℝ => {y})
    (fun y => measurableSet_singleton y) (fun _ _ h => disjoint_singleton.mpr h)

/-- In addition to the countable exclusions, any null set depending
on a fixed start can be removed. Only the chosen starts are intersected. -/
def good (x y : ℝ) : Prop := H.simple y ∧ y ∉ H.excluded x ∧ H.pair x y

theorem ae_good (x : ℝ) : ∀ᵐ y : ℝ, y ∈ Icc 0 T → H.good x y := by
  have h : ∀ᵐ y : ℝ, y ∉ H.excluded x := ae_iff.mpr (by
    simpa only [not_not, ofPred_mem_eq] using (H.countable x).measure_zero volume)
  filter_upwards [H.jumps, h, H.available x] with y hy he hp using fun hT => ⟨hy hT, he, hp⟩

theorem ae_all {Z : Set ℝ} (hz : Z.Countable) :
    ∀ᵐ y : ℝ, y ∈ Icc 0 T → ∀ x ∈ Z, H.good x y := by
  let : Countable Z := hz.to_subtype
  filter_upwards [ae_all_iff.mpr (fun x : Z => H.ae_good x)] with y hy
  exact fun hT x hx => hy ⟨x, hx⟩ hT

/-- At level n+1 take a countable dense subset of bounded simple
times good for all of level n. Only intervals carrying the bounds
almost everywhere have to contain points at every level. -/
theorem levels (ok : ℝ → Prop) :
    ∃ Z : ℕ → Set ℝ, (∀ n, (Z n).Countable) ∧
      ∀ (n : ℕ) (l r : ℝ), 0 ≤ l → l < r → r ≤ T →
        (∀ᵐ y : ℝ, y ∈ Icc l r → ok y) →
        ∃ y ∈ Ioo l r, y ∈ Z (n+1) ∧ ok y ∧ H.simple y ∧ ∀ x ∈ Z n, H.good x y := by
  let D (S : Set ℝ) := {y | y ∈ Icc 0 T ∧ ok y ∧ H.simple y ∧ ∀ x ∈ S, H.good x y}
  choose next hc hs hd using fun S => TopologicalSpace.exists_countable_dense_subset (D S)
  let Z : ℕ → Set ℝ := Nat.rec ∅ (fun _ S => next S)
  have hZ (n : ℕ) : (Z n).Countable := by
    cases n with
    | zero => exact countable_empty
    | succ n => exact hc (Z n)
  refine ⟨Z, hZ, ?_⟩
  intro n l r hl hlr hr h
  obtain ⟨v, hv, ho, hj, hg⟩ := exists_good_time hlr
    (h.and (H.jumps.and (H.ae_all (hZ n))))
  have hvT : v ∈ Icc 0 T := ⟨hl.trans hv.1.le, hv.2.le.trans hr⟩
  have hvD : v ∈ D (Z n) := ⟨hvT, ho (Ioo_subset_Icc_self hv), hj hvT, hg hvT⟩
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp (hd _ hvD) _ isOpen_Ioo hv
  exact ⟨y, hy, hy', (hs _ hy').2⟩

end Times

/-- A genuine chain uses only the selected starts, with a good
endpoint for each one. The endpoint itself need not satisfy the caps. -/
def Chain (H : Times T) (ok : ℝ → Prop) (Z : Set ℝ) (M : ℕ) (τ : ℕ → ℝ) : Prop :=
  Decay.GoodChain (Icc 0 T) H.simple H.good 1 (τ 0) (τ M) M τ ∧
    ∀ i < M, τ i ∈ Z ∧ ok (τ i)

theorem Runs.lt {edge : ℝ → ℝ → Prop} (h : Runs edge u t M) : u < t := by
  induction h with
  | single h _ => exact h.1
  | cons h _ _ ih => exact h.1.trans ih

theorem Runs.last {edge : ℝ → ℝ → Prop} (h : Runs edge u t M) : ∃ x, edge x t := by
  induction h with
  | single _ h => exact ⟨_, h⟩
  | cons _ _ _ ih => exact ih

/-- Shift each start slightly to the right, leaving room even after
a full unit step. The new chain has exactly the original number of
runs and retains at least half of the elapsed time. -/
theorem Times.starts (H : Times T) (ok : ℝ → Prop) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ y : ℝ, (∀ z ∈ Z, H.good z y) → H.simple y →
      ∀ (x : ℝ) (m : ℕ) {edge : ℝ → ℝ → Prop}, 0 ≤ x → y ≤ T →
      (∀ᵐ r : ℝ, r ∈ Icc x y → ok r) → Runs edge x y m →
      ∃ τ, Chain H ok Z m τ ∧ τ m = y ∧ (y - x) / 2 ≤ y - τ 0 := by
  obtain ⟨D, hc, hd⟩ := H.levels ok
  let Z := ⋃ n, D n
  have hz : Z.Countable := countable_iUnion hc
  refine ⟨Z, hz, ?_⟩
  intro y hy hj x m edge hx hyT hb h
  have hyt : y ∈ Icc 0 T := ⟨hx.trans h.lt.le, hyT⟩
  have aux (v : ℝ) (j : ℕ) (r : Runs edge v y j) (hv : x ≤ v)
      (n : ℕ) (a : ℝ) (ha : v < a) :
      ∃ τ, Chain H ok Z j τ ∧ τ j = y ∧ τ 0 ∈ Ioo v a ∧ ∀ z ∈ D n, H.good z (τ 0) := by
    induction r generalizing n a with
    | @single v y hvy _ =>
      obtain ⟨w, hw, hD, ho, hs, hg⟩ := hd n v (min a y) (hx.trans hv)
        (lt_min ha hvy.1) ((min_le_right _ _).trans hyT)
        (hb.mono fun _ h hp => h ⟨hv.trans hp.1, hp.2.trans (min_le_right _ _)⟩)
      have hwZ : w ∈ Z := mem_iUnion.mpr ⟨_, hD⟩
      obtain ⟨hwa, hwy⟩ := lt_min_iff.mp hw.2
      let τ : ℕ → ℝ := fun i => if i = 0 then w else y
      refine ⟨τ, ⟨⟨by decide, rfl, rfl, ?_, ?_⟩, ?_⟩, rfl, ⟨hw.1, hwa⟩, hg⟩
      · intro i hi
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
        · exact ⟨⟨(hx.trans hv).trans hw.1.le, hwy.le.trans hyT⟩, hs⟩
        · exact ⟨hyt, hj⟩
      · intro i hi
        obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
        exact ⟨hwy, show y - w < 1 by linarith only [hvy.2, hw.1], hy w hwZ⟩
      · intro i hi
        obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
        exact ⟨hwZ, ho⟩
    | @cons v v' y j hvv _ tail ih =>
      obtain ⟨w, hw, hD, ho, hs, hg⟩ := hd n v (min a v') (hx.trans hv)
        (lt_min ha hvv.1) ((min_le_right _ _).trans (tail.lt.le.trans hyT))
        (hb.mono fun _ h hp => h ⟨hv.trans hp.1, hp.2.trans ((min_le_right _ _).trans tail.lt.le)⟩)
      obtain ⟨hwa, hwv⟩ := lt_min_iff.mp hw.2
      obtain ⟨τ, ⟨hτ, hzτ⟩, he, h₀, hg'⟩ :=
        ih hy hj hyT hb h hyt (hv.trans hvv.1.le) (n+1) (w+1) (by linarith only [hw.1, hvv.2])
      refine ⟨fun i => Nat.casesOn (motive := fun _ => ℝ) i w τ,
        ⟨⟨Nat.succ_pos _, rfl, rfl, ?_, ?_⟩, ?_⟩, he, ⟨hw.1, hwa⟩, hg⟩
      · rintro (_|i) hi
        · exact ⟨⟨(hx.trans hv).trans hw.1.le, hwv.le.trans (tail.lt.le.trans hyT)⟩, hs⟩
        · exact hτ.valid i (Nat.le_of_succ_le_succ hi)
      · rintro (_|i) hi
        · exact ⟨hwv.trans h₀.1, show τ 0 - w < 1 by linarith only [h₀.2], hg' w hD⟩
        · exact hτ.step i (Nat.lt_of_succ_lt_succ hi)
      · rintro (_|i) hi
        · exact ⟨mem_iUnion.mpr ⟨_, hD⟩, ho⟩
        · exact hzτ i (Nat.lt_of_succ_lt_succ hi)
  obtain ⟨τ, hτ, he, h₀, _⟩ := aux x m h le_rfl 0 ((x+y)/2) (by linarith only [h.lt])
  exact ⟨τ, hτ, he, by linarith only [h₀.2]⟩

/-! Uniform coefficients. The error multiplying the mesh may depend on
the duration and the run count. Neither of these appears in the caps. -/

def decayCoeff (c C : ℝ) : ℝ := 4/c + 4/c*C + 3*(1+C) + C

structure Coefficients where
  L : ℝ
  solver : ℝ
  c : ℝ
  C : ℝ
  rate : ℝ
  W : ℝ
  one : 1 ≤ solver
  lower : 0 < c
  upper : c ≤ C
  crossing : 0 ≤ rate
  weight : 0 < W

namespace Coefficients

variable (p : Coefficients)

def radius : ℝ := min 1 (min (1 / (32 * p.solver^2))
  (Composite.Runs.threshold p.rate p.c p.C))

def bound : ℝ := max (PeriodWaves.balanceConstant p.L) (max (32 * p.solver^2)
  (max (2 * decayCoeff p.c p.C * p.W) (decayCoeff p.c p.C)))

theorem radius_pos : 0 < p.radius := by
  have hs := zero_lt_one.trans_le p.one
  exact lt_min zero_lt_one (lt_min (by positivity)
    (Composite.Runs.threshold_pos p.crossing p.lower p.upper))

theorem bound_pos : 0 < p.bound := by
  have hs := zero_lt_one.trans_le p.one
  exact lt_of_lt_of_le (show 0 < 32 * p.solver^2 by positivity)
    ((le_max_left _ _).trans (le_max_right _ _))

theorem small (h : 2*b + (2*k + b^2) ≤ p.radius) :
    32 * p.solver^2 * (2*b + (2*k + b^2)) ≤ 1 := by
  have hs := zero_lt_one.trans_le p.one
  have he := h.trans ((min_le_right _ _).trans (min_le_left _ _))
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp he

end Coefficients

open FiniteStrips (Model Member Short Ends Apart Run Selection Inputs)
open Decay (Piece interval)
open UnitInteractions (mass)

/-- A one-sided trace lists the physical fronts in one period. Each
strip takes a subset of their labels, disjoint even across the seam. -/
structure Trace (w : Multiset ℝ) (eligible : Piece → Prop) (V : Piece → ℝ) where
  fronts : Finset ℕ
  strength : ℕ → ℝ
  list : fronts.val.map strength = w
  take : Piece → Finset ℕ
  sub : ∀ J, eligible J → take J ⊆ fronts
  value : ∀ J, eligible J → V J = ∑ n ∈ take J, |strength n|
  apart : ∀ I J, eligible I → eligible J → Apart I J → Disjoint (take I) (take J)

theorem Trace.sum_le {w : Multiset ℝ} {eligible : Piece → Prop} {V : Piece → ℝ}
    (d : Trace w eligible V) {ι : Type*} [Fintype ι] {J : ι → Piece}
    (he : ∀ j, eligible (J j)) (hd : Pairwise fun j l => Apart (J j) (J l)) :
    ∑ j, V (J j) ≤ mass w := by
  have hp : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint (fun j => d.take (J j)) :=
    fun i _ j _ hij => d.apart _ _ (he i) (he j) (hd hij)
  calc
    _ = ∑ j, ∑ n ∈ d.take (J j), |d.strength n| :=
      Finset.sum_congr rfl fun j _ => d.value _ (he j)
    _ = ∑ n ∈ Finset.univ.biUnion (fun j => d.take (J j)), |d.strength n| :=
      (Finset.sum_biUnion hp).symm
    _ ≤ ∑ n ∈ d.fronts, |d.strength n| :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.biUnion_subset.mpr fun j _ => d.sub _ (he j)) (fun _ _ _ => abs_nonneg _)
    _ = mass (d.fronts.val.map d.strength) := by rw [UnitInteractions.mass, Multiset.map_map]; rfl
    _ = mass w := congrArg mass d.list

/-- Local front data for one mesh in one run. The crossing hypotheses
are schedules. The cuts specify ownership of incident labels at a vertex. -/
structure Fronts (p : Coefficients) (b k : ℝ) (R : Run) (x y : ℝ)
    (eligible : Piece → Prop) where
  history : PrefixLink.History
  n : ℕ
  prefixData : UnitInteractions.Prefix (2*b) p.solver history.event history.sounds n
  schedules : PrefixLink.Schedules history n (2*b) (2*k+b^2) p.solver
  vertices : Charge.Run
  matchesEvent : ∀ i < n, (vertices.vertex i).Matches (history.event i)
  strip : Piece → Charge.Strip vertices
  source : ∀ I, eligible I → R.source I = (strip I).source n
  separate : ∀ I J, eligible I → eligible J → Apart I J →
    ∀ i < n, Disjoint ((strip I).cut i) ((strip J).cut i)
  left : Trace (history.sounds 0) eligible (fun I => (R.waves I x).V)
  right : Trace (history.sounds n) eligible (fun I => (R.waves I y).V)

variable {p : Coefficients} {X : Model} {m : ℕ}

theorem Fronts.bounds {R : Run} {x y : ℝ} {eligible : Piece → Prop}
    (d : Fronts p b k R x y eligible) (hb : 0 < b) (hk : 0 ≤ k)
    (hs : 2*b + (2*k + b^2) ≤ p.radius) (hB : p.bound ≤ B)
    {ι : Type*} [Fintype ι] {J : ι → Piece}
    (he : ∀ j, eligible (J j)) (hd : Pairwise fun j l => Apart (J j) (J l)) :
    ∑ j, R.source (J j) ≤ B * runScale b k * (2*b) ∧
    ∑ j, (R.waves (J j) x).V ≤ B * (2*b) ∧ ∑ j, (R.waves (J j) y).V ≤ B * (2*b) := by
  have hC : 32 * p.solver^2 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have h1 : 1 ≤ B := by nlinarith only [p.one, hC]
  have h₂ : 2*b ≤ B * (2*b) := le_mul_of_one_le_left (by positivity) h1
  refine ⟨?_, (d.left.sum_le he hd).trans ((d.prefixData.size _ (Nat.zero_le _)).trans h₂),
    (d.right.sum_le he hd).trans ((d.prefixData.size _ le_rfl).trans h₂)⟩
  have hcut : ∀ i < d.n, Charge.Strip.DisjointAt Finset.univ (fun j => d.strip (J j)) i :=
    fun i hi r _ s _ hrs => d.separate _ _ (he r) (he s) (hd hrs) i hi
  calc
    _ = ∑ j, (d.strip (J j)).source d.n := Finset.sum_congr rfl fun j _ => d.source _ (he j)
    _ ≤ 32 * p.solver^2 * runScale b k * (2*b) :=
      Charge.Strip.sources_le hcut d.matchesEvent d.prefixData (by positivity) p.one
        (p.small hs) d.schedules.crossings
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC
      (by unfold runScale; positivity)) (by positivity)

/-- The extra regularity of a single approximating strip used in
integrating its equations. The evolution and restart inequalities
will come from the finite-family theorem. -/
structure RegularStrip (R : Run) (I : Piece) (x y : ℝ) : Prop where
  opposite : 0 ≤ (R.waves I x).mass .z
  width : ∀ s ∈ Icc x y, 0 ≤ R.D I s
  continuous : ContinuousOn (R.D I) (Icc x y)
  flux : IntervalIntegrable (fun s => R.theta I s * (R.waves I s).net) volume x y
  variation : IntervalIntegrable (fun s => (R.waves I s).mass .w) volume x y

def eligible (X : Model) (i : ℕ) (I : Piece) :=
  Short I ∧ Ends (X.good (i+1)) I

/-- Data at a chain in one orientation. All hypotheses on the
approximations are per run, mesh or terminal interval. -/
structure Geometry (p : Coefficients) (X : Model) (b k : ℝ) (M : ℕ) : Prop where
  sound : X.A = 2*b
  scale : X.κ = runScale b k
  rate : X.ρ = p.rate
  lower : X.c = p.c
  upper : X.C = p.C
  weight : X.W = p.W
  inputs : ∀ i < M, Inputs X i
  regular : ∀ i < M, ∀ e ∈ X.mesh i, FiniteStrips.Local X i e (X.run i e) →
    ∀ I, eligible X i I → RegularStrip (X.run i e) I (X.T i) (X.T (i+1))
  fronts : ∀ i < M, ∀ e ∈ X.mesh i, FiniteStrips.Local X i e (X.run i e) →
    Nonempty (Fronts p b k (X.run i e) (X.T i) (X.T (i+1)) (eligible X i))

namespace Geometry

/-- Keep the common selection while summing the actual charges. -/
theorem charges {F : Finset Piece} {η : ℝ} {s : ℕ → FiniteStrips.Choice F}
    (g : Geometry p X b k (m+1)) (hb : 0 < b) (hk : 0 ≤ k)
    (hs : 2*b + (2*k + b^2) ≤ p.radius) (hB : p.bound ≤ B)
    (h : Selection X (m+1) η (fun j : F => j.val) s) :
    Charges b k B
      (fun i j => (h.member ((Fintype.equivFin F).symm j)).source i)
      (fun i j => (h.member ((Fintype.equivFin F).symm j)).incoming i)
      (fun i j => (h.member ((Fintype.equivFin F).symm j)).outgoing i) := by
  intro i
  obtain ⟨d⟩ := g.fronts _ i.isLt _ (h.step _ i.isLt).mem (h.step _ i.isLt).fine.run
  let f := (Fintype.equivFin F).symm
  have hr := h.ready (i.val+1) i.isLt
  exact d.bounds hb hk hs hB (J := fun j => (s (i.val+1)).cut (f j))
    (fun j => ⟨hr.layout.short _, hr.good _⟩)
    (fun _ _ hne => hr.layout.apart (f.injective.ne hne))

end Geometry

/-! Each Member remembers its whole simultaneous selection. -/

namespace Strip

variable (P : Member X (m+1))

def runs : Composite.Runs where
  M := m+1
  pos := Nat.succ_pos _
  T := X.T
  step i hi := (P.cert.input i hi).time
  D i := (P.run i).D (P.target i)
  n i t := ((P.run i).waves (P.target i) t).net
  θ i := (P.run i).theta (P.target i)
  Vw i t := ((P.run i).waves (P.target i) t).mass .w
  V₀ i := ((P.run i).waves (P.target i) (X.T i)).V
  V₁ i := ((P.run i).waves (P.target i) (X.T (i+1))).V
  S i := (P.run i).source (P.target i)

def cost : ℝ := (X.strips m 0).source P

theorem cost_eq : cost P = (runs P).sbar X.A :=
  Fin.sum_univ_eq_sum_range ((runs P).charge X.A) (m+1)

theorem cost_nonneg : 0 ≤ cost P := by
  change 0 ≤ ∑ i, (P.source i + X.A^2 * P.incoming i + X.A^2 * P.outgoing i)
  apply Finset.sum_nonneg
  intro i _
  obtain ⟨hs, hl, hr⟩ := P.cost i
  exact add_nonneg (add_nonneg hs (mul_nonneg (sq_nonneg _) hl)) (mul_nonneg (sq_nonneg _) hr)

theorem regular (g : Geometry p X b k (m+1)) (i : ℕ) (hi : i < m+1) :
    RegularStrip (P.run i) (P.target i) (X.T i) (X.T (i+1)) :=
  g.regular i hi _ (P.cert.step i hi).mem (P.cert.step i hi).fine.run _
    ⟨(P.cert.ready _ hi).layout.short _, (P.cert.ready _ hi).good _⟩

theorem estimates (g : Geometry p X b k (m+1)) (hb : 0 < b) (hk : 0 ≤ k)
    (hs : 2*b + (2*k + b^2) ≤ p.radius) :
    (runs P).Estimates X.A X.κ X.ρ P.η X.c X.C := by
  refine ⟨?_, ?_, g.rate.symm ▸ p.crossing, P.cert.tolerance.le, g.lower.symm ▸ p.lower,
    ?_, fun i hi => (P.cert.bounds hi P.j).charges, fun i hi => (regular P g i hi).width,
    fun i hi => (regular P g i hi).continuous, fun i hi => (P.cert.bounds hi P.j).theta,
    fun i hi => (regular P g i hi).flux, fun i hi => (regular P g i hi).variation,
    fun i hi => (P.cert.bounds hi P.j).change, ?_⟩
  · rw [g.sound]
    have h : 2*b ≤ 1 := by linarith only [hs.trans (min_le_left _ _), hk, sq_nonneg b]
    exact (pow_le_pow_left₀ (by positivity) h 2).trans (by norm_num)
  · rw [g.scale]
    unfold runScale
    positivity
  · intro i hi
    obtain ⟨_, h₀, h₁⟩ := P.cost ⟨i, hi⟩
    exact ⟨h₀, h₁, le_add_of_nonneg_right (regular P g i hi).opposite⟩
  · intro i hi
    have h := P.cert.restart hi P.j
    exact ⟨h.2.1, h.1⟩

theorem target : P.target m = P.j.val := congrFun P.cert.last P.j

theorem width :
    (runs P).D m (X.T (m+1)) ≤ X.W * (P.j.val.2 - P.j.val.1) := by
  have hi := Nat.lt_succ_self m
  have hf := (P.cert.step m hi).fine
  have hint := (hf.finish P.j).approx
  have hshort := (P.cert.ready _ hi).layout.short P.j
  rw [P.cert.last] at hint hshort
  change FiniteStrips.width ((P.run m).weight (X.T (m+1)))
    ((P.run m).slice (P.target m) (X.T (m+1))) ≤ _
  rw [show (P.run m).slice (P.target m) (X.T (m+1)) = P.j.val from
    (P.cert.finish hi P.j).trans (target P)]
  calc
    _ ≤ ∫ _x in P.j.val.1..P.j.val.2, X.W :=
      intervalIntegral.integral_mono_on hshort.1 hint intervalIntegrable_const
        (fun x _ => hf.run.bounded_end x)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

theorem terminal :
    (X.exact (m+1) P.j.val).net ≤ (runs P).n m (X.T (m+1)) + X.C * cost P + P.η := by
  have hpaid : X.A^2 * P.outgoing (Fin.last m) ≤ cost P := by
    let f (i : Fin (m+1)) := P.source i + X.A^2 * P.incoming i + X.A^2 * P.outgoing i
    have h (i) : 0 ≤ P.source i + X.A^2 * P.incoming i :=
      add_nonneg (P.cost i).1 (mul_nonneg (sq_nonneg _) (P.cost i).2.1)
    exact (show X.A^2 * P.outgoing (Fin.last m) ≤ f (Fin.last m) from
      le_add_of_nonneg_left (h _)).trans
      (Finset.single_le_sum (f := f) (fun i _ =>
        add_nonneg (h i) (mul_nonneg (sq_nonneg _) (P.cost i).2.2)) (Finset.mem_univ _))
  have he : |(runs P).n m (X.T (m+1)) - (X.exact (m+1) P.j.val).net| ≤
      X.C * X.A^2 * P.outgoing (Fin.last m) + P.η := by
    change |((P.run m).waves (P.target m) (X.T (m+1))).net - _| ≤
      X.C * X.A^2 * ((P.run m).waves (P.target m) (X.T (m+1))).V + _
    rw [target]
    exact P.cert.terminal (i := m) rfl P.j
  linarith only [(abs_le.mp he).1, mul_le_mul_of_nonneg_left hpaid X.C_nonneg]

/-- Coefficient of the mesh error after dividing by the elapsed time. -/
def remainder (c C a : ℝ) (M : ℕ) := (4/c * (C*a + M) + 3*a*M + a) / a

theorem coeff_nonneg {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) : 0 ≤ decayCoeff c C := by
  unfold decayCoeff
  positivity

theorem remainder_nonneg {c C a : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < a) :
    0 ≤ remainder c C a M := by unfold remainder; positivity

private theorem scalar {a c C D S η n N V : ℝ} (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hS : 0 ≤ S)
    (he : N ≤ n + C * S + η)
    (hr : a * n ≤ 4/c * (D + (C * a * (S + η) + M * η)) +
      3 * a * ((1+C) * S + M * η)) (hw : D ≤ V) :
    a * N ≤ decayCoeff c C * V + a * (decayCoeff c C * S + remainder c C a M * η) := by
  have herr : a * (remainder c C a M * η) =
      (4/c * (C*a + M) + 3*a*M + a) * η := by
    rw [← mul_assoc, remainder, mul_div_cancel₀ _ ha.ne']
  have hcoef : 4/c ≤ decayCoeff c C := by
    unfold decayCoeff
    exact ((le_add_of_nonneg_right (by positivity : 0 ≤ 4/c*C)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ 3*(1+C)))).trans (le_add_of_nonneg_right hC)
  have hv := (mul_le_mul_of_nonneg_right hcoef hD).trans
    (mul_le_mul_of_nonneg_left hw (coeff_nonneg hc hC))
  unfold decayCoeff at hv ⊢
  linarith only [mul_le_mul_of_nonneg_left he ha.le, hr, hv, herr,
    show 0 ≤ 4/c * a * S by positivity]

variable {a : ℝ}

theorem right (g : Geometry p X b k (m+1)) (hb : 0 < b) (hk : 0 ≤ k)
    (hs : 2*b + (2*k + b^2) ≤ p.radius)
    (hm : ((m+1 : ℕ) : ℝ) * runScale b k ≤ p.radius)
    (ha : 0 < a) (ht : X.T (m+1) - X.T 0 = a) :
    a * (X.exact (m+1) P.j.val).net ≤
      decayCoeff X.c X.C * X.W * (P.j.val.2 - P.j.val.1) +
      a * (decayCoeff X.c X.C * cost P + remainder X.c X.C a (m+1) * P.η) := by
  have h := estimates P g hb hk hs
  have hsmall : ((m+1 : ℕ) : ℝ) * X.κ ≤ Composite.Runs.threshold X.ρ X.c X.C := by
    rw [g.scale, g.rate, g.lower, g.upper]
    exact hm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr := (h.right hsmall).2
  have hd : (runs P).duration = a := ht
  rw [Composite.Runs.error, Composite.Runs.oscillation, hd, ← cost_eq] at hr
  rw [mul_assoc (decayCoeff X.c X.C) X.W]
  exact scalar (M := m+1) ha h.c_pos X.C_nonneg
    (h.nonneg m (Nat.lt_succ_self _) _ ((runs P).finish (Nat.lt_succ_self m)))
    (cost_nonneg P) (terminal P) hr (width P)

/-! Realizes records disjointness but forgets whether its members came
from one common mesh. To use local_rarefaction_decay without summing
over unrelated approximations, first take the infimum of the one-strip
cost (including the mesh error) at each fixed terminal interval. The
exact terminal net and the length bound hold for every competitor.
After interval selection we pay these infima with one joint selection.
No attainment or interchange of a limit and a sum is needed. -/

def payments (X : Model) (m : ℕ) (a : ℝ) (I : Piece) : Set ℝ :=
  {z | ∃ Q : Member X (m+1), Q.j.val = I ∧
    z = decayCoeff X.c X.C * cost Q + remainder X.c X.C a (m+1) * Q.η}

def terminalStrips (X : Model) (m : ℕ) (a : ℝ) : Decay.Strips (Member X (m+1)) (m+1) :=
  { X.strips m 0 with
    width := fun Q => decayCoeff X.c X.C * X.W * (Q.j.val.2 - Q.j.val.1)
    net := fun Q => (X.exact (m+1) Q.j.val).net
    source := fun Q => sInf (payments X m a Q.j.val)
    error := fun _ => 0 }

theorem payment_le (hc : 0 < X.c) (ha : 0 < a) :
    sInf (payments X m a P.j.val) ≤
      decayCoeff X.c X.C * cost P + remainder X.c X.C a (m+1) * P.η := by
  refine csInf_le ⟨0, ?_⟩ ⟨P, rfl, rfl⟩
  rintro z ⟨Q, _, rfl⟩
  exact add_nonneg (mul_nonneg (coeff_nonneg hc X.C_nonneg) (cost_nonneg Q))
    (mul_nonneg (remainder_nonneg hc X.C_nonneg ha) Q.cert.tolerance.le)

theorem L3 (g : Geometry p X b k (m+1)) (hb : 0 < b) (hk : 0 ≤ k)
    (hs : 2*b + (2*k + b^2) ≤ p.radius)
    (hm : ((m+1 : ℕ) : ℝ) * runScale b k ≤ p.radius)
    (ha : 0 < a) (ht : X.T (m+1) - X.T 0 = a) :
    (terminalStrips X m a).L3 a 1 := by
  intro Q
  simp only [terminalStrips, one_mul, add_zero]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' ha]
  refine le_csInf ⟨_, Q, rfl, rfl⟩ ?_
  rintro z ⟨R, he, rfl⟩
  rw [div_le_iff₀' ha, sub_le_iff_le_add', ← he]
  exact right R g hb hk hs hm ha ht

theorem finish_eq {F : Finset Piece} {f : F → Member X (m+1)}
    (hf : (terminalStrips X m a).Realizes F f)
    (j : F) (hj : j.val.1 ≤ j.val.2) : (f j).j.val = j.val := by
  have he : Icc j.val.1 j.val.2 = Icc (f j).j.val.1 (f j).j.val.2 := (hf.1 j).symm
  obtain ⟨hl, hr⟩ := (Icc_eq_Icc_iff hj).mp he
  exact Prod.ext hl.symm hr.symm

variable {μp μm : Measure ℝ}

def Exact (X : Model) (M : ℕ) (μp μm : Measure ℝ) : Prop :=
  ∀ I, Decay.Admissible (X.good M) (Ioc 0 1) I →
    (X.exact M I).net = Decay.signedMass μp μm (interval I)

theorem families (g : Geometry p X b k (m+1)) (he : Exact X (m+1) μp μm) :
    (terminalStrips X m a).FiniteFamilies (X.good (m+1)) (Ioc 0 1) μp μm 0
      (decayCoeff X.c X.C * X.W) := by
  intro F hF δ hδ
  have hJ : Ioc (0 : ℝ) 1 ⊆ Icc 0 (0+1) := by simpa using
    (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1)
  obtain ⟨f, hf, _⟩ := FiniteStrips.decay_finiteFamilies g.inputs hJ le_rfl
    (K := 0) he F hF δ hδ
  have hr : (terminalStrips X m a).Realizes F f := hf
  refine ⟨f, hr, fun j => ?_⟩
  have hj := hF.sub j.val j.property
  simp only [terminalStrips, finish_eq hr j hj.1.le, he _ hj, sub_self, abs_zero, zero_mul,
    zero_add, hδ.le, le_refl, and_self]

theorem sum_cost {F : Finset Piece} {η : ℝ} {s : ℕ → FiniteStrips.Choice F}
    (g : Geometry p X b k (m+1)) (h : Selection X (m+1) η (fun j : F => j.val) s) :
    ∑ j : F, cost (h.member j) = sources b
      (fun i j => (h.member ((Fintype.equivFin F).symm j)).source i)
      (fun i j => (h.member ((Fintype.equivFin F).symm j)).incoming i)
      (fun i j => (h.member ((Fintype.equivFin F).symm j)).outgoing i) := by
  rw [← Equiv.sum_comp (Fintype.equivFin F).symm (fun j => cost (h.member j))]
  unfold sources
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [cost, Model.strips, g.sound]

/-- Pay all the selected intervals using the same runs, with total
extra error bounded independently of the size of the selected family. -/
theorem pay {F : Finset Piece} (g : Geometry p X b k (m+1)) (ha : 0 < a)
    (hF : Decay.Family (X.good (m+1)) (Ioc 0 1) F)
    {f : F → Member X (m+1)} (hr : (terminalStrips X m a).Realizes F f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (s : ℕ → FiniteStrips.Choice F)
      (h : Selection X (m+1) η (fun j : F => j.val) s),
      (∑ j, (terminalStrips X m a).source (f j)) ≤
        decayCoeff X.c X.C * (∑ j, cost (h.member j)) + ε := by
  have hc : 0 < X.c := g.lower.symm ▸ p.lower
  let E := remainder X.c X.C a (m+1)
  have hE : 0 ≤ E := remainder_nonneg hc X.C_nonneg ha
  let η := ε / (F.card * E + 1)
  have hη : 0 < η := by unfold η; positivity
  have hJ : Ioc (0 : ℝ) 1 ⊆ Icc 0 (0+1) := by simpa using
    (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1)
  obtain ⟨hl, hg⟩ := FiniteStrips.layout_of_family hJ hF
  obtain ⟨s, h⟩ := FiniteStrips.finite_families g.inputs hη hl hg
  refine ⟨η, s, h, ?_⟩
  calc
    _ ≤ ∑ j : F, (decayCoeff X.c X.C * cost (h.member j) + E * η) := by
      refine Finset.sum_le_sum fun j _ => ?_
      change sInf (payments X m a (f j).j.val) ≤ _
      rw [finish_eq hr j (hF.sub j.val j.property).1.le]
      exact payment_le (h.member j) hc ha
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul]
      have he : (F.card * E + 1) * η = ε := mul_div_cancel₀ _ (by positivity)
      linarith only [he, hη]

end Strip

/-- The Jordan parts at the endpoint and their identification with the
signed interval masses and the positive period mass. -/
structure Terminal (X : Model) (M : ℕ) (q : ℝ) where
  plus : Measure ℝ
  minus : Measure ℝ
  posFinite : IsLocallyFiniteMeasure plus
  negFinite : IsLocallyFiniteMeasure minus
  noAtoms : NullSingletonClass plus
  singular : plus ⟂ₘ minus
  good : ∀ᵐ x : ℝ, X.good M x
  signed : Strip.Exact X M plus minus
  period : plus.real (Ioc 0 1) = q

/-- One-period decay for either orientation. Only the choice of mesh
needs to depend on the strip count, run count or duration. -/
theorem Geometry.localDecay {q d : ℝ} (g : Geometry p X b k (m+1))
    (data : Terminal X (m+1) q) (hb : 0 < b) (hk : 0 ≤ k)
    (hs : 2*b + (2*k + b^2) ≤ p.radius)
    (hm : ((m+1 : ℕ) : ℝ) * runScale b k ≤ p.radius)
    (hB : p.bound ≤ B) (hd : 0 < d) (ht : d / 2 ≤ X.T (m+1) - X.T 0) :
    LocalDecay q d b k B (m+1) := by
  intro ε hε
  let a := X.T (m+1) - X.T 0
  have ha : 0 < a := (half_pos hd).trans_le ht
  have hc : 0 < X.c := g.lower.symm ▸ p.lower
  have hL := Strip.coeff_nonneg hc X.C_nonneg
  have hw := mul_nonneg hL X.W_pos.le
  let _ := data.posFinite
  let _ := data.negFinite
  let _ := data.noAtoms
  obtain ⟨F, f, hF, hr, hq⟩ := Decay.local_rarefaction_decay data.singular data.good
    Ioo_subset_Ioc_self Ioc_subset_Icc_self ha zero_le_one hw
    (Strip.families g data.signed) (Strip.L3 g hb hk hs hm ha rfl) (half_pos hε)
  rw [data.period, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_mul, mul_one,
    add_zero, one_mul] at hq
  obtain ⟨η, s, h, hpay⟩ := Strip.pay g ha hF hr (half_pos hε)
  have hbudget : max (2 * decayCoeff X.c X.C * X.W) (decayCoeff X.c X.C) ≤ B := by
    rw [g.lower, g.upper, g.weight]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  obtain ⟨hW, hC⟩ := max_le_iff.mp hbudget
  have htime : decayCoeff X.c X.C * X.W / a ≤ B / d := by
    calc
      _ ≤ decayCoeff X.c X.C * X.W / (d/2) :=
        div_le_div_of_nonneg_left hw (half_pos hd) ht
      _ = (2 * decayCoeff X.c X.C * X.W) / d := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hW hd.le
  have hsum := mul_le_mul_of_nonneg_right hC
    (Finset.sum_nonneg (s := Finset.univ) (fun j _ => Strip.cost_nonneg (h.member j)))
  refine ⟨_, _, _, _, g.charges hb hk hs hB h, ?_⟩
  rw [← Strip.sum_cost g h]
  linarith only [hq, hpay, htime, hsum]

/-! Assemble the inputs on a chain from data for single good pairs.
The exact fields are functions of time. Good spatial points, meshes
and the terminal strip construction may depend on both times. -/

structure Tracking where
  initial : ℝ → ℝ → Prop
  good : ℝ → ℝ → ℝ → Prop
  exact : ℝ → Piece → FiniteStrips.Waves
  weight : ℝ → ℝ → ℝ
  mesh : ℝ → ℝ → Set ℝ
  run : ℝ → ℝ → ℝ → Run

namespace Tracking

variable (d : Tracking)

/-- The starts selected by Times.starts are themselves simple.
Their positive atoms vanish, including at the first cut. -/
def model (p : Coefficients) (b k : ℝ) (τ : ℕ → ℝ) : Model where
  T := τ
  mesh i := d.mesh (τ i) (τ (i+1))
  good
    | 0 => d.initial (τ 0)
    | i+1 => d.good (τ i) (τ (i+1))
  exact i := d.exact (τ i)
  weight i := d.weight (τ i)
  atom _ _ := 0
  simple₀ := True
  run i := d.run (τ i) (τ (i+1))
  A := 2*b
  C := p.C
  c := p.c
  W := p.W
  κ := runScale b k
  ρ := p.rate
  C_nonneg := p.lower.le.trans p.upper
  W_pos := p.weight

def pair (p : Coefficients) (b k x y : ℝ) : Model :=
  d.model p b k (fun i => if i = 0 then x else y)

/-- Only a single good pair is referenced. In particular no hypothesis
about a comparison of adjacent approximations is needed. -/
structure Edge (p : Coefficients) (b k x y q : ℝ) : Prop where
  geometry : Geometry p (d.pair p b k x y) b k 1
  terminal : Nonempty (Terminal (d.pair p b k x y) 1 q)

variable {d} {τ : ℕ → ℝ} {q : ℝ → ℝ}

private theorem local_iff {i : ℕ} {e : ℝ} {R : Run} :
    FiniteStrips.Local (d.pair p b k (τ i) (τ (i+1))) 0 e R ↔
      FiniteStrips.Local (d.model p b k τ) i e R := by
  constructor <;> intro h <;>
    refine ⟨h.order, h.side, h.terminal, h.bounded, h.integrable, h.bounded_end,
      ?_, h.cost, h.countable, h.gap, fun _ => h.positive (Or.inr trivial),
      fun _ => h.boundary (Or.inr trivial), h.sampling⟩ <;>
    intro I hI hg <;>
    have he := h.estimates I hI hg <;>
    exact ⟨he.charges, he.theta, he.differential, he.crossing, he.change⟩

theorem geometry (edges : ∀ i < M, d.Edge p b k (τ i) (τ (i+1)) (q (τ (i+1)))) :
    Geometry p (d.model p b k τ) b k M := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro i hi
    have h := (edges i hi).geometry.inputs 0 Nat.zero_lt_one
    refine ⟨h.time, ?_, fun _ _ => rfl, h.pos, h.small,
      h.localRun.mono (fun _ he => local_iff.mp he), h.initial, h.terminal, h.limits⟩
    cases i with
    | zero => exact h.good
    | succ j =>
      obtain ⟨v⟩ := (edges j (Nat.lt_of_succ_lt hi)).terminal
      exact v.good
  · intro i hi e he hl
    exact (edges i hi).geometry.regular 0 Nat.zero_lt_one e he (local_iff.mpr hl)
  · intro i hi e he hl
    exact (edges i hi).geometry.fronts 0 Nat.zero_lt_one e he (local_iff.mpr hl)

theorem decay {l : ℝ} (edges : ∀ i < M, d.Edge p b k (τ i) (τ (i+1)) (q (τ (i+1))))
    (hM : 0 < M) (hb : 0 < b) (hk : 0 ≤ k)
    (hs : 2*b + (2*k + b^2) ≤ p.radius)
    (hm : M * runScale b k ≤ p.radius) (hB : p.bound ≤ B)
    (hl : 0 < l) (ht : l / 2 ≤ τ M - τ 0) :
    LocalDecay (q (τ M)) l b k B M := by
  cases M with
  | zero => exact (lt_irrefl _ hM).elim
  | succ m =>
    obtain ⟨v⟩ := (edges m (Nat.lt_succ_self m)).terminal
    have data : Terminal (d.model p b k τ) (m+1) (q (τ (m+1))) :=
      ⟨v.plus, v.minus, v.posFinite, v.negFinite, v.noAtoms, v.singular, v.good,
        v.signed, v.period⟩
    exact (geometry edges).localDecay data hb hk hs hm hB hl ht

end Tracking

/-- Geometric data for a regular trajectory. Once countably many
starts have been fixed, the approximations are needed only for
single good pairs from those starts. The two orientations use the
positive masses of the same period decomposition. -/
structure GeometricInputs (p : Coefficients) (U : Flow) (A K : ℝ → ℝ) (b k T : ℝ) where
  times : Times T
  period : ℝ → PeriodWaves
  identities : ∀ᵐ t : ℝ, t ∈ Icc 0 T → WaveBounds A K b k t →
    (period t).U = U t ∧ (period t).A = A t ∧ (period t).Identities (K t) p.L
  tracking : ∀ Z : Set ℝ, Z.Countable → ∃ w z : Tracking,
    ∀ x ∈ Z, x ∈ Icc 0 T → WaveBounds A K b k x → times.simple x →
      ∀ y ∈ Icc 0 T, y ∈ Ioo x (x+1) → times.good x y →
        w.Edge p b k x y ((period y).wMass (·⁺)) ∧
        z.Edge p b k x y ((period y).zMass (·⁺))

variable {G : Gas} {U : Flow}

/-- A single constructor for the hypothesis of sound_ii and the
wave hypothesis of the bootstrap. The common B may be enlarged and
the common radius reduced before the caps and horizon are chosen. -/
theorem WaveInputs.of_geometry (hB : p.bound ≤ B) (hr : ρ ≤ p.radius)
    (supply : 0 < b → 0 ≤ k → 2*b + (2*k + b^2) ≤ ρ → 0 < T →
      (∀ r ∈ Icc 0 T, RegularTime G U r) → Nonempty (GeometricInputs p U A K b k T)) :
    WaveInputs G U A K B ρ b k T := by
  intro hb hk hs hT valid
  obtain ⟨d⟩ := supply hb hk hs hT valid
  obtain ⟨Z, hz, hchain⟩ := d.times.starts (WaveBounds A K b k)
  obtain ⟨w, z, edge⟩ := d.tracking Z hz
  let good (x y : ℝ) := y ∈ Ioo x (x+1) ∧ d.times.good x y ∧ ∀ v ∈ Z, d.times.good v y
  refine ⟨⟨fun y => (d.period y).wMass (·⁺), fun y => (d.period y).zMass (·⁺),
    good, ?_, ?_, ?_⟩⟩
  · filter_upwards [d.identities] with y hy
    intro hmem hbound
    obtain ⟨_, he, hi⟩ := hy hmem hbound
    have hsmall : (d.period y).A ≤ 1 := by
      rw [he]
      exact hbound.1.trans (by
        linarith only [hs.trans (hr.trans (min_le_left _ _)), hb, hk, sq_nonneg b])
    rw [← he]
    exact PeriodBalance.of_waves hi hsmall ((le_max_left _ _).trans hB)
  · intro x hx _
    have hne : ∀ᵐ y : ℝ, y ≠ x+1 := by rw [ae_iff]; simp
    filter_upwards [d.times.ae_good x, d.times.ae_all hz, hne] with y hy hall hneq
    intro hm hyT
    have hy' : y ∈ Icc 0 T := ⟨hx.1.trans hm.1.le, hyT⟩
    exact ⟨⟨hm.1, hm.2.lt_of_ne hneq⟩, hy hy', hall hy'⟩
  · intro x y M hx hy bounds runs hm
    obtain ⟨_, _, _, hend, hall⟩ := runs.last
    obtain ⟨τ, ⟨hτ, hZ⟩, he, ht⟩ := hchain y hall hend.1 x M hx hy bounds runs
    have steps (i : ℕ) (hi : i < M) := by
      obtain ⟨hi₀, hsi⟩ := hτ.valid i hi.le
      obtain ⟨hlt, hlt', hg⟩ := hτ.step i hi
      exact edge (τ i) (hZ i hi).1 hi₀ (hZ i hi).2 hsi (τ (i+1)) (hτ.valid _ hi).1
        ⟨hlt, by linarith only [hlt']⟩ hg
    have hl := sub_pos.mpr runs.lt
    have htime : (y-x)/2 ≤ τ M - τ 0 := by rw [he]; exact ht
    have hw := Tracking.decay (q := fun r => (d.period r).wMass (·⁺))
      (fun i hi => (steps i hi).1) hτ.positive hb hk (hs.trans hr) (hm.trans hr) hB hl htime
    have hz' := Tracking.decay (q := fun r => (d.period r).zMass (·⁺))
      (fun i hi => (steps i hi).2) hτ.positive hb hk (hs.trans hr) (hm.trans hr) hB hl htime
    rw [he] at hw hz'
    exact ⟨hw, hz'⟩

end Sound
end PeriodicEuler
end
end
