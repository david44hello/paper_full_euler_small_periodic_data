-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.MeshLink
public import PeriodicEuler.Compete
public import PeriodicEuler.Family
public import PeriodicEuler.RestartMesh
public import PeriodicEuler.StripHistory
public import PeriodicEuler.Width

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter
open scoped Classical Topology
namespace PeriodicEuler
namespace LongBudget

open UnitInteractions LongSources
open Decay (Piece)
open FiniteStrips (Apart Short)
open CompressionLink (Constants Steps)

set_option autoImplicit false

/-! Lemma 4.5. Strip labels in the short run can differ from the labels of
the composite strips. In particular a terminal interval has a separate
kind (a) competitor in each of the two families.

Use Sample.ofPlan for the two launch rosters. Supply Windows on all
disjoint short families, and Sections only on the large-initial part
of each eligible family. Run.estimates gives LongSources.Step.Estimates.
For a fixed finite family choose Accuracy.exists_pos before refining
the meshes with Sample.eventually_fine. Chain.atPeak then supplies the
Steps field of a backward run, a middle block family or a cell family.
The geometric inputs are independent of which columns pass a row test. -/

variable {α ι ℓ : Type*} {J : Finset α} {D : α → ℝ} {b B : ℝ}

/-- Clamp the right end on the lift before projecting. A collapsed interval
has empty interior. A full turn retains just one possible endpoint atom. -/
def right (p : Piece) := Localize.clampAt p.1 (p.1 + 1) p.2

theorem right_eq {p : Piece} (hp : Short p) : right p = p.2 :=
  Localize.clamp_eq hp

theorem right_bounds (p : Piece) : p.1 ≤ right p ∧ right p ≤ p.1 + 1 :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

def interiorArc (p : Piece) : Arc where
  lift := Set.Ioo p.1 (right p)
  connected := Set.ordConnected_Ioo
  short := by
    intro x hx y hy
    linarith only [hx.2, hy.1, (right_bounds p).2]
  measurable := MeshLink.proj_meas measurableSet_Ioo
    (fun _ hx => ⟨hx.1.le, hx.2.trans_le (right_bounds p).2⟩)

theorem arc_length (p : Piece) : (interiorArc p).length = right p - p.1 :=
  Real.volume_real_Ioo_of_le (right_bounds p).1

/-- The width used by the short and composite strips dominates the
length tested by concentration, also on a section crossing the seam. -/
theorem arc_length_le {p : Piece} {cMin cMax : ℝ} {speed : ℝ → ℝ}
    (hp : Short p) (hc : 0 < cMin)
    (hb : ∀ m ∈ Set.Icc p.1 p.2, speed m ∈ Set.Icc cMin cMax)
    (hi : IntervalIntegrable (fun m => Real.sqrt (cMax / speed m)) volume p.1 p.2) :
    (interiorArc p).length ≤ Width.weighted cMax speed p.1 p.2 := by
  rw [arc_length, right_eq hp]
  exact (Width.weighted_bounds hp.1 hc hb hi).1

theorem arcs_disjoint {p : α → Piece}
    (apart : (J : Set α).Pairwise fun i j => Apart (p i) (p j)) :
    (J : Set α).PairwiseDisjoint (fun i => (interiorArc (p i)).carrier) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  change x ∈ Set.Ioo (p i).1 (right (p i)) at hx
  change y ∈ Set.Ioo (p j).1 (right (p j)) at hy
  have lt {a : ℝ} {t : Piece} (ha : a ∈ Set.Ioo t.1 (right t)) : a < t.2 :=
    (lt_min_iff.mp ((lt_max_iff.mp ha.2).resolve_left (not_lt.mpr ha.1.le))).1
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp he)
  rw [zsmul_eq_mul, mul_one] at hk
  rcases apart hi hj hij k with h | h
  · linarith only [lt hx, hy.1, hk, h]
  · linarith only [lt hy, hx.1, hk, h]

/-- The fan at each mesh node has the mass of the sampled signed jump.
The same packets can be used for the dense supremum and both initial rows. -/
structure Packets (μ : SignedMeasure Circle) (nodes : Finset Circle) where
  fan : Circle → Multiset ℝ
  split : ∀ q ∈ nodes, Output 0 (μ {q}) (fan q)

variable {μ : SignedMeasure Circle} {nodes : Finset Circle} {p : α → Piece}
  {a : Packets μ nodes}

/-- Initial ownership. A node can lie on several boundaries, including
at a zero-width section. At each node all the chosen submultisets fit
simultaneously into the resolved fan. -/
structure Initial (a : Packets μ nodes) (J : Finset α) (p : α → Piece) where
  take : α → Circle → Multiset ℝ
  allocated : ∀ q ∈ nodes, ∃ rest, (∑ j ∈ J, take j q) + rest = a.fan q
  location : ∀ j ∈ J, ∀ q ∈ nodes, take j q ≠ 0 →
    ∃ x ∈ Set.Icc (p j).1 (right (p j)), (x : Circle) = q

namespace Initial

variable (g : Initial a J p)

def strength (j : α) := ∑ q ∈ nodes, mass (g.take j q)

theorem nonneg (j : α) : 0 ≤ g.strength j :=
  sum_nonneg fun _ _ => mass_nonneg _

theorem strength_eq (j : α) :
    g.strength j = mass (∑ q ∈ nodes, g.take j q) := by
  let h : Multiset ℝ →+ ℝ := ⟨⟨mass, by simp [mass]⟩, mass_add⟩
  exact (map_sum h _ _).symm

theorem node_cap {q : Circle} (hq : q ∈ nodes) :
    ∑ j ∈ J, mass (g.take j q) ≤ |μ {q}| := by
  obtain ⟨rest, he⟩ := g.allocated q hq
  let h : Multiset ℝ →+ ℝ := ⟨⟨mass, by simp [mass]⟩, mass_add⟩
  rw [← (a.split q hq).total, ← he, mass_add]
  exact (map_sum h _ _).symm.le.trans (le_add_of_nonneg_right (mass_nonneg _))

/-- All endpoints at the same circle point draw on a single jump.
The estimate even counts the interior nodes of every strip. -/
theorem node_cubes (t : Finset α) (ht : t ⊆ J) (B : ℝ) :
    ∑ j ∈ t, ∑ q ∈ nodes, mass (g.take j q) ^ 3 ≤
      concentration (Sampling.Part.variation.mass μ) B := by
  rw [sum_comm]
  refine le_trans (sum_le_sum fun q hq => Dense.share_cubes_le
    (fun j (_ : j ∈ t) => mass_nonneg (g.take j q)) ?_) (StripHistory.atom_cubes μ nodes B)
  exact (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => mass_nonneg _)).trans (g.node_cap hq)

def inner (μ : SignedMeasure Circle) (p : α → Piece) (j : α) :=
  WaveMass.amount (Sampling.Part.variation.mass μ) (interiorArc (p j))

theorem interior_le {j : α} (hj : j ∈ J) :
    ∑ q ∈ nodes with q ∈ (interiorArc (p j)).carrier, mass (g.take j q) ≤
      inner μ p j := by
  let t := nodes.filter fun q => q ∈ (interiorArc (p j)).carrier
  have hd : (t : Set Circle).PairwiseDisjoint (fun q => ({q} : Set Circle)) :=
    fun _ _ _ _ h => Set.disjoint_singleton.mpr h
  have sub : (⋃ q ∈ t, ({q} : Set Circle)) ⊆ (interiorArc (p j)).carrier := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Set.mem_iUnion₂.mp hx
    exact (mem_filter.mp hq).2
  refine le_trans ?_ (measureReal_mono (μ := μ.totalVariation) sub)
  rw [measureReal_biUnion_finset hd (fun q _ => .singleton q)]
  apply sum_le_sum
  intro q hq
  exact ((single_le_sum (f := fun i => mass (g.take i q)) (fun _ _ => mass_nonneg _) hj).trans
    (g.node_cap (mem_filter.mp hq).1)).trans (μ.norm_le_totalVariation _)

/-- If the interior does not carry a third of the mass, one of the at
most two remaining nodes carries a third, even for a split fan. -/
theorem large {j : α} (hj : j ∈ J) :
    g.strength j ≤ 3 * inner μ p j ∨ ∃ q ∈ nodes, g.strength j ≤ 3 * mass (g.take j q) := by
  by_contra! h
  let s := (interiorArc (p j)).carrier
  let t := nodes.filter fun q => q ∉ s
  let tips : Finset Circle := {((p j).1 : Circle), (right (p j) : Circle)}
  have small : ∑ q ∈ t, mass (g.take j q) ≤ ∑ _q ∈ t ∩ tips, g.strength j / 3 := by
    rw [show t ∩ tips = t.filter (· ∈ tips) by ext; simp, sum_filter (fun q => q ∈ tips)]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hn, ho⟩ := mem_filter.mp hq
    split
    · linarith only [h.2 q hn]
    · rename_i hnq
      have hz : g.take j q = 0 := by
        by_contra hnz
        obtain ⟨x, ⟨hl, hr⟩, rfl⟩ := g.location j hj q hn hnz
        rcases hl.eq_or_lt with he | hl
        · exact hnq (by simp [tips, he])
        rcases hr.eq_or_lt with he | hr
        · exact hnq (by simp [tips, he])
        exact ho ⟨x, ⟨hl, hr⟩, rfl⟩
      simp [hz, mass]
  have ht : ((t ∩ tips).card : ℝ) ≤ 2 := by
    have hc : (t ∩ tips).card ≤ 2 :=
      (card_le_card inter_subset_right).trans (card_le_two)
    exact_mod_cast hc
  rw [sum_const, nsmul_eq_mul] at small
  have hs := small.trans (mul_le_mul_of_nonneg_right ht (div_nonneg (g.nonneg j) (by norm_num)))
  have eq := sum_filter_add_sum_filter_not nodes (fun q => q ∈ s) (fun q => mass (g.take j q))
  change _ + (∑ q ∈ t, mass (g.take j q)) = g.strength j at eq
  linarith only [h.1, g.interior_le hj, hs, eq]

/-- The initial row at doubled sampling density. No cutoff and no lower
mass bound on the strip are needed. -/
theorem budget (apart : (J : Set α).Pairwise fun i j => Apart (p i) (p j))
    (width : ∀ j ∈ J, 6 * B * (interiorArc (p j)).length ≤ b * D j) :
    RowBudget J D g.strength b 0
      (54 * concentration (Sampling.Part.variation.mass μ) (2 * B)) := by
  intro t ht test
  let keep := fun j => g.strength j ≤ 3 * inner μ p j
  have inside : ∑ j ∈ t with keep j, inner μ p j ^ 3 ≤
      concentration (Sampling.Part.variation.mass μ) (2 * B) := by
    apply CompressionLink.budget_of_arcs (ν := Sampling.Part.variation.mass μ)
      (f := fun j => interiorArc (p j)) (d := fun j => (interiorArc (p j)).length)
      (arcs_disjoint apart) (fun _ _ => rfl) (fun _ _ => rfl) le_rfl _
      ((filter_subset _ _).trans ht)
    intro j hj
    obtain ⟨hjt, hk⟩ := mem_filter.mp hj
    change 2 * B * (interiorArc (p j)).length ≤ inner μ p j
    unfold keep at hk
    linarith only [width j (ht hjt), (test j hjt).1, hk]
  calc
    _ ≤ ∑ j ∈ t, 27 * ((if keep j then inner μ p j ^ 3 else 0) +
        ∑ q ∈ nodes, mass (g.take j q) ^ 3) := by
      refine sum_le_sum fun j hj => ?_
      have scale {x : ℝ} (hx : g.strength j ≤ 3 * x) :
          g.strength j ^ 3 ≤ 27 * x ^ 3 := by
        simpa only [mul_pow, show (3 : ℝ) ^ 3 = 27 by norm_num] using
          pow_le_pow_left₀ (g.nonneg j) hx 3
      have hn (q) (_ : q ∈ nodes) : 0 ≤ mass (g.take j q) ^ 3 :=
        pow_nonneg (mass_nonneg _) _
      split
      · next h => linarith only [scale h, sum_nonneg hn]
      · next h =>
        obtain ⟨q, hq, he⟩ := (g.large (ht hj)).resolve_left h
        linarith only [scale he, single_le_sum hn hq]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter]
      linarith only [inside, g.node_cubes t ht (2 * B)]

end Initial

variable {u : Dense.Run ι} {c : Constants} {κ : ℝ}

/-- For Lemma 4.3 a disjoint test family need not qualify for W.
In particular, the source cutoff is only half the mass cutoff. -/
structure Windows (ℓ : Type*) (u : Dense.Run ι) where
  window : Finset ι → SourceSplit.Window ι ℓ
  account : ∀ I, u.disjoint I → (window I).Accounting u I
  place : ∀ I, u.disjoint I → (window I).Placement u I
  constants : ∀ I, u.disjoint I → (window I).Constants u
  geometry : ∀ I, u.disjoint I → ∃ d : Compete.Scene (window I), d.Pool u I

namespace Windows

variable (w : Windows ℓ u) {I : Finset ι}

include w in
theorem complete (hd : u.disjoint I) :
    ∃ v : SourceSplit.Window ι ℓ, v.Accounting u I ∧ v.Placement u I ∧
      v.Constants u ∧ v.Competitors u I := by
  obtain ⟨_,pool⟩ := w.geometry I hd
  exact pool.window (w.account I hd) (w.place I hd) (w.constants I hd)

def realized (I : Finset ι) :=
  if h : u.disjoint I then (w.complete h).choose else w.window I

theorem spec (hd : u.disjoint I) :
    (w.realized I).Accounting u I ∧ (w.realized I).Placement u I ∧
      (w.realized I).Constants u ∧ (w.realized I).Competitors u I := by
  rw [realized,dite_eq_left hd]
  exact (w.complete hd).choose_spec

def short {Y : Waves} (sections : ∀ I, u.Eligible I →
    Nonempty (Dense.Sections u (ShortLink.arcSample Y) (u.initial I))) :
    ShortLink.Strips ℓ u Y where
  window := w.realized
  account := fun _ hi => (w.spec hi.1).1
  place := fun _ hi => (w.spec hi.1).2.1
  constants := fun _ hi => (w.spec hi.1).2.2.1
  compete := fun _ hi => (w.spec hi.1).2.2.2
  sections := sections

include w in
theorem source (hd : u.disjoint I) :
    RowBudget I u.D u.S (u.C₁ * u.κ * (u.Cstar * u.B)) (Real.sqrt u.ε / 2)
      (2 * u.C ^ 6 * u.κ ^ 3 * u.W) :=
  fun _ ht => SourceSplit.Window.sources (w.spec hd).1 (w.spec hd).2.1
    (w.spec hd).2.2.1 (w.spec hd).2.2.2 ht

include w in
theorem nonneg (hd : u.disjoint I) {i : ι} (hi : i ∈ I) : 0 ≤ u.S i := by
  rw [(w.account I hd).source i hi]
  exact Charge.Strip.source_nonneg _ _

end Windows

/-- Common constants. The short source threshold and its cubic coefficient
are different constants in Lemma 4.3. Both comparisons are needed. -/
structure Scale (u : Dense.Run ι) (c : Constants) (κ : ℝ) : Prop where
  kappa : u.κ = κ
  density : u.Cstar * u.B ≤ c.Bstar
  initial : 6 * u.B ≤ c.Bstar
  trigger : u.C₁ ≤ c.C
  source : 2 * u.C ^ 6 ≤ c.C
  dense : 864 ≤ c.C

/-- Choose common constants from uniform upper bounds on the short-run
density, trigger and splitting constants. None depend on the mesh. -/
def constants (M H Bstar B C₁ C : ℝ) (hm : 0 ≤ M) (hh : 1 ≤ H) : Constants where
  M := M
  H := H
  Bstar := max Bstar (max (6 * B) 0)
  C := max C₁ (max (2 * C ^ 6) 864)
  count := hm
  one := hh
  density := (le_max_right _ _).trans (le_max_right _ _)
  step := (by norm_num : (0 : ℝ) ≤ 864).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem Scale.of_bounds {M H Bstar C₁ C : ℝ} (hm : 0 ≤ M) (hh : 1 ≤ H) (hk : u.κ = κ)
    (hd : u.Cstar * u.B ≤ Bstar) (hb : u.B ≤ B) (ht : u.C₁ ≤ C₁) (hs : u.C ≤ C) :
    Scale u (constants M H Bstar B C₁ C hm hh) κ where
  kappa := hk
  density := hd.trans (le_max_left _ _)
  initial := (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 6)).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  trigger := ht.trans (le_max_left _ _)
  source := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.hC hs 6) (by norm_num)).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  dense := (le_max_right _ _).trans (le_max_right _ _)

/-- A single short strip for each composite label. Only strips contributing
positive source must have distinct labels. -/
structure Labels (u : Dense.Run ι) (J : Finset α) where
  tag : α → ι
  separate : u.disjoint (J.image tag)
  distinct : Set.InjOn tag {j | j ∈ J ∧ 0 < u.S (tag j)}

namespace Labels

variable (l : Labels u J)

def src (j : α) := u.S (l.tag j)
def width (j : α) := u.D (l.tag j)

theorem nonneg (w : Windows ℓ u) (j : α) (hj : j ∈ J) : 0 ≤ l.src j :=
  w.nonneg l.separate (mem_image_of_mem l.tag hj)

theorem budget (w : Windows ℓ u) (h : Scale u c κ) (hw : ∀ j ∈ J, l.width j ≤ D j) :
    RowBudget J D l.src (c.C * κ * c.Bstar) (Real.sqrt u.ε / 2) (c.C * κ ^ 3 * u.W) := by
  rw [← h.kappa]
  have hb : u.C₁ * u.κ * (u.Cstar * u.B) ≤ c.C * u.κ * c.Bstar :=
    mul_le_mul (mul_le_mul_of_nonneg_right h.trigger u.hk) h.density
      (mul_nonneg u.hstar.le u.hB.le) (mul_nonneg c.step u.hk)
  intro t ht test
  have inj : Set.InjOn l.tag (t : Set α) := by
    apply l.distinct.mono
    intro j hj
    exact ⟨ht hj, (half_pos (Real.sqrt_pos_of_pos u.he)).trans_le (test j hj).2⟩
  have hr := w.source l.separate (t.image l.tag) (image_subset_image ht)
  rw [show (∑ j ∈ t, l.src j ^ 3) = ∑ i ∈ t.image l.tag, u.S i ^ 3 from
    (sum_image (f := fun i => u.S i ^ 3) inj).symm]
  refine (hr ?_).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.source (pow_nonneg u.hk _)) u.nonneg)
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  exact ⟨(mul_le_mul hb (hw j (ht hj)) (u.width_nonneg _) (mul_nonneg
    (mul_nonneg c.step u.hk) c.density)).trans (test j hj).1, (test j hj).2⟩

end Labels

/-- The last roster is read immediately before the terminal time.
Boundary fronts are excluded by the choice of the two cuts. -/
def last (v : List (Circle × ℝ)) (p : Piece) : Multiset ℝ :=
  ↑((v.filter fun x => decide (x.1 ∈ (interiorArc p).carrier)).map Prod.snd)

def closedLast (v : List (Circle × ℝ)) (p : Piece) : Multiset ℝ :=
  ↑((v.filter fun x => decide (∃ y ∈ Set.Icc p.1 (right p), (y : Circle) = x.1)).map Prod.snd)

/-- A kind (a) strip traced through the finite list of vertices.
Interactions at the end are excluded by the strip cuts in Charge. -/
def IntervalTrace (u : Dense.Run ι) (i : ι) (v : Multiset ℝ) : Prop :=
  ∃ (r : Charge.Run) (P : Charge.Strip r) (w : ℕ → Multiset ℝ) (n : ℕ),
    mass (w 0) = u.V i ∧ P.source n = u.S i ∧ P.Trace w n ∧ w n = v

theorem IntervalTrace.bound {i : ι} {v : Multiset ℝ} (h : IntervalTrace u i v) :
    mass v ≤ u.M i := by
  obtain ⟨r, P, w, n, hv, hs, ht, rfl⟩ := h
  simpa only [hv, hs, Dense.Run.M] using (ht.bounds (Nat.zero_le n) le_rfl).2

structure Terminal (u : Dense.Run ι) (J : Finset α) (p : α → Piece) where
  fronts : List (Circle × ℝ)
  clear : ∀ j ∈ J, ∀ x ∈ fronts, x.1 ≠ ((p j).1 : Circle) ∧ x.1 ≠ (right (p j) : Circle)
  tag : α → ι
  separate : ∀ t ⊆ J, u.disjoint (t.image tag)
  ends : ι → Arc
  same : ∀ j ∈ J, (ends (tag j)).carrier = (interiorArc (p j)).carrier
  size : ∀ j ∈ J, u.d (tag j) = (interiorArc (p j)).length
  trace : ∀ j ∈ J, IntervalTrace u (tag j) (closedLast fronts (p j))

namespace Terminal

variable (g : Terminal u J p)

def strength (j : α) := mass (last g.fronts (p j))

theorem nonneg (j : α) : 0 ≤ g.strength j := mass_nonneg _

theorem last_eq {j : α} (hj : j ∈ J) :
    last g.fronts (p j) = closedLast g.fronts (p j) := by
  have eq (x : Circle × ℝ) (hx : x ∈ g.fronts) :
      decide (x.1 ∈ (interiorArc (p j)).carrier) =
        decide (∃ y ∈ Set.Icc (p j).1 (right (p j)), (y : Circle) = x.1) := by
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨y, Set.Ioo_subset_Icc_self hy, he⟩
    · rintro ⟨y, ⟨hl, hr⟩, he⟩
      obtain ⟨lo, hi⟩ := g.clear j hj x hx
      rcases hl.eq_or_lt with h | h
      · exact (lo (by rw [h, he])).elim
      rcases hr.eq_or_lt with k | k
      · exact (hi (by rw [← k, he])).elim
      exact ⟨y, ⟨h, k⟩, he⟩
  rw [last, closedLast, List.filter_congr eq]

theorem bound {j : α} (hj : j ∈ J) : g.strength j ≤ u.M (g.tag j) := by
  rw [strength, g.last_eq hj]
  exact (g.trace j hj).bound

theorem occupied {j : α} (h : 0 < g.strength j) : (interiorArc (p j)).carrier.Nonempty := by
  by_contra hempty
  simp [strength, last, Set.not_nonempty_iff_eq_empty.mp hempty, mass] at h

/-- Passing the row tests makes the *competitors* eligible, even if the
original family was not. A positive terminal mass prevents repeated
empty cells from causing a multiplicity in the image sum. -/
theorem budget (apart : (J : Set α).Pairwise fun i j => Apart (p i) (p j))
    (width : ∀ j ∈ J, u.Cstar * u.B * (interiorArc (p j)).length ≤ b * D j) :
    RowBudget J D g.strength b (Real.sqrt u.ε) u.W := by
  intro t ht test
  have inj : Set.InjOn g.tag (t : Set α) := by
    intro i hi j hj he
    by_contra hne
    obtain ⟨x, hx⟩ := g.occupied ((Real.sqrt_pos_of_pos u.he).trans_le (test i hi).2)
    apply Set.disjoint_left.mp (arcs_disjoint apart (ht hi) (ht hj) hne) hx
    change x ∈ (interiorArc (p j)).carrier
    rwa [← g.same j (ht hj), ← he, g.same i (ht hi)]
  have eligible : u.Eligible (t.image g.tag) := by
    refine ⟨g.separate t ht, ?_⟩
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    rw [g.size j (ht hj)]
    have hv := g.bound (ht hj)
    exact ⟨(width j (ht hj)).trans ((test j hj).1.trans hv), (test j hj).2.trans hv⟩
  refine le_trans ?_ eligible.cubes
  rw [sum_image inj]
  exact sum_le_sum fun j hj => pow_le_pow_left₀ (g.nonneg j) (g.bound (ht hj)) _

end Terminal

/-- ShortLink uses true for w and false for z. -/
def wave (s : ShortLink.Sounds) (f : Bool) := if f then s.w else s.z

theorem component (s : ShortLink.Sounds) (f : Bool) (b : ℝ) :
    concentration (Sampling.Part.variation.mass (wave s f)) b ≤ s.waves.clusters b := by
  cases f
  · exact le_add_of_nonneg_left (concentration_bounds s.waves.w b).1
  · exact le_add_of_nonneg_right (concentration_bounds s.waves.z b).1

/-- One sampling mesh, including the resolved acoustic packets on it.
The mesh error refers to the sampled *signed* measures. -/
structure Sample (ε : ℝ) where
  sampled : ShortLink.Sounds
  exact : ShortLink.Sounds
  control : WaveMass
  coeff : ℝ
  positive : 0 ≤ coeff
  mesh : Sampling.Mesh Circle
  comparison : ∀ f, mesh.Sample (wave sampled f) (wave exact f) control coeff ε
  packets : ∀ f, Packets (wave sampled f) mesh.nodes

namespace Sample

variable {F : RiemannSolver} {v : Profile} {n : ℕ} {d : PrefixLink.History}

/-- The comparison and the packets are obtained from the same physical
sampling plan used to launch the run. -/
def ofPlan (plan : Sampling.Plan F v) (fans : plan.Fans n d) : Sample (plan.η n) where
  sampled := ⟨(plan.sampled n).acoustic.μw, (plan.sampled n).acoustic.μz⟩
  exact := ⟨plan.exact.acoustic.μw, plan.exact.acoustic.μz⟩
  control := plan.W
  coeff := plan.coeff
  positive := plan.nonneg
  mesh := (plan.grid n).mesh
  comparison := by
    intro f
    cases f
    · exact (plan.signed n).z
    · exact (plan.signed n).w
  packets := by
    intro f
    cases f
    · exact ⟨fans.z, fans.zsplit⟩
    · exact ⟨fans.w, fans.wsplit⟩

theorem ofPlan_exact (plan : Sampling.Plan F v) (fans : plan.Fans n d) :
    (ofPlan plan fans).exact.waves = (F.measurements v).1 := by
  rw [plan.exact.measurements_eq]
  rfl

variable {ε : ℝ} (s : Sample ε)

def cost := s.exact.restartCoeff s.control s.coeff * ε

theorem restart (he : 0 ≤ ε) (hs : ε ≤ 1) (B : ℝ) :
    s.sampled.waves.clusters (2 * B) ≤ s.exact.waves.clusters B + s.cost := by
  have h : ShortLink.Sampled s.sampled s.exact s.control s.coeff ε :=
    ⟨s.mesh, s.comparison true, s.comparison false⟩
  exact h.clusters s.positive he hs B

/-- With a fixed sampling plan both scalar allowances become arbitrarily
small, uniformly in the choice of resolution of the fans. -/
theorem eventually_fine (plan : Sampling.Plan F v) {cut e : ℝ} (hc : 0 < cut) (he : 0 < e) :
    ∀ᶠ k in atTop, Real.sqrt (plan.η k) ≤ cut ∧
      ∀ (hist : PrefixLink.History) (fans : plan.Fans k hist), (ofPlan plan fans).cost ≤ e := by
  let ν : ShortLink.Sounds := ⟨plan.exact.acoustic.μw, plan.exact.acoustic.μz⟩
  have hcut : Tendsto (fun k => Real.sqrt (plan.η k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp plan.vanish
  have herr : Tendsto (fun k => ν.restartCoeff plan.W plan.coeff * plan.η k) atTop (𝓝 0) := by
    simpa using plan.vanish.const_mul (ν.restartCoeff plan.W plan.coeff)
  filter_upwards [hcut.eventually (eventually_le_nhds hc),
    herr.eventually (eventually_le_nhds he)] with k hk h
  exact ⟨hk, fun _ _ => h⟩

end Sample

/-- Geometry used only for the supremum defining W. For each disjoint
eligible family, read the initial fronts on the large-initial part in
the strip's own family. -/
structure Sections (u : Dense.Run ι) (s : Sample u.ε) (I : Finset ι) where
  f : Bool
  cut : ι → Piece
  apart : (I : Set ι).Pairwise fun i j => Apart (cut i) (cut j)
  initial : Initial (s.packets f) I cut
  width : ∀ i ∈ I, (interiorArc (cut i)).length ≤ u.D i
  read : ∀ i ∈ I, u.V i = initial.strength i

variable {s : Sample u.ε}

theorem Sections.bound {I : Finset ι} (g : Sections u s (u.initial I)) (hi : u.Eligible I) :
    ∑ i ∈ u.initial I, u.M i ^ 3 ≤ 432 * s.sampled.waves.clusters (2 * u.B) := by
  have test (i : ι) (hj : i ∈ u.initial I) :
      6 * u.B * u.D i ≤ g.initial.strength i ∧ 0 ≤ g.initial.strength i := by
    refine ⟨?_, g.initial.nonneg i⟩
    rw [← g.read i hj]
    obtain ⟨hm, hv⟩ := mem_filter.mp hj
    linarith only [hv, hi.width hm]
  have budget := g.initial.budget (D := u.D) (B := u.B) (b := 6 * u.B) g.apart
    (fun i hj => mul_le_mul_of_nonneg_left (g.width i hj) (mul_nonneg (by norm_num) u.hB.le))
    _ (Subset.refl _) test
  have cap := budget.trans
    (mul_le_mul_of_nonneg_left (component s.sampled g.f _) (by norm_num))
  calc
    _ ≤ ∑ i ∈ u.initial I, (2 * g.initial.strength i) ^ 3 := by
      refine sum_le_sum fun i hj => pow_le_pow_left₀ (hi.pos (mem_filter.mp hj).1).le ?_ _
      rw [← g.read i hj]
      exact (mem_filter.mp hj).2
    _ ≤ _ := by
      simp only [mul_pow, ← mul_sum]
      linarith only [cap]

/-- Lemma 4.4 using the same node calculation and the unrestricted
source estimate. Only here do we start from an eligible family. -/
theorem dense (w : Windows ℓ u)
    (sections : ∀ I, u.Eligible I → Nonempty (Sections u s (u.initial I))) :
    u.W ≤ 864 * s.sampled.waves.clusters (2 * u.B) := by
  have sup : u.W ≤ 432 * s.sampled.waves.clusters (2 * u.B) +
      16 * u.C ^ 6 * u.κ ^ 3 * u.W := by
    refine csSup_le ⟨0, u.zero_mem⟩ ?_
    rintro _ ⟨I, hi, rfl⟩
    obtain ⟨g⟩ := sections I hi
    rw [← u.partition I]
    refine add_le_add (g.bound hi) ?_
    have source := w.source hi.1 (u.sources I) (filter_subset _ _)
      (fun _ hj => (hi.source_tests hj).2)
    calc
      _ ≤ ∑ i ∈ u.sources I, (2 * u.S i) ^ 3 :=
        sum_le_sum fun i hj =>
          pow_le_pow_left₀ (hi.pos (mem_filter.mp hj).1).le (hi.source_tests hj).1 _
      _ ≤ _ := by
        simp only [mul_pow, ← mul_sum]
        linarith only [source]
  linarith only [sup, mul_le_mul_of_nonneg_right u.absorb u.nonneg]

/-- A run supplies the two physical cuts, common to the two sound
families, and the short labels of the composite family. All widths are
local here. The comparison to the long maximum comes later. -/
structure Run (J : Finset α) where
  ι : Type*
  ℓ : Type*
  u : Dense.Run ι
  windows : Windows ℓ u
  sample : Sample u.ε
  sections : ∀ I, u.Eligible I → Nonempty (Sections u sample (u.initial I))
  labels : Labels u J
  start : α → Piece
  finish : α → Piece
  apart₀ : (J : Set α).Pairwise fun i j => Apart (start i) (start j)
  apart₁ : (J : Set α).Pairwise fun i j => Apart (finish i) (finish j)
  width₀ : ∀ j ∈ J, (interiorArc (start j)).length ≤ labels.width j
  width₁ : ∀ j ∈ J, (interiorArc (finish j)).length ≤ labels.width j
  first : ∀ f, Initial (sample.packets f) J start
  final : Bool → Terminal u J finish

variable {G A cut e E : ℝ}

namespace Run

variable (r : Run J)

/-- The five entries come from interaction charges and the actual
initial and terminal rosters. The error cutoff is the square root
of the short run's own mesh. -/
def step (A : ℝ) : Step α where
  a := A ^ 2
  src := r.labels.src
  V side f := if side then (r.final f).strength else (r.first f).strength
  cutoff := Real.sqrt r.u.ε
  W := r.u.W
  sample := r.sample.sampled.waves.clusters (2 * r.u.B)
  conc := r.sample.exact.waves.clusters r.u.B

theorem initial (h : Scale r.u c κ) (hw : ∀ j ∈ J, r.labels.width j ≤ D j) (f : Bool) :
    RowBudget J D (r.first f).strength c.Bstar 0
      (c.C * r.sample.sampled.waves.clusters (2 * r.u.B)) := by
  have raw := (r.first f).budget (D := D) (b := c.Bstar) (B := r.u.B) r.apart₀
    (fun j hj => mul_le_mul h.initial ((r.width₀ j hj).trans (hw j hj))
      measureReal_nonneg c.density)
  exact raw.mono (fun _ _ => le_rfl) le_rfl
    (mul_le_mul (by linarith only [h.dense]) (component _ _ _) (concentration_bounds _ _).1 c.step)

theorem terminal (h : Scale r.u c κ) (hw : ∀ j ∈ J, r.labels.width j ≤ D j) (f : Bool) :
    RowBudget J D (r.final f).strength c.Bstar (Real.sqrt r.u.ε) r.u.W :=
  (r.final f).budget r.apart₁ fun j hj =>
    mul_le_mul h.density ((r.width₁ j hj).trans (hw j hj)) measureReal_nonneg c.density

/-- Fill every field of the interface used by LongSources.Rows.ofSteps.
Only the exact peak comparison and the scalar mesh allowances remain. -/
theorem estimates (h : Scale r.u c κ) (hw : ∀ j ∈ J, r.labels.width j ≤ D j)
    (small : A ^ 2 ≤ 4 * κ) (mesh : Real.sqrt r.u.ε ≤ cut) (cost : r.sample.cost ≤ e)
    (peak : r.sample.exact.waves.clusters r.u.B ≤ G) :
    (r.step A).Estimates J D c.Bstar κ c.C G cut e where
  weight := sq_nonneg _
  small := small
  mesh := mesh
  src_nonneg := r.labels.nonneg r.windows
  V_nonneg := by
    intro side f j _
    cases side
    · exact (r.first f).nonneg j
    · exact (r.final f).nonneg j
  source := r.labels.budget r.windows h hw
  terminal := r.terminal h hw
  initial := r.initial h hw
  dense := (LongBudget.dense r.windows r.sections).trans
    (mul_le_mul_of_nonneg_right h.dense (r.sample.sampled.waves.bound _).1)
  restart := (r.sample.restart r.u.he.le r.u.he' r.u.B).trans (add_le_add le_rfl cost)
  peak := peak

/-- The weighted budget for each of none, (initial, f) and (terminal, f).
The common cutoff is allowed to exceed all the local square roots. -/
theorem row (h : Scale r.u c κ) (hw : ∀ j ∈ J, r.labels.width j ≤ D j)
    (small : A ^ 2 ≤ 4 * κ) (absorb : 4 * κ ≤ 1)
    (mesh : Real.sqrt r.u.ε ≤ cut) (cost : r.sample.cost ≤ e)
    (peak : r.sample.exact.waves.clusters r.u.B ≤ G) (k : Option (Bool × Bool)) :
    RowBudget J D ((r.step A).entry k) (max c.C 4 * c.Bstar * κ) cut
      (max c.C 64 * c.C * κ ^ 3 * (G + e)) :=
  (r.estimates h hw small mesh cost peak).entry_budget
    (fun j hj => (r.u.width_nonneg _).trans (hw j hj)) c.density c.step
    (h.kappa ▸ r.u.hk) absorb ((Real.sqrt_nonneg _).trans mesh) k

end Run

/-- Compare against the exact waves at a common set of good times.
Rational windows give a single full-measure set before the target
time or the chain is chosen. -/
def Ordinary (W : ℝ → Waves) (B : ℝ) (domain : Set ℝ) (t : ℝ) : Prop :=
  ∀ l r : ℚ, t ∈ window domain l r →
    clusterSize W B t ≤ peak (clusterSize W B) (window domain l r)

variable {W : ℝ → Waves} {domain : Set ℝ} {m t x y : ℝ}

theorem ae_ordinary (B : ℝ) (hm : 0 ≤ m)
    (cap : ∀ᵐ t : ℝ, t ∈ domain → (W t).total ≤ m) :
    ∀ᵐ t : ℝ, Ordinary W B domain t := by
  apply ae_all_iff.mpr
  intro l
  apply ae_all_iff.mpr
  intro r
  apply (peak_spec (m := m ^ 3) (by positivity) ?_).upper
  filter_upwards [cap] with t ht
  exact fun hi => ((W t).bound B).2.trans (pow_le_pow_left₀
    (add_nonneg measureReal_nonneg measureReal_nonneg) (ht hi.1) _)

theorem Ordinary.le (ht : Ordinary W B domain t) (mem : t ∈ domain)
    (time : t ∈ Set.Ioo x y) (hG : IsPeak (clusterSize W B) (window domain x y) G) :
    (W t).clusters B ≤ G := by
  obtain ⟨l, hxl, hlt⟩ := exists_rat_btwn time.1
  obtain ⟨r, htr, hry⟩ := exists_rat_btwn time.2
  refine (ht l r ⟨mem, hlt.le, htr.le⟩).trans ?_
  apply csInf_le
  · exact ⟨0, fun _ hb => hb.1⟩
  · refine ⟨hG.nonneg, ?_⟩
    filter_upwards [hG.upper] with z hz
    exact fun h => hz ⟨h.1, hxl.le.trans h.2.1, h.2.2.trans hry.le⟩

/-- Accuracy can be fixed before taking the finite sequence of samples.
Use the same tolerance for the square roots and the restart errors. -/
structure Accuracy (c : Constants) (J : Finset α) (κ E : ℝ) where
  cut : ℝ
  e : ℝ
  mesh : 0 ≤ cut
  restart : 0 ≤ e
  fine : c.loss J κ cut e ≤ E

theorem accuracy (c : Constants) (J : Finset α) (κ : ℝ) (hE : 0 < E) :
    ∃ δ > 0, ∀ t ⊆ J, c.loss t κ δ δ ≤ E := by
  have go : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨δ, hp, h⟩ := (pos.and (c.eventually_loss J κ hE go go)).exists
  exact ⟨δ, hp, h (le_of_lt hp)⟩

theorem Accuracy.exists_pos (c : Constants) (J : Finset α) (κ : ℝ) (hE : 0 < E) :
    ∃ a : Accuracy c J κ E, 0 < a.cut ∧ 0 < a.e := by
  obtain ⟨δ, hp, hδ⟩ := accuracy c J κ hE
  exact ⟨⟨δ, δ, hp.le, hp.le, hδ _ (Subset.refl _)⟩, hp, hp⟩

variable {N : ℕ} {S : α → ℝ}

/-- The direct constructor works with arbitrary labels, including the
arcs of a backward family, retained middle blocks and terminal cell indices.
The source identity is just the defining sum of the five entries per run. -/
def steps (r : Fin N → Run J) (acc : Accuracy c J κ E)
    (count : 5 * (N : ℝ) ≤ c.M) (width : ∀ j ∈ J, 0 ≤ D j)
    (source : ∀ j ∈ J, S j = ∑ i, ((r i).step A).mass j)
    (scale : ∀ i, Scale (r i).u c κ) (small : A ^ 2 ≤ 4 * κ)
    (hw : ∀ i, ∀ j ∈ J, (r i).labels.width j ≤ D j)
    (mesh : ∀ i, Real.sqrt (r i).u.ε ≤ acc.cut) (cost : ∀ i, (r i).sample.cost ≤ acc.e)
    (hp : ∀ i, (r i).sample.exact.waves.clusters (r i).u.B ≤ G) :
    Steps c J D S κ G E where
  N := N
  step i := (r i).step A
  cut := acc.cut
  e := acc.e
  count := count
  width := width
  source := source
  mesh := acc.mesh
  restart := acc.restart
  fine := acc.fine
  estimates i := (r i).estimates (scale i) (hw i) small (mesh i) (cost i) (hp i)

/-- Matching the four per-run quantities in Composite.Runs. The maximum
is taken over the closed short cell, including the omitted restart trace. -/
structure Reads (r : Run J) (R : α → Composite.Runs) (i : ℕ) : Prop where
  width : ∀ j ∈ J, r.labels.width j ≤ (R j).peak i
  source : ∀ j ∈ J, (R j).S i = r.labels.src j
  initial : ∀ j ∈ J, (R j).V₀ i = ∑ f, (r.first f).strength j
  terminal : ∀ j ∈ J, (R j).V₁ i = ∑ f, (r.final f).strength j

universe uStrip uContact

/-- A chain with the actual short and composite widths. Only the strip
identifications, continuity and geometry enter, with no row estimates. -/
structure Chain (J : Finset α) (R : α → Composite.Runs) (N : ℕ) where
  run : Fin N → Run.{_, uStrip, uContact} J
  length : ∀ j ∈ J, (R j).M = N
  continuous : ∀ j ∈ J, ∀ i < (R j).M, ContinuousOn ((R j).D i) ((R j).cell i)
  read : ∀ i, Reads (run i) R i.val

namespace Chain

variable {R : α → Composite.Runs} (z : Chain J R N)

theorem width (hd : ∀ j ∈ J, (R j).star ≤ D j) (i : Fin N) (j : α) (hj : j ∈ J) :
    (z.run i).labels.width j ≤ D j := by
  have hi : i.val < (R j).M := by rw [z.length j hj]; exact i.isLt
  exact ((z.read i).width j hj).trans
    (((R j).peak_le (z.continuous j hj) hi).trans (hd j hj))

include z in
theorem nonneg (hd : ∀ j ∈ J, (R j).star ≤ D j) (j : α) (hj : j ∈ J) : 0 ≤ D j := by
  have hn := (R j).pos
  rw [z.length j hj] at hn
  let i : Fin N := ⟨0, hn⟩
  exact ((z.run i).u.width_nonneg _).trans (z.width hd i j hj)

theorem source (A : ℝ) (j : α) (hj : j ∈ J) :
    (R j).sbar A = ∑ i, ((z.run i).step A).mass j := by
  rw [Composite.Runs.sbar, z.length j hj, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [Composite.Runs.charge, (z.read i).source j hj, (z.read i).initial j hj,
    (z.read i).terminal j hj]
  rfl

/-- Assemble the exact interface of CompressionLink, allowing ambient
functions D and S with arbitrary values off the family. -/
def toSteps (acc : Accuracy c J κ E) (count : 5 * (N : ℝ) ≤ c.M)
    (hd : ∀ j ∈ J, (R j).star ≤ D j) (hs : ∀ j ∈ J, S j = (R j).sbar A)
    (scale : ∀ i, Scale (z.run i).u c κ) (small : A ^ 2 ≤ 4 * κ)
    (mesh : ∀ i, Real.sqrt (z.run i).u.ε ≤ acc.cut)
    (cost : ∀ i, (z.run i).sample.cost ≤ acc.e)
    (hp : ∀ i, (z.run i).sample.exact.waves.clusters (z.run i).u.B ≤ G) :
    Steps c J D S κ G E :=
  steps z.run acc count (z.nonneg hd) (fun j hj => (hs j hj).trans (z.source A j hj))
    scale small (z.width hd) mesh cost hp

/-- Use exact samples at ordinary starts in the *same* time window.
The cap on total variation is linear. Neither a peak nor a restart
comparison for the individual runs is a premise. -/
def atPeak (acc : Accuracy c J κ E) (count : 5 * (N : ℝ) ≤ c.M)
    (hd : ∀ j ∈ J, (R j).star ≤ D j) (hs : ∀ j ∈ J, S j = (R j).sbar A)
    (scale : ∀ i, Scale (z.run i).u c κ) (small : A ^ 2 ≤ 4 * κ)
    (mesh : ∀ i, Real.sqrt (z.run i).u.ε ≤ acc.cut)
    (cost : ∀ i, (z.run i).sample.cost ≤ acc.e)
    (hm : 0 ≤ m) (cap : ∀ᵐ t : ℝ, t ∈ domain → (W t).total ≤ m)
    (start : Fin N → ℝ) (times : ∀ i, start i ∈ domain ∩ Set.Ioo x y)
    (ordinary : ∀ i, Ordinary W B domain (start i))
    (same : ∀ i, (z.run i).sample.exact.waves = W (start i))
    (threshold : ∀ i, (z.run i).u.B = B) :
    Steps c J D S κ (peak (clusterSize W B) (window domain x y)) E := by
  refine z.toSteps acc count hd hs scale small mesh cost ?_
  intro i
  rw [threshold i, same i]
  apply (ordinary i).le (times i).1 (times i).2
  apply peak_spec (m := m ^ 3) (by positivity)
  filter_upwards [cap] with t ht
  exact fun hi => ((W t).bound B).2.trans (pow_le_pow_left₀
    (add_nonneg measureReal_nonneg measureReal_nonneg) (ht hi.1) _)

end Chain

end LongBudget
end PeriodicEuler
end
end
