-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Dense
public import PeriodicEuler.Charge

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace PeriodicEuler
namespace SourceSplit

open UnitInteractions

set_option autoImplicit false

/-! Lemma 4.3 (Sources). Use a finite prefix of one period. The chosen
source family determines the cuts in Charge, while the incoming sound
family at a contact can be either one. The index of a passage is local
to a strip, but its range and the contact peak are common to all strips. -/

variable {ι ℓ α : Type*}

/-- The two interior families and the two ends, followed by sound pairs. -/
abbrev Kind := Bool ⊕ Bool
abbrev Row (ℓ : Type*) := ((ℓ × ℕ) × Kind) ⊕ ℕ

/-- The second incoming front is y for a same-family pair and z for an
opposite-family pair. Contact events have zero product and need no
point competitor for the sound-pair part. -/
def product (e : Event) := e.X₂ + e.X₃

def large (e : Event) :=
  if product e = 0 then 0 else max |e.x| (max |e.y| |e.z|)

theorem product_nonneg (e : Event) : 0 ≤ product e :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem large_nonneg (e : Event) : 0 ≤ large e := by
  unfold large
  split
  · exact le_rfl
  · exact (abs_nonneg _).trans (le_max_left _ _)

theorem cost_le (e : Event) :
    Charge.interactionCost e ≤ 2 * (|e.k * e.x| + product e * large e) := by
  let m := max |e.x| (max |e.y| |e.z|)
  have hx : |e.x| ≤ m := le_max_left _ _
  have hy : |e.y| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hz : |e.z| ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have he : product e * large e = product e * m := by
    by_cases h : product e = 0
    · simp [h]
    · rw [large, ite_eq_right h]
  rw [he]
  unfold Charge.interactionCost product Event.X₂ Event.X₃
  linarith only [abs_nonneg (e.k * e.x),
    mul_le_mul_of_nonneg_left (add_le_add hx hy) (abs_nonneg (e.x * e.y)),
    mul_le_mul_of_nonneg_left (add_le_add hx hz) (abs_nonneg (e.x * e.z))]

/-- Finite physical data. A missing passage has an empty open interval
and no marked ends. Use n as the end index when no contact interaction
occurs there. A zero-width passage may still have one marked end. -/
structure Window (ι ℓ : Type*) where
  n : ℕ
  event : ℕ → Event
  sound : ℕ → Multiset ℝ
  r : Charge.Run
  P : ι → Charge.Strip r
  contacts : Finset ℓ
  k : ℕ → ℓ → ℝ
  contact : ℕ → Option ℓ
  family : ℕ → Bool
  count : ℕ
  lo : ℓ × ℕ → ι → ℝ
  hi : ℓ × ℕ → ι → ℝ
  tip : ℓ × ℕ → Bool → ι → ℕ
  interval : ℓ × ℕ → Bool → ι → ι
  point : ℕ → ι
  bigger : ℕ → ι
  A : ℝ
  K : ℝ
  c : ℝ
  H : ℝ

namespace Window

variable (w : Window ι ℓ) (u : Dense.Run ι) (J : Finset ι)

def passages := w.contacts ×ˢ range w.count

def rows : Finset (Row ℓ) :=
  (w.passages ×ˢ (univ : Finset Kind)).disjSum (range w.n)

def peak (l : ℓ) := (range (w.n + 1)).sup' ⟨0, mem_range.mpr (Nat.succ_pos w.n)⟩
  (fun x => |w.k x l|)

def weight : Row ℓ → ℝ
  | .inl (p, _) => w.peak p.1
  | .inr x => product (w.event x)

def hits (l : ℓ) := (range w.n).filter fun x => w.contact x = some l

def inside (p : ℓ × ℕ) (j : ι) (x : ℕ) : Prop :=
  w.lo p j < w.r.time x ∧ w.r.time x < w.hi p j

def length (p : ℓ × ℕ) (j : ι) := max (w.hi p j - w.lo p j) 0

/-- At zero net change zero is an admissible share. Interior entries
count the full arriving mass, even when the charge vanishes. -/
def ω (x : ℕ) (j : ι) := (w.P j).weight x 0

def piece (p : ℓ × ℕ) (b : Kind) (j : ι) (x : ℕ) : ℝ :=
  if x ∈ w.hits p.1 then
    match b with
    | .inl f => if w.inside p j x ∧ w.family x = f then |(w.event x).x| else 0
    | .inr s => if w.tip p s j = x then w.ω x j * |(w.event x).x| else 0
  else 0

def raw : Row ℓ → ι → ℝ
  | .inl (p, b), j => ∑ x ∈ range w.n, w.piece p b j x
  | .inr x, j => w.ω x j * large (w.event x)

/-- The endpoint and pair tests precede multiplication by the share. -/
def keep : Row ℓ → ι → Prop
  | .inl (p, .inl f), j =>
    u.Cstar * u.B * w.length p j ≤ w.raw (.inl (p, .inl f)) j ∧
      Real.sqrt u.ε ≤ w.raw (.inl (p, .inl f)) j
  | .inl (p, .inr s), j => Real.sqrt u.ε ≤ |(w.event (w.tip p s j)).x|
  | .inr x, _ => Real.sqrt u.ε ≤ large (w.event x)

def entry (g : Row ℓ) (j : ι) := if w.keep u g j then w.raw g j else 0

/-- Local event hypotheses of Lemmas 2.4 and 3.2 and the identifications
with the finite run. In particular there is no premise on a sum of weights. -/
structure Accounting : Prop where
  tracking : Prefix w.A w.c w.event w.sound w.n
  cross : Crossings w.A w.K w.c (totals w.event w.n)
  hK : 0 ≤ w.K
  hc : 1 ≤ w.c
  small : 32 * w.c ^ 2 * (w.A + w.K) ≤ 1
  initial : ∑ l ∈ w.contacts, |w.k 0 l| ≤ w.K
  change : ∀ x < w.n, ∑ l ∈ w.contacts, |w.k (x + 1) l - w.k x l| ≤ (w.event x).M
  matchesEvent : ∀ x < w.n, (w.r.vertex x).Matches (w.event x)
  source : ∀ j ∈ J, u.S j = (w.P j).source w.n
  cuts : ∀ x < w.n, Charge.Strip.DisjointAt J w.P x

/-- Incidence and length of the passages. At a contact every nonempty
cut must be accounted for by an open passage or a marked end. This does
not constrain births from two sounds, since the incoming k then vanishes. -/
structure Placement : Prop where
  incoming : ∀ l ∈ w.contacts, ∀ x ∈ w.hits l, w.k x l = (w.event x).k
  locate : ∀ j ∈ J, ∀ x < w.n, (w.P j).cut x ≠ ∅ → (w.event x).k ≠ 0 →
    ∃ p ∈ w.passages, x ∈ w.hits p.1 ∧ (w.inside p j x ∨ ∃ s, w.tip p s j = x)
  duration : ∀ p ∈ w.passages, ∀ j ∈ J, w.length p j ≤ w.H * u.D j

/-- Quantitative choices. H controls the duration of a passage in units
of D. The first numerical comparison accounts for four rows per passage
and the unit-time product bounds. -/
structure Constants : Prop where
  hH : 0 ≤ w.H
  budget : 4 * (w.count : ℝ) * (w.K + 64 * w.c ^ 2 * w.A ^ 3) +
    32 * w.c * w.A ^ 2 ≤ u.C * u.κ
  solver : 4 * w.c ≤ u.C
  trigger : 8 * w.c * u.C * w.H ≤ u.C₁
  mesh : 16 * w.c * u.C * u.κ ≤ 1

variable {w u J}

theorem Accounting.A_bounds (a : w.Accounting u J) : 0 ≤ w.A ∧ w.A ≤ 1 := by
  have hA := (mass_nonneg _).trans (a.tracking.size 0 (Nat.zero_le _))
  have h₁ : 1 ≤ w.c ^ 2 := one_le_pow₀ a.hc
  have h₂ := mul_le_mul_of_nonneg_right h₁ (add_nonneg hA a.hK)
  exact ⟨hA, by linarith only [a.small, h₂, a.hK]⟩

/-- The bounds at the start of Section 4 suffice for all the numerical
comparisons. The choices of C and C₁ depend only on the unit constant,
passage count and duration constant. The mesh comparison already
follows from the absorption condition of Dense.Scale. -/
theorem Constants.of_scale (a : w.Accounting u J) {A₀ K₀ : ℝ}
    (hK : 0 ≤ K₀) (hk : u.κ = K₀ + A₀ ^ 2)
    (sound : w.A ≤ 2 * A₀) (contact : w.K ≤ 2 * K₀ + A₀ ^ 2)
    (hH : 0 ≤ w.H)
    (hC : 4 * (w.count : ℝ) * (2 + 256 * w.c ^ 2) + 128 * w.c ≤ u.C)
    (h₁ : 8 * w.c * u.C * w.H ≤ u.C₁) : w.Constants u := by
  have hc := zero_le_one.trans a.hc
  have scale : 128 * w.c ≤ u.C :=
    (le_add_of_nonneg_left (by positivity)).trans hC
  refine ⟨hH, ?_, by linarith only [scale, hc], h₁, ?_⟩
  · have sq : w.A ^ 2 ≤ 4 * u.κ := by
      linarith only [pow_le_pow_left₀ a.A_bounds.1 sound 2, hk, hK]
    have cube : w.A ^ 3 ≤ 4 * u.κ := by
      rw [pow_succ]
      exact (mul_le_of_le_one_right (sq_nonneg _) a.A_bounds.2).trans sq
    have peak : w.K + 64 * w.c ^ 2 * w.A ^ 3 ≤ (2 + 256 * w.c ^ 2) * u.κ := by
      linarith only [contact, hk, sq_nonneg A₀, mul_le_mul_of_nonneg_left cube (sq_nonneg w.c)]
    have hp := mul_le_mul_of_nonneg_left peak (by positivity : 0 ≤ 4 * (w.count : ℝ))
    linarith only [hp, mul_le_mul_of_nonneg_left sq hc, mul_le_mul_of_nonneg_right hC u.hk]
  · have hk' : u.C ^ 2 * u.κ ≤ 1 := by
      apply le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) zero_le_one
      linarith only [u.absorb]
    have hs := mul_le_mul_of_nonneg_right (by linarith only [scale, hc] : 16 * w.c ≤ u.C)
      (mul_nonneg u.hC u.hk)
    linarith only [hs, hk']

theorem peak_ge (w : Window ι ℓ) (l : ℓ) {x : ℕ} (hx : x ≤ w.n) :
    |w.k x l| ≤ w.peak l :=
  le_sup' (f := fun t => |w.k t l|) (mem_range.mpr (Nat.lt_succ_of_le hx))

theorem weight_nonneg (w : Window ι ℓ) (g : Row ℓ) : 0 ≤ w.weight g := by
  rcases g with ⟨⟨l, i⟩, b⟩ | x
  · exact (abs_nonneg _).trans (w.peak_ge l (Nat.zero_le _))
  · exact product_nonneg _

theorem weight_sum (a : w.Accounting u J) (c : w.Constants u) :
    ∑ g ∈ w.rows, w.weight g ≤ u.C * u.κ := by
  have est := unit_interactions a.tracking a.hK a.hc a.small a.cross
  have peaks : ∑ l ∈ w.contacts, w.peak l ≤ w.K + 64 * w.c ^ 2 * w.A ^ 3 :=
    est.contact_peaks w.contacts w.k a.initial a.change
  have pairs : ∑ x ∈ range w.n, product (w.event x) ≤ 32 * w.c * w.A ^ 2 := by
    simpa only [product, sum_add_distrib, totals] using est.soundProducts
  unfold rows
  rw [sum_disjSum]
  refine le_trans (add_le_add ?_ pairs) c.budget
  refine le_trans ?_ (mul_le_mul_of_nonneg_left peaks (by positivity :
    0 ≤ 4 * (w.count : ℝ)))
  have card : Fintype.card Kind = 4 := by simp [Kind, Fintype.card_sum]
  simp only [passages, sum_product, weight, sum_const, card_univ, card, card_range,
    nsmul_eq_mul, ← mul_sum, Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem omega_nonneg (w : Window ι ℓ) (x : ℕ) (j : ι) : 0 ≤ w.ω x j :=
  (w.P j).weight_nonneg le_rfl

theorem omega_sum (a : w.Accounting u J) {T : Finset ι} (hT : T ⊆ J)
    {x : ℕ} (hx : x < w.n) : ∑ j ∈ T, w.ω x j ≤ 1 := by
  exact (sum_le_sum_of_subset_of_nonneg hT (fun j _ _ => w.omega_nonneg x j)).trans
    (Charge.Strip.sum_weights_le (a.cuts x hx) (d := fun _ => 0) (by simp))

theorem omega_le (a : w.Accounting u J) {j : ι} (hj : j ∈ J)
    {x : ℕ} (hx : x < w.n) : w.ω x j ≤ 1 :=
  (single_le_sum (f := w.ω x) (fun i _ => w.omega_nonneg x i) hj).trans
    (omega_sum a Subset.rfl hx)

theorem piece_nonneg (w : Window ι ℓ) (p : ℓ × ℕ) (b : Kind) (j : ι) (x : ℕ) :
    0 ≤ w.piece p b j x := by
  unfold piece
  split
  · cases b <;> simp only <;> split
    · exact abs_nonneg _
    · exact le_rfl
    · exact mul_nonneg (w.omega_nonneg x j) (abs_nonneg _)
    · exact le_rfl
  · exact le_rfl

theorem raw_nonneg (w : Window ι ℓ) (g : Row ℓ) (j : ι) : 0 ≤ w.raw g j := by
  rcases g with ⟨p, b⟩ | x
  · exact sum_nonneg fun x _ => w.piece_nonneg p b j x
  · exact mul_nonneg (w.omega_nonneg x j) (large_nonneg _)

theorem entry_nonneg (w : Window ι ℓ) (u : Dense.Run ι) (g : Row ℓ) (j : ι) :
    0 ≤ w.entry u g j := by
  unfold entry
  split
  · exact w.raw_nonneg g j
  · exact le_rfl

theorem tip_eq (w : Window ι ℓ) (p : ℓ × ℕ) (s : Bool) (j : ι) :
    w.raw (.inl (p, .inr s)) j =
      if w.tip p s j ∈ w.hits p.1 then
        w.ω (w.tip p s j) j * |(w.event (w.tip p s j)).x| else 0 := by
  rw [raw]
  by_cases h : w.tip p s j ∈ w.hits p.1
  · rw [sum_eq_single_of_mem _ (mem_filter.mp h).1, ite_eq_left h]
    · simp [piece, h]
    · intro x _ hx
      simp [piece, Ne.symm hx]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : w.tip p s j = x
    · subst x
      simp [piece, h]
    · simp [piece, hx]

/-- At a given vertex the contact charge is paid by a single row.
A selected interior contributes the entire front. An end contributes
only its share, with no requirement of a unique strip at the vertex. -/
theorem contact_le (a : w.Accounting u J) (b : w.Placement u J)
    {j : ι} (hj : j ∈ J) {x : ℕ} (hx : x < w.n) :
    w.ω x j * |(w.event x).k * (w.event x).x| ≤
      ∑ g ∈ w.passages ×ˢ (univ : Finset Kind), w.peak g.1.1 * w.piece g.1 g.2 j x := by
  have hn : ∀ g ∈ w.passages ×ˢ (univ : Finset Kind),
      0 ≤ w.peak g.1.1 * w.piece g.1 g.2 j x :=
    fun g _ => mul_nonneg ((abs_nonneg _).trans (w.peak_ge _ (Nat.zero_le _)))
      (w.piece_nonneg _ _ _ _)
  by_cases hk : (w.event x).k = 0
  · rw [hk, zero_mul, abs_zero, mul_zero]
    exact sum_nonneg hn
  by_cases hcut : (w.P j).cut x = ∅
  · have he : (w.P j).q x = 0 := by
      rw [Charge.Strip.q, Charge.Vertex.charge_eq_sum _ _ ((w.P j).cut_subset x), hcut, sum_empty]
    have hw : w.ω x j = 0 := by simp [ω, Charge.Strip.weight, he]
    rw [hw, zero_mul]
    exact sum_nonneg hn
  obtain ⟨p, hp, hit, loc⟩ := b.locate j hj x hx hcut hk
  have peak : |(w.event x).k| ≤ w.peak p.1 := by
    rw [← b.incoming p.1 (mem_product.mp hp).1 x hit]
    exact w.peak_ge _ hx.le
  have choose : ∃ d : Kind, w.ω x j * |(w.event x).x| ≤ w.piece p d j x := by
    rcases loc with hi | ⟨s, hs⟩
    · refine ⟨.inl (w.family x), ?_⟩
      simpa [piece, hit, hi] using
        mul_le_mul_of_nonneg_right (omega_le a hj hx) (abs_nonneg (w.event x).x)
    · exact ⟨.inr s, by simp [piece, hit, hs]⟩
  obtain ⟨d, hd⟩ := choose
  rw [abs_mul, mul_left_comm]
  have hm : (p, d) ∈ w.passages ×ˢ (univ : Finset Kind) := mem_product.mpr ⟨hp, mem_univ d⟩
  refine le_trans ?_ (single_le_sum (f := fun g : (ℓ × ℕ) × Kind =>
    w.peak g.1.1 * w.piece g.1 g.2 j x) hn hm)
  exact mul_le_mul peak hd (mul_nonneg (w.omega_nonneg _ _) (abs_nonneg _))
    ((abs_nonneg _).trans peak)

theorem Accounting.size (a : w.Accounting u J) {x : ℕ} (hx : x < w.n) :
    |(w.event x).x| ≤ 1 ∧ |(w.event x).z| ≤ 1 := by
  have h := ((a.tracking.step x hx).account (a.tracking.size x hx.le)).1
  constructor <;> linarith only [h, a.A_bounds.2, abs_nonneg (w.event x).x,
    abs_nonneg (w.event x).y, abs_nonneg (w.event x).z]

/-- Equation (split), before applying any cutoff. The factor two
converts the sum of the incoming magnitudes to their maximum. -/
theorem split_raw (a : w.Accounting u J) (b : w.Placement u J)
    {j : ι} (hj : j ∈ J) :
    u.S j ≤ 2 * w.c * ∑ g ∈ w.rows, w.weight g * w.raw g j := by
  have hc := zero_le_one.trans a.hc
  rw [a.source j hj]
  refine ((w.P j).weighted_products a.matchesEvent a.tracking.solver hc
    (fun x hx => a.size hx) (d := fun _ => 0) (fun _ _ => le_rfl)).trans ?_
  let pay (x : ℕ) :=
    ∑ g ∈ w.passages ×ˢ (univ : Finset Kind), w.peak g.1.1 * w.piece g.1 g.2 j x
  have eq : (∑ g ∈ w.rows, w.weight g * w.raw g j) =
      ∑ x ∈ range w.n, (pay x + product (w.event x) * (w.ω x j * large (w.event x))) := by
    rw [rows, sum_disjSum, sum_add_distrib]
    unfold pay
    rw [sum_comm (s := range w.n) (t := w.passages ×ˢ (univ : Finset Kind))]
    simp only [weight, raw, mul_sum]
  rw [eq, mul_comm 2 w.c, mul_assoc, mul_sum _ _ (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ?_) hc
  calc
    _ ≤ w.ω x j * (2 * (|(w.event x).k * (w.event x).x| +
        product (w.event x) * large (w.event x))) :=
      mul_le_mul_of_nonneg_left (cost_le _) (w.omega_nonneg _ _)
    _ = 2 * (w.ω x j * |(w.event x).k * (w.event x).x| +
        product (w.event x) * (w.ω x j * large (w.event x))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (contact_le a b hj (mem_range.mp hx)) le_rfl) (by norm_num)

def allowance (w : Window ι ℓ) (u : Dense.Run ι) (j : ι) :=
  u.Cstar * u.B * (w.H * u.D j) + Real.sqrt u.ε

theorem mesh_le (c : w.Constants u) (j : ι) : Real.sqrt u.ε ≤ w.allowance u j :=
  le_add_of_nonneg_left (mul_nonneg (mul_nonneg u.hstar.le u.hB.le)
    (mul_nonneg c.hH (u.width_nonneg j)))

/-- Uniform bound for one discarded entry, independent of the row. -/
theorem drop_le (a : w.Accounting u J) (b : w.Placement u J) (c : w.Constants u)
    {j : ι} (hj : j ∈ J) {g : Row ℓ} (hg : g ∈ w.rows) :
    w.raw g j ≤ w.entry u g j + w.allowance u j := by
  rw [entry]
  split
  · exact le_add_of_nonneg_right ((Real.sqrt_nonneg _).trans (mesh_le c j))
  rename_i h
  rw [zero_add]
  rcases g with ⟨p, f | s⟩ | x
  · rw [keep, not_and_or] at h
    rcases h with hd | he
    · have hp := (mem_product.mp (inl_mem_disjSum.mp hg)).1
      exact (le_of_not_ge hd).trans ((mul_le_mul_of_nonneg_left (b.duration p hp j hj)
        (mul_nonneg u.hstar.le u.hB.le)).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    · exact (le_of_not_ge he).trans (mesh_le c j)
  · rw [keep] at h
    rw [tip_eq]
    refine le_trans ?_ (mesh_le c j)
    split
    · rename_i hit
      have hx := mem_range.mp (mem_filter.mp hit).1
      exact (mul_le_of_le_one_left (abs_nonneg _) (omega_le a hj hx)).trans (le_of_not_ge h)
    · exact Real.sqrt_nonneg _
  · rw [keep] at h
    have hx := mem_range.mp (inr_mem_disjSum.mp hg)
    exact (mul_le_of_le_one_left (large_nonneg _) (omega_le a hj hx)).trans
      ((le_of_not_ge h).trans (mesh_le c j))

/-- Add up all discarded terms using the same weight bound for every
strip. No factor depending on the number of vertices occurs. -/
theorem drop_total (a : w.Accounting u J) (b : w.Placement u J) (c : w.Constants u)
    {j : ι} (hj : j ∈ J) :
    (∑ g ∈ w.rows, w.weight g * w.raw g j) ≤
      (∑ g ∈ w.rows, w.weight g * w.entry u g j) + u.C * u.κ * w.allowance u j := by
  calc
    _ ≤ ∑ g ∈ w.rows, w.weight g * (w.entry u g j + w.allowance u j) :=
      sum_le_sum fun g hg => mul_le_mul_of_nonneg_left
        (drop_le a b c hj hg) (w.weight_nonneg g)
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (weight_sum a c)
        ((Real.sqrt_nonneg _).trans (mesh_le c j)))

theorem drop_half (c : w.Constants u) {j : ι}
    (hd : u.C₁ * u.κ * (u.Cstar * u.B) * u.D j ≤ u.S j)
    (he : Real.sqrt u.ε / 2 ≤ u.S j) :
    2 * w.c * (u.C * u.κ * w.allowance u j) ≤ u.S j / 2 := by
  have h₁ := mul_le_mul_of_nonneg_right c.trigger
    (mul_nonneg (mul_nonneg u.hk (mul_nonneg u.hstar.le u.hB.le)) (u.width_nonneg j))
  have h₂ := mul_le_mul_of_nonneg_right c.mesh (Real.sqrt_nonneg u.ε)
  unfold allowance
  linarith only [hd, he, h₁, h₂]

/-- The surviving weighted sum controls the original sources. -/
theorem split_kept (a : w.Accounting u J) (b : w.Placement u J) (c : w.Constants u)
    {j : ι} (hj : j ∈ J)
    (hd : u.C₁ * u.κ * (u.Cstar * u.B) * u.D j ≤ u.S j)
    (he : Real.sqrt u.ε / 2 ≤ u.S j) :
    u.S j ≤ u.C * ∑ g ∈ w.rows, w.weight g * w.entry u g j := by
  have hc := zero_le_one.trans a.hc
  have h := (split_raw a b hj).trans (mul_le_mul_of_nonneg_left (drop_total a b c hj)
    (mul_nonneg (by norm_num) hc))
  have hn : 0 ≤ ∑ g ∈ w.rows, w.weight g * w.entry u g j :=
    sum_nonneg fun g _ => mul_nonneg (w.weight_nonneg g) (w.entry_nonneg _ _ _)
  linarith only [h, drop_half c hd he, mul_le_mul_of_nonneg_right c.solver hn]

end Window

variable {u : Dense.Run ι} {J T : Finset ι}

/-- Case (b). At a vertex of the competing strip the untouched fronts
are the same on the two sides, except that the specified arrivals leave
through the contact. The charge run here is for the competitor's family. -/
def ExitTrace (u : Dense.Run ι) (i : ι) (n : ℕ) (out : ℕ → ℝ) : Prop :=
  ∃ (r : Charge.Run) (P : Charge.Strip r) (v : ℕ → Multiset ℝ),
    mass (v 0) = u.V i ∧ P.source n = u.S i ∧
    ∀ x < n, ∃ rest exit : Multiset ℝ, mass exit = out x ∧
      v x = (r.vertex x).inputs (P.cut x) + rest + exit ∧
      v (x + 1) = (r.vertex x).outputs (P.cut x) + rest

/-- Telescope V + R. In particular no bound on the total arriving
mass has to be supplied by the geometry. -/
theorem ExitTrace.bound {i : ι} {n : ℕ} {out : ℕ → ℝ} (h : ExitTrace u i n out) :
    ∑ x ∈ range n, out x ≤ u.M i := by
  obtain ⟨r, P, v, hV, hS, step⟩ := h
  have hs : ∀ x ∈ range n, mass (v (x + 1)) - mass (v x) + out x ≤ P.q x := by
    intro x hx
    obtain ⟨rest, exit, he, before, after⟩ := step x (mem_range.mp hx)
    rw [before, after, mass_add, mass_add, mass_add, he, Charge.Strip.q]
    linarith only [((r.vertex x).local_bounds (P.cut x)).2]
  have ht := sum_le_sum hs
  rw [sum_add_distrib, sum_range_sub (fun x => mass (v x)), hV, ← Charge.Strip.source, hS] at ht
  unfold Dense.Run.M
  linarith only [ht, mass_nonneg (v n)]

/-- Case (c). Just before vertex x the front is present in the competing
strip. The strip has zero end size, imposed separately below. -/
def PointTrace (u : Dense.Run ι) (i : ι) (n x : ℕ) (m : ℝ) : Prop :=
  ∃ (r : Charge.Run) (P : Charge.Strip r) (v : ℕ → Multiset ℝ),
    mass (v 0) = u.V i ∧ P.source n = u.S i ∧ P.Trace v n ∧
    ∃ β ∈ v x, |β| = m

theorem PointTrace.bound {i : ι} {n x : ℕ} {m : ℝ} (h : PointTrace u i n x m)
    (hx : x < n) : m ≤ u.M i := by
  obtain ⟨r, P, v, hV, hS, trace, β, hb, rfl⟩ := h
  have hv := (trace.bounds (Nat.zero_le x) hx.le).2
  rw [hV, hS] at hv
  refine le_trans ?_ hv
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hb
  rw [hs]
  simpa [mass] using (le_add_of_nonneg_right (a := |β|) (mass_nonneg s))

/-- Construct the two competing families from individually qualifying
labels. Several strips can share one owner. The bound on the sum over
an owner is checked before mapping the owners to strip labels. -/
theorem covered_of_owners {A : Finset α} {y : ι → ℝ} (owner : ι → α) (p : α → ι)
    (color : α → Bool) (inj : Set.InjOn p (A : Set α))
    (sep : ∀ f, u.disjoint ((A.filter fun a => color a = f).image p))
    (tests : ∀ a ∈ A, u.Cstar * u.B * u.d (p a) ≤ u.M (p a) ∧
      Real.sqrt u.ε ≤ u.M (p a))
    (hy : ∀ j ∈ T, 0 ≤ y j)
    (loc : ∀ j ∈ T, 0 < y j → owner j ∈ A)
    (cap : ∀ a ∈ A, ∑ j ∈ T with owner j = a, y j ≤ u.M (p a)) :
    u.Covered T y := by
  let F (f : Bool) := (A.filter fun a => color a = f).image p
  have eligible (f : Bool) : u.Eligible (F f) := by
    refine ⟨sep f, ?_⟩
    intro i hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    exact tests a (mem_filter.mp ha).1
  have sub (f : Bool) : F f ⊆ A.image p := image_mono p (filter_subset _ _)
  refine ⟨F false, F true, fun j => p (owner j), eligible _, eligible _, ?_, ?_⟩
  · intro j hj hpos
    have hmem : p (owner j) ∈ F (color (owner j)) :=
      mem_image_of_mem _ (mem_filter.mpr ⟨loc j hj hpos, rfl⟩)
    cases h : color (owner j) <;> rw [h] at hmem
    · exact mem_union_left _ hmem
    · exact mem_union_right _ hmem
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (union_subset (sub false) (sub true) hi)
    refine le_trans ?_ (cap a ha)
    rw [sum_filter, sum_filter]
    refine sum_le_sum fun j hj => ?_
    rcases (hy j hj).eq_or_lt with hz | hp
    · simp [← hz]
    · have eq : p (owner j) = p a ↔ owner j = a :=
        ⟨fun he => inj (loc j hj hp) ha he, congrArg p⟩
      simp only [eq, le_refl]

namespace Window

/-- Remaining geometric data of cases (b) and (c).

* A positive-length passage has a strip ending on that open interval,
  with the indicated one-way exits. For fixed contact, passage number
  and sound family the strips are distinct and disjoint.
* Arrivals of positive strength at one contact have distinct point
  strips, disjoint within each incoming family (the backward order
  argument of the paper). The same point strip may serve many j.
* For a sound pair one point strip contains a largest incoming front.

Here disjointness includes translates. We state it on subcollections
since Dense.Run does not require its disjointness predicate to be hereditary. -/
structure Competitors (w : Window ι ℓ) (u : Dense.Run ι) (J : Finset ι) : Prop where
  exits : ∀ p ∈ w.passages, ∀ f j, j ∈ J → 0 < w.length p j →
    u.d (w.interval p f j) = w.length p j ∧
    ExitTrace u (w.interval p f j) w.n (w.piece p (.inl f) j)
  separate : ∀ p ∈ w.passages, ∀ f, ∀ I ⊆ J, (∀ j ∈ I, 0 < w.length p j) →
    Set.InjOn (w.interval p f) (I : Set ι) ∧ u.disjoint (I.image (w.interval p f))
  arrival : ∀ l ∈ w.contacts, ∀ x ∈ w.hits l, 0 < |(w.event x).x| →
    u.d (w.point x) = 0 ∧ PointTrace u (w.point x) w.n x |(w.event x).x|
  order : ∀ l ∈ w.contacts, ∀ X ⊆ w.hits l, (∀ x ∈ X, 0 < |(w.event x).x|) →
    Set.InjOn w.point (X : Set ℕ) ∧
    ∀ f, u.disjoint ((X.filter fun x => w.family x = f).image w.point)
  pair : ∀ x < w.n, 0 < large (w.event x) →
    u.disjoint {w.bigger x} ∧ u.d (w.bigger x) = 0 ∧
      PointTrace u (w.bigger x) w.n x (large (w.event x))

variable {w : Window ι ℓ}

theorem length_pos {p : ℓ × ℕ} {f : Bool} {j : ι}
    (h : 0 < w.raw (.inl (p, .inl f)) j) : 0 < w.length p j := by
  by_contra! hlen
  have no (x : ℕ) : ¬ w.inside p j x := by
    rintro ⟨hl, hr⟩
    exact (not_lt_of_ge hlen) ((sub_pos.mpr (hl.trans hr)).trans_le (le_max_left _ _))
  have he : w.raw (.inl (p, .inl f)) j = 0 := by
    rw [raw]
    exact sum_eq_zero fun x _ => by simp [piece, no]
  exact (ne_of_gt h) he

/-- Interior entries have owner j itself. Only one of the two
families in Covered is needed. -/
theorem interior_covered (d : w.Competitors u J) (hT : T ⊆ J)
    {p : ℓ × ℕ} (hp : p ∈ w.passages) (f : Bool) :
    u.Covered T (w.entry u (.inl (p, .inl f))) := by
  let g : Row ℓ := .inl (p, .inl f)
  let I := T.filter (w.keep u g)
  have sub : I ⊆ J := (filter_subset _ _).trans hT
  have test (j : ι) (hj : j ∈ I) :
      u.Cstar * u.B * w.length p j ≤ w.raw g j ∧ Real.sqrt u.ε ≤ w.raw g j :=
    (mem_filter.mp hj).2
  have pos (j : ι) (hj : j ∈ I) : 0 < w.length p j :=
    length_pos ((Real.sqrt_pos_of_pos u.he).trans_le (test j hj).2)
  have mass_le (j : ι) (hj : j ∈ I) :
      u.d (w.interval p f j) = w.length p j ∧ w.raw g j ≤ u.M (w.interval p f j) := by
    obtain ⟨hd, hv⟩ := d.exits p hp f j (sub hj) (pos j hj)
    exact ⟨hd, hv.bound⟩
  refine covered_of_owners (A := I) id (w.interval p f) (fun _ => false)
    (d.separate p hp f I sub pos).1 ?_ ?_ (fun j _ => w.entry_nonneg _ g j) ?_ ?_
  · intro color
    exact (d.separate p hp f _ ((filter_subset _ _).trans sub)
      (fun j hj => pos j (mem_filter.mp hj).1)).2
  · intro j hj
    obtain ⟨hd, hm⟩ := mass_le j hj
    rw [hd]
    exact ⟨(test j hj).1.trans hm, (test j hj).2.trans hm⟩
  · intro j hj hy
    refine mem_filter.mpr ⟨hj, ?_⟩
    by_contra h
    change ¬ w.keep u g j at h
    change 0 < w.entry u g j at hy
    simp [entry, h] at hy
  · intro j hj
    obtain ⟨hjt, hk⟩ := mem_filter.mp hj
    have eq : T.filter (fun i => id i = j) = {j} := by ext i; simp +contextual [hjt]
    rw [eq, sum_singleton, entry, ite_eq_left hk]
    exact (mass_le j hj).2

/-- With a fixed end sign each retained entry has one vertex as owner.
Owners, not strips j, are separated by the arriving sound family. -/
theorem endpoint_covered (a : w.Accounting u J) (d : w.Competitors u J) (hT : T ⊆ J)
    {p : ℓ × ℕ} (hp : p ∈ w.passages) (s : Bool) :
    u.Covered T (w.entry u (.inl (p, .inr s))) := by
  let X := (w.hits p.1).filter fun x => Real.sqrt u.ε ≤ |(w.event x).x|
  have hl := (mem_product.mp hp).1
  have pos (x : ℕ) (hx : x ∈ X) : 0 < |(w.event x).x| :=
    (Real.sqrt_pos_of_pos u.he).trans_le (mem_filter.mp hx).2
  have lt (x : ℕ) (hx : x ∈ X) : x < w.n :=
    mem_range.mp (mem_filter.mp (mem_filter.mp hx).1).1
  have mass_le (x : ℕ) (hx : x ∈ X) :
      u.d (w.point x) = 0 ∧ |(w.event x).x| ≤ u.M (w.point x) := by
    obtain ⟨hd, hv⟩ := d.arrival p.1 hl x (mem_filter.mp hx).1 (pos x hx)
    exact ⟨hd, hv.bound (lt x hx)⟩
  obtain ⟨inj, sep⟩ := d.order p.1 hl X (filter_subset _ _) pos
  refine covered_of_owners (w.tip p s) w.point w.family inj sep ?_
    (fun j _ => w.entry_nonneg _ _ j) ?_ ?_
  · intro x hx
    obtain ⟨hd, hm⟩ := mass_le x hx
    rw [hd, mul_zero]
    exact ⟨(abs_nonneg _).trans hm, (mem_filter.mp hx).2.trans hm⟩
  · intro j _ hy
    rw [entry, keep, tip_eq] at hy
    split at hy
    · rename_i htest
      split at hy
      · exact mem_filter.mpr ⟨by assumption, htest⟩
      · exact (lt_irrefl _ hy).elim
    · exact (lt_irrefl _ hy).elim
  · intro x hx
    obtain ⟨hit, he⟩ := mem_filter.mp hx
    calc
      _ = ∑ j ∈ T with w.tip p s j = x, w.ω x j * |(w.event x).x| := by
        refine sum_congr (by ext j; simp) fun j hj => ?_
        rw [entry, keep, tip_eq, (mem_filter.mp hj).2, ite_eq_left he, ite_eq_left hit]
      _ ≤ |(w.event x).x| := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (omega_sum a ((filter_subset _ _).trans hT) (lt x hx))
      _ ≤ _ := (mass_le x hx).2

/-- A sound pair has just one competing point, including when the
incoming families differ. The cutoff still applies to the larger front. -/
theorem pair_covered (a : w.Accounting u J) (d : w.Competitors u J) (hT : T ⊆ J)
    {x : ℕ} (hx : x < w.n) : u.Covered T (w.entry u (.inr x)) := by
  have empty : u.Eligible ∅ := ⟨u.empty, by simp⟩
  by_cases h : Real.sqrt u.ε ≤ large (w.event x)
  · obtain ⟨sep, hd, hv⟩ := d.pair x hx ((Real.sqrt_pos_of_pos u.he).trans_le h)
    have hm := hv.bound hx
    have eligible : u.Eligible {w.bigger x} := by
      refine ⟨sep, ?_⟩
      intro i hi
      rw [mem_singleton.mp hi, hd, mul_zero]
      exact ⟨(large_nonneg _).trans hm, h.trans hm⟩
    refine ⟨{w.bigger x}, ∅, fun _ => w.bigger x, eligible, empty, by simp, ?_⟩
    intro i hi
    have eq : i = w.bigger x := by simpa using hi
    subst i
    simp only [entry, keep, h, ite_true, raw, filter_true, ← sum_mul]
    exact (mul_le_of_le_one_left (large_nonneg _) (omega_sum a hT hx)).trans hm
  · refine ⟨∅, ∅, id, empty, empty, ?_, by simp⟩
    simp [entry, keep, h]

theorem covered (a : w.Accounting u J) (d : w.Competitors u J) (hT : T ⊆ J)
    {g : Row ℓ} (hg : g ∈ w.rows) : u.Covered T (w.entry u g) := by
  rcases g with ⟨p, f | s⟩ | x
  · exact interior_covered d hT (mem_product.mp (inl_mem_disjSum.mp hg)).1 f
  · exact endpoint_covered a d hT (mem_product.mp (inl_mem_disjSum.mp hg)).1 s
  · exact pair_covered a d hT (mem_range.mp (inr_mem_disjSum.mp hg))

/-- The linear mass cap preceding Lemma 4.3, from initial disjointness
and the per-period supply. The abstract run uses this cap in bounding W. -/
theorem mass_cap (a : w.Accounting u J) (hV : ∑ j ∈ J, u.V j ≤ w.A) :
    ∑ j ∈ J, u.M j ≤ 2 * w.A := by
  have hS : ∑ j ∈ J, u.S j ≤ (totals w.event w.n).N := by
    rw [sum_congr rfl a.source]
    exact Charge.Strip.sources_le_change a.cuts a.matchesEvent
  unfold Dense.Run.M
  rw [sum_add_distrib]
  exact (add_le_add hV hS).trans
    (unit_interactions a.tracking a.hK a.hc a.small a.cross).soundSupply

/-- Lemma 4.3 itself. The original family need not pass the M-tests.
The competitors pass them, so Covered.cubes uses Eligible.cubes and the
mass cap of the run to compare their two sums with W. -/
theorem sources (a : w.Accounting u J) (b : w.Placement u J) (c : w.Constants u)
    (d : w.Competitors u J) (hT : T ⊆ J)
    (test : ∀ j ∈ T, u.C₁ * u.κ * (u.Cstar * u.B) * u.D j ≤ u.S j ∧
      Real.sqrt u.ε / 2 ≤ u.S j) :
    ∑ j ∈ T, u.S j ^ 3 ≤ 2 * u.C ^ 6 * u.κ ^ 3 * u.W :=
  source_cubes w.rows T w.weight (w.entry u) u.S u.hC u.hk u.nonneg
    (fun g _ => w.weight_nonneg g) (fun g _ j _ => w.entry_nonneg u g j)
    (fun j hj => (div_nonneg (Real.sqrt_nonneg _) (by norm_num)).trans (test j hj).2)
    (fun j hj => split_kept a b c (hT hj) (test j hj).1 (test j hj).2)
    (weight_sum a c)
    (fun g hg => (covered a d hT hg).cubes (fun j _ => w.entry_nonneg u g j))

end Window

/-- Supply the physical prefix and geometry separately for each eligible
family (in particular the charged family may change). The common index
type does not depend on the family or on the subcollection passing the
source tests. This is the input used by Dense.Run.dense_strips. -/
theorem sourceData (w : Finset ι → Window ι ℓ)
    (account : ∀ J, u.Eligible J → (w J).Accounting u J)
    (place : ∀ J, u.Eligible J → (w J).Placement u J)
    (constants : ∀ J, u.Eligible J → (w J).Constants u)
    (compete : ∀ J, u.Eligible J → (w J).Competitors u J) :
    u.SourceData (Row ℓ) := by
  intro J hJ T hT test
  have a := account J hJ
  have b := place J hJ
  have c := constants J hJ
  have d := compete J hJ
  exact ⟨(w J).rows, (w J).weight, (w J).entry u,
    fun g _ => (w J).weight_nonneg g, Window.weight_sum a c,
    fun g _ j _ => (w J).entry_nonneg u g j,
    fun j hj => Window.split_kept a b c (hT hj) (test j hj).1 (test j hj).2,
    fun _ hg => Window.covered a d hT hg⟩

end SourceSplit
end PeriodicEuler
end
end
