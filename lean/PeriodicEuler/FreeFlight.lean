-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Crossings
public import PeriodicEuler.Finiteness

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PeriodicEuler
namespace FreeFlight
open Crossings

set_option autoImplicit false

/-! One label per original front. The lift of each position is arbitrary.
We count arrivals in (0,T], including the right endpoint and excluding
the launch of a fan. One flight ends at *all* the first collision sites. -/

structure Scene (ι : Type*) where
  labels : Finset ι
  x : ι → ℝ
  speed : ι → ℝ
  σ : ι → ℝ

variable {ι : Type*} {F : Scene ι} {i j k : ι} {t u T : ℝ}

namespace Scene

def track (F : Scene ι) (i : ι) : Track := ⟨fun t => F.x i + F.speed i * t, F.σ i⟩

def site (F : Scene ι) (i : ι) (t : ℝ) := Int.fract ((F.track i).x t)

@[simp] theorem site_zero (F : Scene ι) (i : ι) : F.site i 0 = Int.fract (F.x i) := by
  simp [site, track]

theorem site_mem (F : Scene ι) (i : ι) (t : ℝ) : F.site i t ∈ Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem same_site : F.site j t = F.site i t ↔ ∃ m : ℤ, gap (F.track i) (F.track j) t = m :=
  Int.fract_eq_fract

/-- All translates are covered and the relative translate is unique. -/
theorem copies : F.site j t = F.site i t ↔
    ∀ a : ℤ, ∃! b : ℤ, (F.track j).x t + a = (F.track i).x t + b := by
  rw [same_site]
  unfold gap
  constructor
  · rintro ⟨m, hm⟩ a
    refine ⟨m + a, by push_cast; linarith, ?_⟩
    intro b hb
    apply Int.cast_injective (α := ℝ)
    push_cast
    linarith
  · intro h
    obtain ⟨b, hb, _⟩ := h 0
    exact ⟨b, by push_cast at hb; linarith⟩

/-- A parallel pair either stays together or never meets. -/
theorem parallel (h : F.speed i = F.speed j) :
    F.site j t = F.site i t ↔ F.site j 0 = F.site i 0 := by
  rw [same_site, same_site]
  simp only [gap, track, h, add_sub_add_right_eq_sub]

/-- Only identical parallel paths have to be excluded to get separation
between events. Coincident launches at distinct speeds are allowed. -/
def Separated (F : Scene ι) : Prop :=
  ∀ i ∈ F.labels, ∀ j ∈ F.labels, i ≠ j → F.speed i = F.speed j → F.site i 0 ≠ F.site j 0

/-- Each pair is recorded once, faster label first. -/
def arrivals (F : Scene ι) (t : ℝ) : Finset (ι × ι) :=
  (F.labels ×ˢ F.labels).filter fun p =>
    F.speed p.2 < F.speed p.1 ∧ F.site p.2 t = F.site p.1 t

theorem mem_arrivals : (i,j) ∈ F.arrivals t ↔
    i ∈ F.labels ∧ j ∈ F.labels ∧ F.speed j < F.speed i ∧ F.site j t = F.site i t := by
  simp only [arrivals, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem Separated.meeting (h : F.Separated) (hi : i ∈ F.labels) (hj : j ∈ F.labels)
    (hne : i ≠ j) (he : F.site i t = F.site j t) :
    (i,j) ∈ F.arrivals t ∨ (j,i) ∈ F.arrivals t := by
  rcases lt_trichotomy (F.speed j) (F.speed i) with hv | hv | hv
  · exact Or.inl (mem_arrivals.mpr ⟨hi, hj, hv, he.symm⟩)
  · exact (h i hi j hj hne hv.symm ((parallel hv).mp he)).elim
  · exact Or.inr (mem_arrivals.mpr ⟨hj, hi, hv, he⟩)

theorem Separated.injective (h : F.Separated) (free : ¬ (F.arrivals t).Nonempty) :
    InjOn (fun i => F.site i t) (F.labels : Set ι) := by
  intro i hi j hj e
  by_contra ne
  exact free ((h.meeting hi hj ne e).elim (fun h' => ⟨_, h'⟩) (fun h' => ⟨_, h'⟩))

/-- A finite set of times even when a pair laps the circle many times. -/
def times (F : Scene ι) (T : ℝ) := {t ∈ Ioc 0 T | (F.arrivals t).Nonempty}

theorem times_finite (F : Scene ι) (hT : 0 ≤ T) : (F.times T).Finite := by
  let P := (F.labels ×ˢ F.labels).filter fun p => F.speed p.2 < F.speed p.1
  let M := fun p : ι × ι => meetingTimes T (gap (F.track p.1) (F.track p.2))
  have hf : (⋃ p ∈ (P : Set (ι × ι)), M p).Finite := by
    apply P.finite_toSet.biUnion
    rintro ⟨i, j⟩ hp
    have hv : F.speed j < F.speed i := (Finset.mem_filter.mp hp).2
    exact (Relative.affine (F.x i) (F.x j) (F.speed i) (F.speed j)
      le_rfl le_rfl).meetings_finite (sub_pos.mpr hv) hT
  apply hf.subset
  rintro t ⟨ht, ⟨i, j⟩, hp⟩
  obtain ⟨hi, hj, hv, he⟩ := mem_arrivals.mp hp
  have hp' : (i,j) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hv⟩
  exact mem_iUnion₂.mpr ⟨(i,j), hp', ht, same_site.mp he⟩

structure First (F : Scene ι) (t : ℝ) : Prop where
  pos : 0 < t
  hit : (F.arrivals t).Nonempty
  before : ∀ u ∈ Ioo 0 t, ¬ (F.arrivals u).Nonempty

def Clear (F : Scene ι) (T : ℝ) : Prop := ∀ t ∈ Ioc 0 T, ¬ (F.arrivals t).Nonempty

/-- Decide geometrically whether to move all the way to the horizon.
A collision at the horizon itself belongs to the first alternative. -/
theorem next_flight (F : Scene ι) (hT : 0 ≤ T) :
    (∃ t, t ≤ T ∧ F.First t) ∨ F.Clear T := by
  by_cases h : (F.times T).Nonempty
  · obtain ⟨t, ⟨ht, ht'⟩, hmin⟩ := Set.exists_min_image _ id (F.times_finite hT) h
    exact Or.inl ⟨t, ht.2, ht.1, ht', fun u hu hit =>
      hu.2.not_ge (hmin u ⟨⟨hu.1, hu.2.le.trans ht.2⟩, hit⟩)⟩
  · exact Or.inr fun t ht hit => h ⟨t, ht, hit⟩

theorem First.unique (h : F.First t) (g : F.First u) : t = u :=
  le_antisymm (le_of_not_gt fun e => h.before u ⟨g.pos, e⟩ g.hit)
    (le_of_not_gt fun e => g.before t ⟨h.pos, e⟩ h.hit)

/-- During a first flight the crossing statistic is exactly the incoming
product for every arriving pair and zero for every other distinct pair. -/
theorem First.pairCross_eq (h : F.First t) (hs : F.Separated)
    (hi : i ∈ F.labels) (hj : j ∈ F.labels) (hne : i ≠ j) :
    pairCross t (F.track i) (F.track j) =
      if F.site j t = F.site i t then |F.σ i| * |F.σ j| else 0 := by
  have e : meetingTimes t (gap (F.track i) (F.track j)) =
      if F.site j t = F.site i t then {t} else ∅ := by
    ext u
    constructor
    · rintro ⟨hu, hm⟩
      have he : F.site j u = F.site i u := same_site.mpr hm
      rcases hu.2.eq_or_lt with rfl | hu'
      · simp [he]
      · exact (hne (hs.injective (h.before u ⟨hu.1, hu'⟩) hi hj he.symm)).elim
    · split
      · rintro rfl
        exact ⟨⟨h.pos, le_rfl⟩, same_site.mp ‹_›⟩
      · simp
  rw [pairCross, e]
  split <;> simp [track]

/-- The next distance to an integer in the direction of approach is in
(0,1]. Two fronts that leave one site must gain a whole period. -/
def catchTime (F : Scene ι) (i j : ι) := saw (F.x j - F.x i) / (F.speed i - F.speed j)

theorem catchTime_same (h : F.site i 0 = F.site j 0) :
    F.catchTime i j = 1 / (F.speed i - F.speed j) := by
  rw [site_zero, site_zero] at h
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp h.symm
  rw [catchTime, hm, saw_int]

theorem catchTime_spec (hv : F.speed j < F.speed i) :
    0 < F.catchTime i j ∧ F.site j (F.catchTime i j) = F.site i (F.catchTime i j) ∧
    ∀ u > 0, F.site j u = F.site i u → F.catchTime i j ≤ u := by
  have pos := sub_pos.mpr hv
  let a := F.x j - F.x i
  have d (u : ℝ) : gap (F.track i) (F.track j) u = a - u * (F.speed i - F.speed j) := by
    simp only [gap, track, a]
    ring
  refine ⟨div_pos (saw_bounds _).1 pos, same_site.mpr ⟨⌈a⌉ - 1, ?_⟩, ?_⟩
  · rw [d, catchTime, div_mul_cancel₀ _ pos.ne', Int.cast_sub, Int.cast_one]
    unfold saw a
    ring
  · intro u hu he
    obtain ⟨m, hm⟩ := same_site.mp he
    rw [d] at hm
    have lt : (m : ℝ) < a := hm ▸ sub_lt_self _ (mul_pos hu pos)
    have le : (m : ℝ) + 1 ≤ ⌈a⌉ := by exact_mod_cast Int.add_one_le_iff.mpr (Int.lt_ceil.mpr lt)
    apply (div_le_iff₀ pos).mpr
    change saw a ≤ _
    unfold saw
    linarith only [hm, le]

theorem First.arrival_iff (h : F.First t) (hi : i ∈ F.labels) (hj : j ∈ F.labels)
    (hv : F.speed j < F.speed i) : (i,j) ∈ F.arrivals t ↔ F.catchTime i j = t := by
  obtain ⟨hp, he, hmin⟩ := catchTime_spec hv
  have mem := mem_arrivals.mpr ⟨hi, hj, hv, he⟩
  refine ⟨fun hh => le_antisymm (hmin t h.pos (mem_arrivals.mp hh).2.2.2)
    (le_of_not_gt fun lt => h.before _ ⟨hp, lt⟩ ⟨_, mem⟩), ?_⟩
  rintro rfl
  exact mem

/-- The incoming order on precisely the two lifts ending at the same point. -/
theorem incoming_order (h : (i,j) ∈ F.arrivals t) {a b : ℤ}
    (atSite : (F.track i).x t + a = (F.track j).x t + b) (hu : u < t) :
    (F.track i).x u + a < (F.track j).x u + b := by
  have pos := mul_pos (sub_pos.mpr (mem_arrivals.mp h).2.2.1) (sub_pos.mpr hu)
  simp only [track] at atSite ⊢
  linarith only [atSite, pos]

/-- No three distinct original labels at one site. Independent sites at
the same time are permitted. The launch itself will be excluded below. -/
def BinaryAt (F : Scene ι) (t : ℝ) : Prop :=
  ∀ i ∈ F.labels, ∀ j ∈ F.labels, ∀ k ∈ F.labels,
    i ≠ j → i ≠ k → j ≠ k → F.site i t = F.site j t → F.site i t ≠ F.site k t

def Binary (F : Scene ι) : Prop := ∀ t > 0, F.BinaryAt t

structure Regular (F : Scene ι) : Prop where
  separated : F.Separated
  binary : F.Binary

/-- A finite test for being able to take the whole last flight. -/
theorem clear_iff : F.Clear T ↔ ∀ i ∈ F.labels, ∀ j ∈ F.labels,
    F.speed j < F.speed i → T < F.catchTime i j := by
  constructor
  · intro clear i hi j hj hv
    obtain ⟨pos, meet, _⟩ := catchTime_spec hv
    exact lt_of_not_ge fun le => clear _ ⟨pos, le⟩ ⟨(i,j), mem_arrivals.mpr ⟨hi, hj, hv, meet⟩⟩
  · rintro later t ht ⟨⟨i,j⟩, hp⟩
    obtain ⟨hi, hj, hv, he⟩ := mem_arrivals.mp hp
    exact (later i hi j hj hv).not_ge (((catchTime_spec hv).2.2 t ht.1 he).trans ht.2)

/-- Strictly ordered lifts cannot reverse their order during free flight. -/
theorem order_to_end (free : ∀ r ∈ Ioo u t, ¬ (F.arrivals r).Nonempty)
    (hi : i ∈ F.labels) (hj : j ∈ F.labels) (hu : u < t) {a b : ℤ}
    (lt : (F.track i).x u + a < (F.track j).x u + b) :
    (F.track i).x t + a ≤ (F.track j).x t + b := by
  by_contra! gt
  have hv : F.speed j < F.speed i := by
    by_contra! h
    simp only [track] at lt gt
    linarith only [lt, gt, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu.le)]
  let d := fun r => ((F.track i).x r + a) - ((F.track j).x r + b)
  have hd : Continuous d := by unfold d track; fun_prop
  obtain ⟨r, hr, e⟩ := intermediate_value_Ioo hu.le hd.continuousOn
    (show (0 : ℝ) ∈ Ioo (d u) (d t) from ⟨sub_neg.mpr lt, sub_pos.mpr gt⟩)
  apply free r hr
  refine ⟨(i,j), mem_arrivals.mpr ⟨hi, hj, hv, same_site.mpr ⟨a - b, ?_⟩⟩⟩
  unfold gap
  unfold d at e
  rw [Int.cast_sub]
  linarith only [e]

/-- The arriving lifts are neighbors throughout the open flight, across
any cut. This includes translates of either incoming label. -/
theorem First.adjacent (h : F.First t) (binary : F.BinaryAt t)
    (hp : (i,j) ∈ F.arrivals t) {a b : ℤ}
    (e : (F.track i).x t + a = (F.track j).x t + b)
    (hu : u ∈ Ico 0 t) (hk : k ∈ F.labels) (c : ℤ) :
    (F.track k).x u + c ∉ Ioo ((F.track i).x u + a) ((F.track j).x u + b) := by
  rintro ⟨lt, gt⟩
  obtain ⟨hi, hj, hv, he⟩ := mem_arrivals.mp hp
  have free (r : ℝ) (hr : r ∈ Ioo u t) := h.before r ⟨hu.1.trans_lt hr.1, hr.2⟩
  have ek : (F.track i).x t + a = (F.track k).x t + c :=
    le_antisymm (order_to_end free hi hk hu.2 lt)
      ((order_to_end free hk hj hu.2 gt).trans_eq e.symm)
  have ik : i ≠ k := by
    rintro rfl
    linarith only [lt, ek]
  have jk : j ≠ k := by
    rintro rfl
    linarith only [gt, ek, e]
  apply binary i hi j hj k hk (fun x => hv.ne (congrArg F.speed x.symm)) ik jk he.symm
  apply same_site.mpr
  exact ⟨c - a, by unfold gap; push_cast; linarith only [ek]⟩

/-- Contacts and nonphysical fronts may both keep their prescribed speeds.
It suffices to separate parallel paths within each class. -/
theorem regular_of_two_speeds (h : F.Separated) {a b : ℝ}
    (hv : ∀ i ∈ F.labels, F.speed i = a ∨ F.speed i = b) : F.Regular := by
  refine ⟨h, ?_⟩
  intro t _ i hi j hj k hk hij hik hjk ij ik
  have nij (e : F.speed i = F.speed j) := h i hi j hj hij e ((parallel e.symm).mp ij)
  have nik (e : F.speed i = F.speed k) := h i hi k hk hik e ((parallel e.symm).mp ik)
  have njk (e : F.speed j = F.speed k) :=
    h j hj k hk hjk e ((parallel e.symm).mp (ij.symm.trans ik))
  rcases hv i hi with ei | ei <;> rcases hv j hj with ej | ej <;>
    rcases hv k hk with ek | ek <;> first
    | exact nij (ei.trans ej.symm)
    | exact nik (ei.trans ek.symm)
    | exact njk (ej.trans ek.symm)

/-- Every collision site has a unique ordered incoming pair. -/
theorem Binary.distinct_sites (h : F.Binary) (ht : 0 < t) :
    InjOn (fun p => F.site p.1 t) (F.arrivals t : Set (ι × ι)) := by
  rintro ⟨i, j⟩ hp ⟨k, l⟩ hq e
  obtain ⟨hi, hj, v, ij⟩ := mem_arrivals.mp hp
  obtain ⟨hk, hl, w, kl⟩ := mem_arrivals.mp hq
  change F.site i t = F.site k t at e
  have ne : i ≠ j := fun e' => v.ne (congrArg F.speed e'.symm)
  have either (z : ι) (hz : z ∈ F.labels) (ez : F.site i t = F.site z t) : i = z ∨ j = z :=
    or_iff_not_imp_left.mpr fun a => by
      by_contra b
      exact h t ht i hi j hj z hz ne a b ij.symm ez
  rcases either k hk e with rfl | rfl <;> rcases either l hl (e.trans kl.symm) with rfl | rfl
  · exact (lt_irrefl _ w).elim
  · rfl
  · exact (v.not_ge w.le).elim
  · exact (lt_irrefl _ w).elim

/-- With the previous tracks fixed, exclude their speeds and every
speed sending the new track to any old front at an old collision time.
For each such time and label there is only one value per translate. -/
def exceptional (F : Scene ι) (a : ι) : Set ℝ :=
  (F.speed '' (F.labels : Set ι)) ∪
  ⋃ t ∈ (⋃ n : ℕ, F.times n), ⋃ i ∈ (F.labels : Set ι),
    range (fun m : ℤ => ((F.track i).x t + m - F.x a) / t)

theorem exceptional_countable (F : Scene ι) (a : ι) : (F.exceptional a).Countable := by
  have hc : (⋃ n : ℕ, F.times n).Countable :=
    countable_iUnion fun n => (F.times_finite (Nat.cast_nonneg n)).countable
  exact (F.labels.finite_toSet.countable.image F.speed).union (hc.biUnion fun _ _ =>
    F.labels.finite_toSet.countable.biUnion fun _ _ => countable_range _)

section Insert
variable [DecidableEq ι] {a : ι} {w : ℝ}

/-- Keep the lift and strength assigned to a, choosing only its speed. -/
def add (F : Scene ι) (a : ι) (w : ℝ) : Scene ι :=
  { F with labels := insert a F.labels, speed := Function.update F.speed a w }

theorem add_site (ha : a ∉ F.labels) (hi : i ∈ F.labels) :
    (F.add a w).site i t = F.site i t := by
  have ne : i ≠ a := fun e => ha (e ▸ hi)
  simp only [site, track, add, Function.update_of_ne ne]

theorem avoid (hw : w ∉ F.exceptional a) (ht : 0 < t) (hit : (F.arrivals t).Nonempty)
    (hi : i ∈ F.labels) : (F.add a w).site a t ≠ F.site i t := by
  intro e
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp e
  change ((F.add a w).track a).x t - (F.track i).x t = m at hm
  simp only [track, add, Function.update_self] at hm
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have hmem : t ∈ ⋃ n : ℕ, F.times n := mem_iUnion.mpr ⟨n, ⟨ht, hn.le⟩, hit⟩
  apply hw
  refine Or.inr (mem_iUnion₂.mpr ⟨t, hmem, mem_iUnion₂.mpr ⟨i, hi, m, ?_⟩⟩)
  rw [div_eq_iff ht.ne']
  simp only [track]
  linarith only [hm]

theorem Regular.add (h : F.Regular) (ha : a ∉ F.labels) (hw : w ∉ F.exceptional a) :
    (F.add a w).Regular := by
  have old {i : ι} (hi : i ∈ F.labels) : (F.add a w).speed i = F.speed i :=
    Function.update_of_ne (show i ≠ a from fun e => ha (e ▸ hi)) _ _
  have diff {i : ι} (hi : i ∈ F.labels) : (F.add a w).speed a ≠ (F.add a w).speed i := by
    rw [old hi]
    simp only [Scene.add, Function.update_self]
    exact fun e => hw (Or.inl ⟨i, hi, e.symm⟩)
  have fresh {i j : ι} {t : ℝ} (hi : i ∈ F.labels) (hj : j ∈ F.labels) (ne : i ≠ j)
      (ht : 0 < t) (e : (F.add a w).site i t = (F.add a w).site j t) :
      (F.add a w).site a t ≠ (F.add a w).site i t := by
    rw [add_site ha hi, add_site ha hj] at e
    rw [add_site ha hi]
    have hit : (F.arrivals t).Nonempty :=
      (h.separated.meeting hi hj ne e).elim (fun m => ⟨_, m⟩) (fun m => ⟨_, m⟩)
    exact avoid hw ht hit hi
  constructor
  · intro i hi j hj ne e
    rcases Finset.mem_insert.mp hi with ei | hi
    · subst i
      exact (diff ((Finset.mem_insert.mp hj).resolve_left ne.symm) e).elim
    rcases Finset.mem_insert.mp hj with ej | hj
    · subst j
      exact (diff hi e.symm).elim
    rw [old hi, old hj] at e
    rw [add_site ha hi, add_site ha hj]
    exact h.separated i hi j hj ne e
  · intro t ht i hi j hj k hk hij hik hjk ij ik
    rcases Finset.mem_insert.mp hi with ei | hi
    · subst i
      exact fresh ((Finset.mem_insert.mp hj).resolve_left hij.symm)
        ((Finset.mem_insert.mp hk).resolve_left hik.symm) hjk ht (ij.symm.trans ik) ij
    rcases Finset.mem_insert.mp hj with ej | hj
    · subst j
      exact fresh hi ((Finset.mem_insert.mp hk).resolve_left hjk.symm) hik ht ik ij.symm
    rcases Finset.mem_insert.mp hk with ek | hk
    · subst k
      exact fresh hi hj hij ht ij ik.symm
    rw [add_site ha hi, add_site ha hj] at ij
    rw [add_site ha hi, add_site ha hk] at ik
    exact h.binary t ht i hi j hj k hk hij hik hjk ij ik

end Insert

def restrict (F : Scene ι) (s : Finset ι) : Scene ι := { F with labels := s }

def withSpeeds (F : Scene ι) (v : ι → ℝ) : Scene ι := { F with speed := v }

/-- Density with arbitrary open constraints on the entire speed vector.
Only labels outside the fixed set are varied. All previous choices stay
fixed as a new label is added. -/
theorem perturb_in {r : Finset ι} (hr : r ⊆ F.labels) (base : (F.restrict r).Regular)
    {P : (ι → ℝ) → Prop} (near : ∀ᶠ v in 𝓝 F.speed, P v) :
    ∃ v, P v ∧ (∀ i ∈ r, v i = F.speed i) ∧ (F.withSpeeds v).Regular := by
  classical
  obtain ⟨U, hsub, hopen, hmem⟩ := mem_nhds_iff.mp near
  have aux (s : Finset ι) (hd : Disjoint r s) :
      ∃ v ∈ U, (∀ i ∈ r, v i = F.speed i) ∧ ((F.withSpeeds v).restrict (r ∪ s)).Regular := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.union_empty]
      exact ⟨F.speed, hmem, fun _ _ => rfl, base⟩
    | @insert a s ha ih =>
      obtain ⟨har, hd'⟩ := Finset.disjoint_insert_right.mp hd
      obtain ⟨v, hv, fixed, ok⟩ := ih hd'
      let G := (F.withSpeeds v).restrict (r ∪ s)
      have hnew : a ∉ G.labels := fun h => (Finset.mem_union.mp h).elim har ha
      have cont : Continuous (fun w : ℝ => Function.update v a w) :=
        continuous_const.update a continuous_id
      have nb : {w | Function.update v a w ∈ U} ∈ 𝓝 (v a) :=
        cont.continuousAt.preimage_mem_nhds (hopen.mem_nhds (by simpa using hv))
      obtain ⟨w, hw, hwU⟩ :=
        ((G.exceptional_countable a).dense_compl ℝ).inter_nhds_nonempty nb
      rw [Finset.union_insert]
      refine ⟨Function.update v a w, hwU, ?_, ok.add hnew hw⟩
      intro i hi
      rw [Function.update_of_ne (show i ≠ a from fun e => har (e ▸ hi)), fixed i hi]
  obtain ⟨v, hv, hf, hg⟩ := aux (F.labels \ r) disjoint_sdiff_self_right
  rw [Finset.union_sdiff_of_subset hr] at hg
  exact ⟨v, hsub hv, hf, hg⟩

/-- The perturbed velocity of every original label satisfies the strict
order and sign constraints used at launch. -/
structure Adjustment (F : Scene ι) (r : Finset ι) (ε : ℝ) (v : ι → ℝ) : Prop where
  fixed : ∀ i ∈ r, v i = F.speed i
  small : ∀ i ∈ F.labels, |v i - F.speed i| < ε
  order : ∀ i ∈ F.labels, ∀ j ∈ F.labels, F.speed i < F.speed j → v i < v j
  sign : ∀ i ∈ F.labels, (0 < F.speed i → 0 < v i) ∧ (F.speed i < 0 → v i < 0)
  regular : (F.withSpeeds v).Regular

theorem perturb {r : Finset ι} (hr : r ⊆ F.labels) (base : (F.restrict r).Regular)
    {ε : ℝ} (he : 0 < ε) :
    ∃ v, F.Adjustment r ε v := by
  have small : ∀ᶠ v in 𝓝 F.speed, ∀ i ∈ F.labels, |v i - F.speed i| < ε := by
    apply (eventually_all_finset _).mpr
    intro i _
    have c : Continuous (fun v : ι → ℝ => |v i - F.speed i|) := by fun_prop
    exact c.continuousAt.eventually_lt continuousAt_const (by simpa using he)
  have ord : ∀ᶠ v in 𝓝 F.speed, ∀ i ∈ F.labels, ∀ j ∈ F.labels,
      F.speed i < F.speed j → v i < v j := by
    refine (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun j _ => ?_
    by_cases h : F.speed i < F.speed j
    · exact ((continuous_apply i).continuousAt.eventually_lt
        (continuous_apply j).continuousAt h).mono fun _ hv _ => hv
    · exact Eventually.of_forall fun _ e => (h e).elim
  have sign : ∀ᶠ v in 𝓝 F.speed, ∀ i ∈ F.labels,
      (0 < F.speed i → 0 < v i) ∧ (F.speed i < 0 → v i < 0) := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    rcases lt_trichotomy 0 (F.speed i) with hi | hi | hi
    · filter_upwards [continuousAt_const.eventually_lt (continuous_apply i).continuousAt hi]
        with v hv using ⟨fun _ => hv, fun e => (hi.not_ge e.le).elim⟩
    · exact Eventually.of_forall fun _ => ⟨fun e => (e.ne hi).elim, fun e => (e.ne hi.symm).elim⟩
    · filter_upwards [(continuous_apply i).continuousAt.eventually_lt continuousAt_const hi]
        with v hv using ⟨fun e => (hi.not_ge e.le).elim, fun _ => hv⟩
  obtain ⟨v, ⟨hs, ho, hsign⟩, hf, hg⟩ := perturb_in hr base (small.and (ord.and sign))
  exact ⟨v, hf, hs, ho, hsign, hg⟩

/-- The two rigid classes in the paper are stationary contacts and all
nonphysical fronts, of one common speed c. Taking c = 0 freezes just
stationary tracks. -/
def rigid (F : Scene ι) (c : ℝ) :=
  F.labels.filter fun i => F.speed i = 0 ∨ F.speed i = c

theorem perturb_moving {c ε : ℝ} (he : 0 < ε)
    (sep : (F.restrict (F.rigid c)).Separated) :
    ∃ v, F.Adjustment (F.rigid c) ε v := by
  apply perturb (Finset.filter_subset _ _) _ he
  exact regular_of_two_speeds (a := 0) (b := c) sep fun _ hi => (Finset.mem_filter.mp hi).2

/-! Stability on a bounded horizon. At a coincident launch the initial
integer level is irrelevant. Deleting that level still leaves a closed
set, so that we can use compactness including time zero. -/

theorem Separated.stable (h : F.Separated) :
    ∀ᶠ v in 𝓝 F.speed, (F.withSpeeds v).Separated := by
  change ∀ᶠ v in 𝓝 F.speed, ∀ i ∈ F.labels, ∀ j ∈ F.labels,
    i ≠ j → v i = v j → (F.withSpeeds v).site i 0 ≠ (F.withSpeeds v).site j 0
  refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj => ?_
  by_cases e : F.speed i = F.speed j
  · exact Eventually.of_forall fun _ ne _ => by
      simpa only [site_zero, withSpeeds] using h i hi j hj ne e
  · have op : IsOpen {v : ι → ℝ | v i ≠ v j} :=
      (isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl
    filter_upwards [op.mem_nhds e] with v hv using fun _ ve => (hv ve).elim

private def levelsAfter (F : Scene ι) (i j : ι) : Set ((ι → ℝ) × ℝ) :=
  {z | (F.x i + z.1 i * z.2) - (F.x j + z.1 j * z.2) ∈
    ((↑) : ℤ → ℝ) '' {m : ℤ | (m : ℝ) ≠ F.x i - F.x j}}

private theorem closed_levelsAfter (F : Scene ι) (i j : ι) : IsClosed (F.levelsAfter i j) := by
  have hc := Int.isClosedEmbedding_coe_real.isClosedMap
    {m : ℤ | (m : ℝ) ≠ F.x i - F.x j} (isClosed_discrete _)
  exact hc.preimage (show Continuous (fun z : (ι → ℝ) × ℝ =>
    (F.x i + z.1 i * z.2) - (F.x j + z.1 j * z.2)) by fun_prop)

private theorem mem_levelsAfter {v : ι → ℝ} :
    (v,t) ∈ F.levelsAfter i j ↔
      (F.withSpeeds v).site i t = (F.withSpeeds v).site j t ∧ v i ≠ v j ∧ t ≠ 0 := by
  rw [same_site]
  simp only [gap, track, withSpeeds, levelsAfter, mem_ofPred, mem_image]
  constructor
  · rintro ⟨m, ne, e⟩
    refine ⟨⟨m, e.symm⟩, fun hv => ne ?_, fun ht => ne ?_⟩
    · rw [e, hv, add_sub_add_right_eq_sub]
    · simp [e, ht]
  · rintro ⟨⟨m, e⟩, hv, ht⟩
    refine ⟨m, fun hm => mul_ne_zero (sub_ne_zero.mpr hv) ht ?_, e.symm⟩
    linarith only [e, hm]

/-- Once the velocities have been chosen, sufficiently small further
changes cannot introduce any triple meeting in (0,T]. -/
theorem Regular.stable (h : F.Regular) (T : ℝ) :
    ∀ᶠ v in 𝓝 F.speed, (F.withSpeeds v).Separated ∧
      ∀ t ∈ Ioc 0 T, (F.withSpeeds v).BinaryAt t := by
  have avoidThree (i : ι) (hi : i ∈ F.labels) (j : ι) (hj : j ∈ F.labels)
      (k : ι) (hk : k ∈ F.labels) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ∀ᶠ v in 𝓝 F.speed, ∀ t ∈ Icc 0 T, (v,t) ∉ F.levelsAfter i j ∩ F.levelsAfter i k := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    apply ((F.closed_levelsAfter i j).inter (F.closed_levelsAfter i k)).isOpen_compl.mem_nhds
    rintro ⟨ij, ik⟩
    obtain ⟨e, _, hn⟩ := mem_levelsAfter.mp ij
    exact h.binary t (lt_of_le_of_ne ht.1 hn.symm) i hi j hj k hk hij hik hjk e
      (mem_levelsAfter.mp ik).1
  have aux : ∀ᶠ v in 𝓝 F.speed, ∀ i ∈ F.labels, ∀ j ∈ F.labels, ∀ k ∈ F.labels,
      i ≠ j → i ≠ k → j ≠ k → ∀ t ∈ Icc 0 T,
      (v,t) ∉ F.levelsAfter i j ∩ F.levelsAfter i k := by
    refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj =>
      (eventually_all_finset _).mpr fun k hk => ?_
    by_cases ne : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · exact (avoidThree i hi j hj k hk ne.1 ne.2.1 ne.2.2).mono fun _ ha _ _ _ => ha
    · exact Eventually.of_forall fun _ a b c => (ne ⟨a,b,c⟩).elim
  filter_upwards [h.separated.stable, aux] with v hs hv
  refine ⟨hs, ?_⟩
  intro t ht i hi j hj k hk hij hik hjk ij ik
  have diff {a : ι} (ha : a ∈ F.labels) (ne : i ≠ a)
      (e : (F.withSpeeds v).site i t = (F.withSpeeds v).site a t) : v i ≠ v a :=
    fun eq => hs i hi a ha ne eq ((parallel (F := F.withSpeeds v) eq.symm).mp e)
  exact hv i hi j hj k hk hij hik hjk t (Ioc_subset_Icc_self ht)
    ⟨mem_levelsAfter.mpr ⟨ij, diff hj hij ij, ht.1.ne'⟩,
      mem_levelsAfter.mpr ⟨ik, diff hk hik ik, ht.1.ne'⟩⟩

/-- Advance the lifts, keeping the current speeds and signed strengths. -/
def move (F : Scene ι) (t : ℝ) : Scene ι := { F with x := fun i => (F.track i).x t }

theorem move_site (F : Scene ι) (i : ι) (t u : ℝ) :
    (F.move t).site i u = F.site i (t + u) := by
  simp only [site, track, move, mul_add, add_assoc]

@[simp] theorem move_site_zero (F : Scene ι) (i : ι) (t : ℝ) :
    (F.move t).site i 0 = F.site i t := by rw [move_site, add_zero]

/-- At the end of the motion, an incoming pair consists of the entire
packet at its site, listed in incoming order on the covering line. -/
structure Incoming (F : Scene ι) (p : ι × ι) : Prop where
  left : p.1 ∈ F.labels
  right : p.2 ∈ F.labels
  faster : F.speed p.2 < F.speed p.1
  same : F.site p.2 0 = F.site p.1 0
  only : ∀ k ∈ F.labels, F.site k 0 = F.site p.1 0 → k = p.1 ∨ k = p.2

/-- Remaining pairs of a simultaneous group are at distinct sites. -/
structure Pending (F : Scene ι) (s : Finset (ι × ι)) : Prop where
  incoming : ∀ p ∈ s, F.Incoming p
  distinct : InjOn (fun p => F.site p.1 0) (s : Set (ι × ι))

theorem Binary.pending (h : F.Binary) (ht : 0 < t) :
    (F.move t).Pending (F.arrivals t) := by
  constructor
  · rintro ⟨i, j⟩ hp
    obtain ⟨hi, hj, hv, he⟩ := mem_arrivals.mp hp
    refine ⟨hi, hj, hv, by simpa only [move_site_zero] using he, ?_⟩
    intro k hk e
    rw [move_site_zero, move_site_zero] at e
    by_contra hn
    obtain ⟨ki, kj⟩ := not_or.mp hn
    exact h t ht i hi j hj k hk (fun a => hv.ne (congrArg F.speed a.symm))
      (Ne.symm ki) (Ne.symm kj) he.symm e.symm
  · simpa only [move_site_zero] using h.distinct_sites ht

/-- A single replacement is local. Bystanders keep their labels, sites,
speeds and strengths, and no new label can appear at any other site. -/
structure Local (F G : Scene ι) (x : ℝ) : Prop where
  keep : ∀ i ∈ F.labels, F.site i 0 ≠ x →
    i ∈ G.labels ∧ G.site i 0 = F.site i 0 ∧ G.speed i = F.speed i ∧ G.σ i = F.σ i
  away : ∀ i ∈ G.labels, G.site i 0 ≠ x → i ∈ F.labels ∧ G.site i 0 = F.site i 0

variable {G : Scene ι} {p q : ι × ι} {s : Finset (ι × ι)}

theorem Incoming.keep (h : F.Incoming q) {x : ℝ} (loc : F.Local G x)
    (ne : F.site q.1 0 ≠ x) : G.Incoming q ∧ G.site q.1 0 = F.site q.1 0 := by
  obtain ⟨hi, ei, vi, _⟩ := loc.keep _ h.left ne
  obtain ⟨hj, ej, vj, _⟩ := loc.keep _ h.right (by rw [h.same]; exact ne)
  refine ⟨⟨hi, hj, by rw [vi, vj]; exact h.faster, ej.trans (h.same.trans ei.symm), ?_⟩, ei⟩
  intro k hk e
  obtain ⟨hk', ek⟩ := loc.away k hk (by rw [e, ei]; exact ne)
  exact h.only k hk' (ek.symm.trans (e.trans ei))

theorem Pending.erase [DecidableEq ι] (h : F.Pending s) (hp : p ∈ s)
    (loc : F.Local G (F.site p.1 0)) : G.Pending (s.erase p) := by
  have rest (q : ι × ι) (hq : q ∈ s.erase p) :
      G.Incoming q ∧ G.site q.1 0 = F.site q.1 0 := by
    obtain ⟨ne, hq'⟩ := Finset.mem_erase.mp hq
    exact (h.incoming q hq').keep loc fun e => ne (h.distinct hq' hp e)
  refine ⟨fun q hq => (rest q hq).1, ?_⟩
  intro q hq r hr e
  exact h.distinct (Finset.mem_of_mem_erase hq) (Finset.mem_of_mem_erase hr)
    ((rest q hq).2.symm.trans (e.trans (rest r hr).2))

end Scene

/-! Finite execution. The auxiliary state α can hold the family and
generation labels, fluid states and the history used for accounting.
A prefix can stop in the middle of a simultaneous group. Only individual
local replacements count as events. -/

structure Tracker (ι α : Type*) where
  initial : Scene ι
  data : α
  /-- Recompute the nominal speeds from the physical data, so that
  the perturbation allowance does not accumulate across flights. -/
  nominal : α → ι → ℝ
  ε : ℝ
  c : ℝ
  solve : ℝ → α → Scene ι → ι × ι → α → Scene ι → Prop

namespace Tracker
variable {α : Type*} [DecidableEq ι]

def launch (A : Tracker ι α) (x : α) (F : Scene ι) := F.withSpeeds (A.nominal x)

def Tuned (A : Tracker ι α) (x : α) (F : Scene ι) (v : ι → ℝ) :=
  (A.launch x F).Adjustment ((A.launch x F).rigid A.c) A.ε v

/-- A prefix records the count, clock, auxiliary data, current scene and
the pairs still to process at this time. It cannot fly past an event or
start a new flight while any pair is pending. -/
inductive Prefix (A : Tracker ι α) (T : ℝ) :
    ℕ → ℝ → α → Scene ι → Finset (ι × ι) → Prop where
  | start : Prefix A T 0 0 A.data A.initial ∅
  | fly {n : ℕ} {t d : ℝ} {x : α} {F : Scene ι} {v : ι → ℝ}
      (prev : Prefix A T n t x F ∅)
      (tune : A.Tuned x F v)
      (first : (F.withSpeeds v).First d) (within : t + d ≤ T) :
      Prefix A T n (t+d) x ((F.withSpeeds v).move d) ((F.withSpeeds v).arrivals d)
  | replace {n : ℕ} {t : ℝ} {x y : α} {F G : Scene ι} {s : Finset (ι × ι)} {p : ι × ι}
      (prev : Prefix A T n t x F s) (hp : p ∈ s)
      (rule : A.solve t x F p y G) (loc : F.Local G (F.site p.1 0)) :
      Prefix A T (n+1) t y G (s.erase p)

variable {A : Tracker ι α} {n : ℕ} {x : α} {s : Finset (ι × ι)}

theorem Prefix.pending (h : A.Prefix T n t x F s) : F.Pending s := by
  induction h with
  | start => exact ⟨by simp, by simp⟩
  | fly _ tune first _ _ => exact tune.regular.binary.pending first.pos
  | replace _ hp _ loc ih => exact ih.erase hp loc

theorem Prefix.clock (h : A.Prefix T n t x F s) (hT : 0 ≤ T) : t ∈ Icc 0 T := by
  induction h with
  | start => exact ⟨le_rfl, hT⟩
  | fly _ _ first within ih => exact ⟨add_nonneg ih.1 first.pos.le, within⟩
  | replace _ _ _ _ ih => exact ih

/-- Separation of the fixed tracks at every launch follows from local
checks. A rigid bystander retains its nominal speed, and at the replacement
site there is at most one outgoing front of each rigid speed. -/
theorem Prefix.rigid_separated (prev : A.Prefix T n t x F s)
    (init : ((A.launch A.data A.initial).restrict
      ((A.launch A.data A.initial).rigid A.c)).Separated)
    (update : ∀ {n t x y F G s p}, A.Prefix T n t x F s → p ∈ s → A.solve t x F p y G →
      (∀ i ∈ (A.launch y G).rigid A.c, G.site i 0 ≠ F.site p.1 0 →
        A.nominal y i = A.nominal x i) ∧
      (∀ i ∈ (A.launch y G).rigid A.c, ∀ j ∈ (A.launch y G).rigid A.c,
        G.site i 0 = F.site p.1 0 → G.site j 0 = F.site p.1 0 →
        A.nominal y i = A.nominal y j → i = j)) :
    ((A.launch x F).restrict ((A.launch x F).rigid A.c)).Separated := by
  induction prev with
  | start => exact init
  | @fly n t d x F v _ tune _ _ _ =>
    intro i hi j hj ne eq e
    have vi : v i = A.nominal x i := tune.fixed i hi
    have vj : v j = A.nominal x j := tune.fixed j hj
    have same : (F.withSpeeds v).speed i = (F.withSpeeds v).speed j :=
      vi.trans (eq.trans vj.symm)
    have hi' : i ∈ (A.launch x F).rigid A.c := hi
    have hj' : j ∈ (A.launch x F).rigid A.c := hj
    apply tune.regular.separated i (Finset.mem_filter.mp hi').1
      j (Finset.mem_filter.mp hj').1 ne same
    apply (Scene.parallel same.symm (t := d)).mp
    simpa only [Scene.site, Scene.track, Scene.restrict, launch, Scene.withSpeeds, Scene.move,
      mul_zero, add_zero] using e
  | @replace n t x y F G s p h hp rule loc ih =>
    obtain ⟨keep, one⟩ := update h hp rule
    intro i hi j hj ne eq e
    have e' : G.site i 0 = G.site j 0 := by
      simpa only [Scene.site_zero, Scene.restrict, launch, Scene.withSpeeds] using e
    by_cases atSite : G.site i 0 = F.site p.1 0
    · exact ne (one i hi j hj atSite (e'.symm.trans atSite) eq)
    have old (k : ι) (hk : k ∈ (A.launch y G).rigid A.c)
        (away : G.site k 0 ≠ F.site p.1 0) :
        k ∈ (A.launch x F).rigid A.c ∧ A.nominal y k = A.nominal x k ∧
          G.site k 0 = F.site k 0 := by
      obtain ⟨hG, hv⟩ := Finset.mem_filter.mp hk
      obtain ⟨hF, site⟩ := loc.away k hG away
      have speed := keep k hk away
      refine ⟨Finset.mem_filter.mpr ⟨hF, ?_⟩, speed, site⟩
      change A.nominal x k = 0 ∨ A.nominal x k = A.c
      rw [← speed]
      exact hv
    obtain ⟨hi', vi, ei⟩ := old i hi atSite
    obtain ⟨hj', vj, ej⟩ := old j hj (by rwa [← e'])
    apply ih i hi' j hj' ne (vi.symm.trans (eq.trans vj))
    simpa only [Scene.site_zero, Scene.restrict, launch, Scene.withSpeeds] using
      (ei.symm.trans (e'.trans ej))

/-- The solver is needed only on a genuine incoming pair of a reached
configuration. The rigid tracks must be separated at each fresh launch. -/
structure Inputs (A : Tracker ι α) (T : ℝ) : Prop where
  positive : 0 < A.ε
  separated : ∀ {n t x F}, A.Prefix T n t x F ∅ → t < T →
    ((A.launch x F).restrict ((A.launch x F).rigid A.c)).Separated
  localSolver : ∀ {n t x F s}, A.Prefix T n t x F s → ∀ p ∈ s, F.Incoming p →
    ∃ y G, A.solve t x F p y G ∧ F.Local G (F.site p.1 0)

/-- Either the last group was resolved exactly at T, or the final
positive flight to T is free of collisions, including at its endpoint. -/
def Finished (A : Tracker ι α) (T : ℝ) (n : ℕ) (x : α) (G : Scene ι) : Prop :=
  ∃ t F, A.Prefix T n t x F ∅ ∧
    ((t = T ∧ G = F) ∨ (t < T ∧ ∃ v, A.Tuned x F v ∧
      (F.withSpeeds v).Clear (T-t) ∧ G = (F.withSpeeds v).move (T-t)))

/-- Positive progress in event count whenever there is a pending site,
including at the horizon. -/
theorem Inputs.resolve (h : A.Inputs T) (prev : A.Prefix T n t x F s) (hs : s.Nonempty) :
    ∃ y G q, A.Prefix T (n+1) t y G q := by
  obtain ⟨p, hp⟩ := hs
  obtain ⟨y, G, rule, loc⟩ := h.localSolver prev p hp (prev.pending.incoming p hp)
  exact ⟨y, G, _, prev.replace hp rule loc⟩

/-- No flight existence or lower bound on interarrival times is assumed.
From *any* prefix we either finish or process one more interaction. -/
theorem Inputs.progress (h : A.Inputs T) (hT : 0 ≤ T) (prev : A.Prefix T n t x F s) :
    (∃ G, A.Finished T n x G) ∨ (∃ u y G q, A.Prefix T (n+1) u y G q) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rcases (prev.clock hT).2.eq_or_lt with e | lt
    · exact Or.inl ⟨F, t, F, prev, Or.inl ⟨e, rfl⟩⟩
    obtain ⟨v, hv⟩ := Scene.perturb_moving h.positive (h.separated prev lt)
    rcases (F.withSpeeds v).next_flight (sub_nonneg.mpr lt.le) with ⟨d, hd, first⟩ | clear
    · have fly := prev.fly hv first (by linarith only [hd])
      exact Or.inr ⟨t+d, h.resolve fly first.hit⟩
    · exact Or.inl ⟨_, t, F, prev, Or.inr ⟨lt, v, hv, clear, rfl⟩⟩
  · exact Or.inr ⟨t, h.resolve prev hs⟩

/-- A uniform bound for finite prefixes suffices for completion. -/
theorem Inputs.finish (h : A.Inputs T) (hT : 0 ≤ T) {N : ℕ}
    (bound : ∀ {n t x F s}, A.Prefix T n t x F s → n ≤ N) :
    ∃ n ≤ N, ∃ x G, A.Finished T n x G := by
  let counts := {n : ℕ | ∃ t x F s, A.Prefix T n t x F s}
  have finite : counts.Finite := (finite_Iic N).subset (by
    rintro n ⟨t, x, F, s, hp⟩
    exact bound hp)
  have zero : counts.Nonempty := ⟨0, 0, _, _, _, Prefix.start⟩
  obtain ⟨n, ⟨t, x, F, s, prev⟩, last⟩ := Set.exists_max_image counts id finite zero
  rcases h.progress hT prev with done | more
  · exact ⟨n, bound prev, x, done⟩
  · exact (Nat.not_succ_le_self n (last (n+1) more)).elim

/-- Specialize to the paper's unit interval. Lemma 2.5 supplies the
bound from accounts and counting for each finite prefix, including
partly resolved groups. No already completed run is needed. -/
theorem Inputs.through_unit (h : A.Inputs 1) {l : Finiteness.Limits} {C Δ θ : ℝ}
    (ht : 0 < θ) (books : ∀ {n t x F s}, A.Prefix 1 n t x F s →
      ∃ b : Finiteness.Book, b.n + b.m = n ∧ b.Accounts C Δ ∧ b.Counting l θ) :
    ∃ n ≤ l.allEvents (Finiteness.frontBound l C Δ θ), ∃ x G, A.Finished 1 n x G := by
  apply h.finish zero_le_one
  intro n t x F s prev
  obtain ⟨b, e, a, cnt⟩ := books prev
  exact e.symm.trans_le (cnt.all_events a ht)

end Tracker

end FreeFlight
end PeriodicEuler
end
end
