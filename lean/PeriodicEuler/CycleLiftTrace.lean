-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleGaps
public import PeriodicEuler.FlightHistory

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace PeriodicEuler
namespace Cycle
open FreeFlight RunInput Localize AffineRows FlightHistory

set_option autoImplicit false

variable {F : Scene ℕ} {w v x : Speed} {p : Pending} {f : Data}
  {l : List ℕ} {a b : State} {z : ℝ}

/-! Keep the cut of the closed word while its lifts move. At an event
several successive entries may have the same position. Read through the
whole packet, including when the cut lies inside it. -/

/-- Scan a linear word up to and including the observation point. -/
def readThrough (x : Speed) (f : Data) (z : ℝ) : List ℕ → State → State
  | [], a => a
  | i :: s, a => if x i ≤ z then readThrough x f z s (f i).right else a

/-- Reduce the observation to the half-open period starting at the first
lift. The left state of the first entry already includes any final entries
one turn to its right. The empty word retains its prescribed state. -/
def chainProfile (x : Speed) (l : List ℕ) (f : Data) (a : State) : Profile := fun y =>
  match l with
  | [] => a
  | i :: s => readThrough x f (y - ⌊y - x i⌋) (i :: s) a

@[simp] theorem chainProfile_nil (x : Speed) (f : Data) (a : State) (y : ℝ) :
    chainProfile x [] f a y = a := rfl

theorem chainProfile_periodic (x : Speed) (l : List ℕ) (f : Data) (a : State) :
    Function.Periodic (chainProfile x l f a) 1 := by
  intro y
  cases l with
  | nil => rfl
  | cons i s =>
    have eq : y + 1 - (⌊y + 1 - x i⌋ : ℝ) = y - ⌊y - x i⌋ := by
      rw [add_sub_right_comm y 1 (x i), Int.floor_add_one, Int.cast_add, Int.cast_one]
      ring
    simp only [chainProfile, eq]

private theorem Chain.readThrough_sum (h : Chain f a l b) (unique : l.Nodup)
    (sorted : l.Pairwise (fun i j => x i ≤ x j)) (g : State → ℝ) (z : ℝ) :
    g (readThrough x f z l a) = g a + ∑ i ∈ l.toFinset,
      if x i ≤ z then g (f i).right - g (f i).left else 0 := by
  induction h with
  | nil => simp [readThrough]
  | @cons i s b _ ih =>
    obtain ⟨ne, rest⟩ := List.nodup_cons.mp unique
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    rw [readThrough, List.toFinset_cons, Finset.sum_insert (by simpa using ne)]
    by_cases hi : x i ≤ z
    · rw [ite_eq_left hi, ite_eq_left hi, ih rest tail]
      ring
    · rw [ite_eq_right hi, ite_eq_right hi, Finset.sum_eq_zero, zero_add, add_zero]
      intro j hj
      exact ite_eq_right fun le => hi ((first j (List.mem_toFinset.mp hj)).trans le)

private theorem level_cut {u q : ℝ} (hq : q ∈ Icc u (u+1)) (y : ℝ) :
    level q y = (⌊y-u⌋ : ℝ) + if q ≤ y - ⌊y-u⌋ then 1 else 0 := by
  have lo := Int.floor_le (y-u)
  have hi := Int.lt_floor_add_one (y-u)
  unfold level
  split
  · have eq : ⌊y-q⌋ = ⌊y-u⌋ := Int.floor_eq_iff.mpr
      ⟨by linarith, by linarith only [hi, hq.1]⟩
    rw [eq]
  · have eq : ⌊y-q⌋ = ⌊y-u⌋ - 1 := Int.floor_eq_iff.mpr (by
      push_cast
      constructor <;> linarith [hq.2])
    rw [eq, Int.cast_sub, Int.cast_one]
    ring

/-- At any cut, the common integer part of the levels multiplies the
total jump, which vanishes. This formula also holds at every jump site. -/
theorem Chain.level_sum (h : Chain f a l a) (unique : l.Nodup)
    (pairs : l.Pairwise (fun i j => x i ≤ x j ∧ x j ≤ x i + 1))
    (g : State → ℝ) (y : ℝ) :
    g (chainProfile x l f a y) = g a +
      ∑ i ∈ l.toFinset, level (x i) y * (g (f i).right - g (f i).left) := by
  cases l with
  | nil => simp [chainProfile]
  | cons i s =>
    have bounds (k : ℕ) (hk : k ∈ i :: s) : x k ∈ Icc (x i) (x i + 1) := by
      rcases List.mem_cons.mp hk with rfl | mem
      · exact ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
      exact (List.pairwise_cons.mp pairs).1 k mem
    rw [chainProfile, h.readThrough_sum unique (pairs.imp fun e => e.1) g]
    have cancel (r : ℝ) : (⌊y - x i⌋ : ℝ) *
        (∑ k ∈ (i :: s).toFinset, (g (f k).right - g (f k).left)) + r = r := by
      rw [h.telescope unique g, sub_self, mul_zero, zero_add]
    congr 1
    refine (cancel _).symm.trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [level_cut (bounds k (List.mem_toFinset.mp hk)) y, add_mul]
    split <;> simp

private theorem readThrough_last {i : ℕ} {s : List ℕ}
    (sorted : (i :: s).Pairwise (fun k j => x k ≤ x j)) (hi : x i ≤ z)
    (f : Data) (a : State) :
    ∃ j ∈ i :: s, x j ≤ z ∧ readThrough x f z (i :: s) a = (f j).right ∧
      ∀ k ∈ i :: s, x k ≤ z → x k ≤ x j := by
  induction s generalizing i a with
  | nil => exact ⟨i, by simp, hi, by simp [readThrough, hi], by simp⟩
  | cons k s ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    rw [readThrough, ite_eq_left hi]
    by_cases hk : x k ≤ z
    · obtain ⟨j, hj, le, eq, last⟩ := ih tail hk (f i).right
      refine ⟨j, List.mem_cons_of_mem _ hj, le, eq, ?_⟩
      intro d hd hd'
      rcases List.mem_cons.mp hd with rfl | mem
      · exact first _ hj
      exact last _ mem hd'
    refine ⟨i, List.mem_cons_self, hi, by rw [readThrough, ite_eq_right hk], ?_⟩
    intro d hd hd'
    rcases List.mem_cons.mp hd with rfl | mem
    · exact le_rfl
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (hk hd').elim
    exact (hk (((List.pairwise_cons.mp tail).1 d mem).trans hd')).elim

/-- The scan always selects a geometric predecessor. Its position in the
word fixes the right state even if other predecessors share its site. -/
theorem Order.chainProfile_prev (ord : Order F w p x l) (ne : F.labels.Nonempty)
    (f : Data) (a : State) (y : ℝ) :
    ∃ j u, Prev F y j u ∧ chainProfile x l f a y = (f j).right := by
  cases l with
  | nil => simp [← ord.labels] at ne
  | cons i s =>
    let m := ⌊y - x i⌋
    have lo : x i ≤ y - m := by unfold m; linarith only [Int.floor_le (y - x i)]
    obtain ⟨j, hj, le, eq, last⟩ :=
      readThrough_last (ord.pairs.imp fun e => e.left) lo f a
    refine ⟨j, x j + m, ⟨ord.labels ▸ List.mem_toFinset.mpr hj,
      by rw [Int.fract_add_intCast, ord.site j hj], by linarith only [le], ?_⟩, eq⟩
    intro k hk t ht hty
    have mem : k ∈ i :: s := by rw [← List.mem_toFinset, ord.labels]; exact hk
    have bounds : x i ≤ x k ∧ x k ≤ x i + 1 := by
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
      have e := (List.pairwise_cons.mp ord.pairs).1 k later
      exact ⟨e.left, e.right⟩
    obtain ⟨n, hn⟩ := Int.fract_eq_fract.mp (ht.trans (ord.site k mem).symm)
    have nle : n ≤ m := Int.le_floor.mpr (by linarith only [hn, hty, bounds.1])
    rcases nle.eq_or_lt with rfl | lt
    · linarith only [hn, last k mem (by linarith only [hn, hty])]
    have step : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
    linarith only [hn, bounds.2, step, last i List.mem_cons_self lo]

theorem Order.chainProfile_eq (ord : Order F w p x l)
    (d : InjOn (fun k => F.site k 0) (F.labels : Set ℕ)) (f : Data) (a : State) :
    chainProfile x l f a = gapProfile F f a := by
  funext y
  rcases F.labels.eq_empty_or_nonempty with empty | ne
  · have nil : l = [] := by simpa using ord.labels.trans empty
    rw [nil, gapProfile_empty empty, chainProfile_nil]
  obtain ⟨j, u, prev, eq⟩ := ord.chainProfile_prev ne f a y
  exact eq.trans (prev.read d).symm

/-- Replacing one ordered lift by its representative in (0,1] removes
exactly the level at zero, independently of the subsequent displacement. -/
private theorem level_periodLift {u q : ℝ} (same : Int.fract u = Int.fract q)
    (d y : ℝ) :
    level (u+d) y = level u 0 + level (periodLift (q : Circle) + d) y := by
  let b := periodLift (q : Circle)
  have coe : (b : Circle) = (q : Circle) := AddCircle.coe_equivIoc (a := 0)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at coe
  obtain ⟨n, hn⟩ := coe
  have hb : Int.fract b = Int.fract q :=
    Int.fract_eq_fract.mpr ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn.symm⟩
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp (hb.trans same.symm)
  have shift (v z : ℝ) : level (u+v) z = (m : ℝ) + level (b+v) z := by
    have eq : z - (u+v) = z - (b+v) + m := by linarith only [hm]
    rw [level, eq, Int.floor_add_intCast, Int.cast_add, level]
    ring
  have mem : b ∈ Ioc (0 : ℝ) 1 := periodLift_mem _
  have zero : level b 0 = 0 := by
    rw [level_cut (u := 0) (by simpa using Ioc_subset_Icc_self mem)]
    simp [mem.1.not_ge]
  have origin := shift 0 0
  rw [add_zero, add_zero, zero, add_zero] at origin
  rw [origin, shift]

/-- Transport a closed word from the reference row to a second weakly
ordered set of lifts. Ties are allowed at either time. -/
theorem Order.liftTrace_of_motion {q : Row} {z : Speed} {h : ℝ}
    (ord : Order F w p x l) (path : Chain f a l a) (r : GapRow F f q)
    (motion : ∀ i ∈ l, z i = x i + h * F.speed i)
    (pairs : l.Pairwise (fun i j => z i ≤ z j ∧ z j ≤ z i + 1)) :
    LiftTrace (chainProfile z l f a) (chainProfile x l f a 0) q h := by
  intro g
  refine Filter.Eventually.of_forall fun y => ?_
  rw [path.level_sum ord.unique pairs g,
    path.level_sum ord.unique (ord.pairs.imp fun e => ⟨e.left, e.right⟩) g,
    ord.labels, add_assoc]
  simp only [Drift.position, r.site, r.speed, r.right, r.left]
  rw [r.sum (fun i => level (periodLift (F.x i : Circle) + h * F.speed i) y *
    (g (f i).right - g (f i).left)), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have mem : i ∈ l := by rw [← List.mem_toFinset, ord.labels]; exact hi
  have site := ord.site i mem
  rw [Scene.site_zero] at site
  rw [motion i mem, level_periodLift site, add_mul]

variable {G : Gas} {base : State} {L : LineSolver G base}
  {r : Finset ℕ} {δ Δ τ t : ℝ}

/-- Both possible landings preserve the weak order. Before landing every
site is distinct, including when the launch had ties. -/
private theorem Order.flight_slices (ord : Order F w ∅ x l)
    (adj : (F.withSpeeds w).Adjustment r δ v) (pos : 0 < Δ)
    (free : ∀ s ∈ Ioo 0 Δ, ¬ ((F.withSpeeds v).arrivals s).Nonempty) :
    (∃ p, Order ((F.withSpeeds v).move Δ) w p (fun i => x i + v i * Δ) l) ∧
    ∀ s ∈ Ioo 0 Δ, InjOn (fun i => (F.withSpeeds v).site i s) (F.labels : Set ℕ) := by
  by_cases hit : ((F.withSpeeds v).arrivals Δ).Nonempty
  · have first : (F.withSpeeds v).First Δ := ⟨pos, hit, free⟩
    exact ⟨⟨_, ord.fly adj first⟩, fun _ hs => (ord.open_flight adj first hs).2⟩
  have clear : (F.withSpeeds v).Clear Δ := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | lt
    · exact hit
    exact free s ⟨hs.1, lt⟩
  exact ⟨⟨_, ord.fly_clear adj pos.le clear⟩, fun _ hs =>
    (ord.clear_strict adj hs.1 fun u hu => clear u ⟨hu.1, hu.2.trans hs.2.le⟩).2⟩

/-- Read an interior slice of the moving word as the actual gap profile. -/
theorem Order.chainProfile_open (ord : Order F w ∅ x l)
    (adj : (F.withSpeeds w).Adjustment r δ v)
    (free : ∀ s ∈ Ioo 0 Δ, ¬ ((F.withSpeeds v).arrivals s).Nonempty)
    (ht : t ∈ Ioo 0 Δ) (f : Data) (a : State) :
    chainProfile (fun i => x i + v i * t) l f a = gapFlow (F.withSpeeds v) f a t := by
  have atTime := ord.fly_clear adj ht.1.le (fun s hs => free s ⟨hs.1, hs.2.trans_lt ht.2⟩)
  apply atTime.chainProfile_eq
  simp only [Scene.move_site_zero]
  exact (ord.flight_slices adj (ht.1.trans ht.2) free).2 t ht

/-- A single normalized interior row represents the whole closed flight.
At launch and landing the ordered scan traverses tied fronts together.
The hypothesis on arrivals is supplied by either a first hit or a clear
horizon, and also permits a flight with no labels. -/
theorem Order.liftTrace_closed (ord : Order F w ∅ x l) (path : Chain f a l a)
    (adj : (F.withSpeeds w).Adjustment r δ v)
    (free : ∀ s ∈ Ioo 0 Δ, ¬ ((F.withSpeeds v).arrivals s).Nonempty)
    (mid : τ ∈ Ioo 0 Δ) (models : LineFans L) (R : ℝ) (t : ℝ) (ht : t ∈ Icc 0 Δ) :
    LiftTrace (chainProfile (fun i => x i + v i * t) l f a)
      (gapFlow (F.withSpeeds v) f a τ 0)
      (gapRow models R ((F.withSpeeds v).move τ) f) (t-τ) := by
  have atMid := ord.fly_clear adj mid.1.le (fun s hs => free s ⟨hs.1, hs.2.trans_lt mid.2⟩)
  rw [← ord.chainProfile_open adj free mid f a]
  refine atMid.liftTrace_of_motion path (gapLabels models R _ f) ?_ ?_
  · intro i _
    change x i + v i * t = x i + v i * τ + (t-τ) * v i
    ring
  rcases ht.2.eq_or_lt with rfl | lt
  · obtain ⟨_, land⟩ := (ord.flight_slices adj (mid.1.trans mid.2) free).1
    exact land.pairs.imp fun e => ⟨e.left, e.right⟩
  have atTime := ord.fly_clear adj ht.1 (fun s hs => free s ⟨hs.1, hs.2.trans_lt lt⟩)
  exact atTime.pairs.imp fun e => ⟨e.left, e.right⟩

/-- On the open flight both profiles are the scene's own gap readouts. -/
theorem Order.liftTrace_open (ord : Order F w ∅ x l) (path : Chain f a l a)
    (adj : (F.withSpeeds w).Adjustment r δ v)
    (free : ∀ s ∈ Ioo 0 Δ, ¬ ((F.withSpeeds v).arrivals s).Nonempty)
    (mid : τ ∈ Ioo 0 Δ) (models : LineFans L) (R : ℝ) (t : ℝ) (ht : t ∈ Ioo 0 Δ) :
    LiftTrace (gapFlow (F.withSpeeds v) f a t)
      (gapFlow (F.withSpeeds v) f a τ 0)
      (gapRow models R ((F.withSpeeds v).move τ) f) (t-τ) := by
  rw [← ord.chainProfile_open adj free ht f a]
  exact ord.liftTrace_closed path adj free mid models R t (Ioo_subset_Icc_self ht)

/-- Choose the midpoint once. This supplies both event profiles and the
actual open-flight trace with exactly the same row and constant. -/
theorem Order.exists_liftTrace (ord : Order F w ∅ x l) (path : Chain f a l a)
    (adj : (F.withSpeeds w).Adjustment r δ v) (pos : 0 < Δ)
    (free : ∀ s ∈ Ioo 0 Δ, ¬ ((F.withSpeeds v).arrivals s).Nonempty)
    (models : LineFans L) (R : ℝ) :
    ∃ τ ∈ Ioo 0 Δ,
      let trace := fun (t : ℝ) (U : Profile) => LiftTrace U (gapFlow (F.withSpeeds v) f a τ 0)
        (gapRow models R ((F.withSpeeds v).move τ) f) (t-τ)
      trace 0 (chainProfile x l f a) ∧
      (∀ t ∈ Ioo 0 Δ, trace t (gapFlow (F.withSpeeds v) f a t)) ∧
      trace Δ (chainProfile (fun i => x i + v i * Δ) l f a) := by
  have mid : Δ / 2 ∈ Ioo 0 Δ := ⟨half_pos pos, half_lt_self pos⟩
  have closed := ord.liftTrace_closed path adj free mid models R
  refine ⟨_, mid, ?_, ord.liftTrace_open path adj free mid models R, closed Δ ⟨pos.le, le_rfl⟩⟩
  simpa only [mul_zero, add_zero] using closed 0 ⟨le_rfl, pos.le⟩

end Cycle
end PeriodicEuler
end
end
