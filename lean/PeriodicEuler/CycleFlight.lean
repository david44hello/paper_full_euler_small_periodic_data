-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Cycle

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle

open FreeFlight PrefixLink.CrossingGeometry
set_option autoImplicit false

variable {F : Scene ℕ} {v w x : Speed} {l : List ℕ} {r : Finset ℕ}
  {δ t u : ℝ} {i j : ℕ} {G : Gas} {b : State} {c ε : ℝ} {f : Data}

/-! The same integer translate works for the whole flight, even when the
chosen cut passes through a packet. The adjusted speeds are used for motion,
and the nominal speeds remain attached to the entries of the row. -/

private theorem flight_lift {a : ℝ} (ha : Int.fract a = F.site i 0) (w : Speed) :
    ∃ m : ℤ, ∀ s : ℝ, a + w i * s = ((F.withSpeeds w).track i).x s + m := by
  rw [Scene.site_zero] at ha
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp ha
  refine ⟨m, fun s => ?_⟩
  change a + w i * s = F.x i + w i * s + m
  linarith only [hm]

private theorem flight_le {a d : ℝ} (hi : i ∈ F.labels) (hj : j ∈ F.labels)
    (ha : Int.fract a = F.site i 0) (hd : Int.fract d = F.site j 0)
    (le : a ≤ d) (out : a = d → w i < w j) (ht : 0 < t)
    (free : ∀ s ∈ Ioo 0 t, ¬ ((F.withSpeeds w).arrivals s).Nonempty) :
    a + w i * t ≤ d + w j * t ∧
      (a + w i * t = d + w j * t → (i,j) ∈ (F.withSpeeds w).arrivals t) := by
  rcases le.eq_or_lt with e | lt
  · have h := add_lt_add_of_le_of_lt e.le (mul_lt_mul_of_pos_right (out e) ht)
    exact ⟨h.le, fun eq => (h.ne eq).elim⟩
  obtain ⟨m, hm⟩ := flight_lift ha w
  obtain ⟨n, hn⟩ := flight_lift hd w
  have start : ((F.withSpeeds w).track i).x 0 + m <
      ((F.withSpeeds w).track j).x 0 + n := by
    rw [← hm, ← hn]
    simpa using lt
  constructor
  · rw [hm, hn]
    exact Scene.order_to_end free hi hj ht start
  · intro eq
    have faster : w j < w i := by
      by_contra! h
      exact (add_lt_add_of_lt_of_le lt (mul_le_mul_of_nonneg_right h ht.le)).ne eq
    refine Scene.mem_arrivals.mpr ⟨hi, hj, faster, Scene.same_site.mpr ⟨m - n, ?_⟩⟩
    rw [hm, hn] at eq
    unfold Crossings.gap
    rw [Int.cast_sub]
    linarith only [eq]

/-- At a positive endpoint each equality is an actual arrival with the
faster front first. At the cut the final label precedes the initial one. -/
structure FlightPair (A : Scene ℕ) (t : ℝ) (y : Speed) (i j : ℕ) : Prop where
  left : y i ≤ y j
  right : y j ≤ y i + 1
  tie : y i = y j → (i,j) ∈ A.arrivals t
  seam : y j = y i + 1 → (j,i) ∈ A.arrivals t

theorem FlightPair.tie_faster (h : FlightPair F t x i j) (e : x i = x j) :
    F.speed j < F.speed i :=
  (Scene.mem_arrivals.mp (h.tie e)).2.2.1

theorem FlightPair.seam_faster (h : FlightPair F t x i j) (e : x j = x i + 1) :
    F.speed i < F.speed j :=
  (Scene.mem_arrivals.mp (h.seam e)).2.2.1

private theorem outgoing_lt (h : Tied v ∅ i j) : v i < v j :=
  (h.resolve_left (Finset.notMem_empty _)).2

theorem Order.flight_pairs (h : Order F v ∅ x l)
    (adj : (F.withSpeeds v).Adjustment r δ w) (ht : 0 < t)
    (free : ∀ s ∈ Ioo 0 t, ¬ ((F.withSpeeds w).arrivals s).Nonempty) :
    l.Pairwise (FlightPair (F.withSpeeds w) t (fun i => x i + w i * t)) := by
  have mem (k : ℕ) (hk : k ∈ l) : k ∈ F.labels := h.labels ▸ List.mem_toFinset.mpr hk
  refine h.pairs.imp_of_mem fun {i j} hi hj p => ?_
  have si := h.site i hi
  have sj := h.site j hj
  have wrap : Int.fract (x i + 1) = F.site i 0 := by
    simpa only [Int.cast_one] using (Int.fract_add_intCast (x i) 1).trans si
  obtain ⟨left, tie⟩ := flight_le (mem i hi) (mem j hj) si sj p.left
    (fun e => adj.order i (mem i hi) j (mem j hj) (outgoing_lt (p.tie e))) ht free
  obtain ⟨right, seam⟩ := flight_le (mem j hj) (mem i hi) sj wrap p.right
    (fun e => adj.order j (mem j hj) i (mem i hi) (outgoing_lt (p.seam e))) ht free
  rw [add_right_comm (x i) 1] at right seam
  exact ⟨left, right, tie, seam⟩

private theorem Order.moved_site (h : Order F v ∅ x l) (w : Speed) (t : ℝ)
    (i : ℕ) (hi : i ∈ l) :
    Int.fract (x i + w i * t) = ((F.withSpeeds w).move t).site i 0 := by
  obtain ⟨m, hm⟩ := flight_lift (h.site i hi) w
  rw [Scene.move_site_zero, hm, Int.fract_add_intCast]
  rfl

/-- The word and the cut persist up to and including the first group of hits. -/
theorem Order.fly (h : Order F v ∅ x l) (adj : (F.withSpeeds v).Adjustment r δ w)
    (first : (F.withSpeeds w).First t) :
    Order ((F.withSpeeds w).move t) v ((F.withSpeeds w).arrivals t)
      (fun i => x i + w i * t) l := by
  refine ⟨h.unique, h.labels, h.moved_site w t, ?_⟩
  exact (h.flight_pairs adj first.pos first.before).imp fun p =>
    ⟨p.left, p.right, fun e => Or.inl (p.tie e), fun e => Or.inl (p.seam e)⟩

/-- Strict order in a single period, including the gap across the cut,
and distinct sites on the circle, up to a clear positive horizon. -/
theorem Order.clear_strict (h : Order F v ∅ x l) (adj : (F.withSpeeds v).Adjustment r δ w)
    (ht : 0 < t) (clear : (F.withSpeeds w).Clear t) :
    l.Pairwise (fun i j => x i + w i * t < x j + w j * t ∧
      x j + w j * t < x i + w i * t + 1) ∧
    InjOn (fun i => (F.withSpeeds w).site i t) (F.labels : Set ℕ) := by
  have none := clear t ⟨ht, le_rfl⟩
  refine ⟨?_, adj.regular.separated.injective none⟩
  exact (h.flight_pairs adj ht (fun s hs => clear s ⟨hs.1, hs.2.le⟩)).imp fun p =>
    ⟨p.left.lt_of_ne fun e => none ⟨_, p.tie e⟩,
      p.right.lt_of_ne fun e => none ⟨_, p.seam e⟩⟩

theorem Order.open_flight (h : Order F v ∅ x l) (adj : (F.withSpeeds v).Adjustment r δ w)
    (first : (F.withSpeeds w).First t) (hu : u ∈ Ioo 0 t) :
    l.Pairwise (fun i j => x i + w i * u < x j + w j * u ∧
      x j + w j * u < x i + w i * u + 1) ∧
    InjOn (fun i => (F.withSpeeds w).site i u) (F.labels : Set ℕ) :=
  h.clear_strict adj hu.1 fun s hs => first.before s ⟨hs.1, hs.2.trans_lt hu.2⟩

/-- A clear partial flight may have length zero, retaining launch ties. -/
theorem Order.fly_clear (h : Order F v ∅ x l) (adj : (F.withSpeeds v).Adjustment r δ w)
    (ht : 0 ≤ t) (clear : (F.withSpeeds w).Clear t) :
    Order ((F.withSpeeds w).move t) v ∅ (fun i => x i + w i * t) l := by
  refine ⟨h.unique, h.labels, h.moved_site w t, ?_⟩
  rcases ht.eq_or_lt with e | pos
  · subst t
    simpa only [mul_zero, add_zero] using h.pairs
  exact (h.clear_strict adj pos clear).1.imp fun p =>
    ⟨p.1.le, p.2.le, fun e => (p.1.ne e).elim, fun e => (p.2.ne e).elim⟩

theorem StateRow.fly (h : StateRow G b c ε F ∅ f)
    (adj : (F.withSpeeds (nominal G c f)).Adjustment r δ w)
    (first : (F.withSpeeds w).First t) :
    StateRow G b c ε ((F.withSpeeds w).move t) ((F.withSpeeds w).arrivals t) f := by
  obtain ⟨x, l, a, ord, chain⟩ := h.cyclic
  exact ⟨⟨_, l, a, ord.fly adj first, chain⟩, h.legal, h.strength⟩

theorem StateRow.fly_clear (h : StateRow G b c ε F ∅ f)
    (adj : (F.withSpeeds (nominal G c f)).Adjustment r δ w)
    (ht : 0 ≤ t) (clear : (F.withSpeeds w).Clear t) :
    StateRow G b c ε ((F.withSpeeds w).move t) ∅ f := by
  obtain ⟨x, l, a, ord, chain⟩ := h.cyclic
  exact ⟨⟨_, l, a, ord.fly_clear adj ht clear, chain⟩, h.legal, h.strength⟩

theorem StateRow.open_flight (h : StateRow G b c ε F ∅ f)
    (adj : (F.withSpeeds (nominal G c f)).Adjustment r δ w)
    (first : (F.withSpeeds w).First t) (hu : u ∈ Ioo 0 t) :
    StateRow G b c ε ((F.withSpeeds w).move u) ∅ f ∧
    InjOn (fun i => (F.withSpeeds w).site i u) (F.labels : Set ℕ) :=
  ⟨h.fly_clear adj hu.1.le (fun s hs => first.before s ⟨hs.1, hs.2.trans_lt hu.2⟩),
    adj.regular.separated.injective (first.before u hu)⟩

/-! Fresh launch. Equality of two sites in a single period can occur at
either endpoint of the allowed lift gap. Both force strict speed order. -/

private theorem fresh_ne (p : Before v x ∅ i j)
    (same : Int.fract (x j) = Int.fract (x i)) : v i ≠ v j := by
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp same
  have lo : (0 : ℤ) ≤ m := by
    exact_mod_cast (show (0 : ℝ) ≤ m by linarith only [hm, p.left])
  have hi : m ≤ (1 : ℤ) := by
    exact_mod_cast (show (m : ℝ) ≤ 1 by linarith only [hm, p.right])
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · rw [Int.cast_zero] at hm
    exact (outgoing_lt (p.tie (sub_eq_zero.mp hm).symm)).ne
  · rw [Int.cast_one] at hm
    exact (outgoing_lt (p.seam (by linarith only [hm]))).ne.symm

/-- Fresh nominal tracks are separated before any speed adjustment. -/
theorem Order.separated (h : Order F v ∅ x l) : (F.withSpeeds v).Separated := by
  intro i hi j hj ne eq same
  have mem (k : ℕ) (hk : k ∈ F.labels) : k ∈ l :=
    List.mem_toFinset.mp (h.labels.symm ▸ hk)
  have e : Int.fract (x j) = Int.fract (x i) := by
    rw [h.site j (mem j hj), h.site i (mem i hi)]
    simpa only [Scene.site_zero, Scene.withSpeeds] using same.symm
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp (mem i hi)
  obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp (mem j hj)
  rcases lt_trichotomy a d with lt | rfl | gt
  · exact fresh_ne (List.pairwise_iff_getElem.mp h.pairs a d ha hd lt) e eq
  · exact ne rfl
  · exact fresh_ne (List.pairwise_iff_getElem.mp h.pairs d a hd ha gt) e.symm eq.symm

theorem Order.rigid_separated (h : Order F v ∅ x l) (c : ℝ) :
    ((F.withSpeeds v).restrict ((F.withSpeeds v).rigid c)).Separated :=
  fun i hi j hj => h.separated i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1

/-- Separation for the rigid subscene of the recomputed nominal launch.
This part does not need the physical speed bounds. -/
theorem StateRow.rigid_separated (h : StateRow G b c ε F ∅ f) :
    ((F.withSpeeds (nominal G c f)).restrict
      ((F.withSpeeds (nominal G c f)).rigid c)).Separated := by
  obtain ⟨_, _, _, ord, _⟩ := h.cyclic
  exact ord.rigid_separated c

variable {Ω : Set State} {J : ℝ} {p : Pending}

theorem StateRow.physical_band (h : StateRow G b c ε F p f)
    (B : LaunchSpeeds.Bounds G Ω J) (inside : Inside Ω F f) (hi : i ∈ F.labels)
    {a : Family × ℝ} (kind : (f i).kind = some a) :
    LaunchSpeeds.Band J a.1 (nominal G c f i) := by
  obtain ⟨hl, hr⟩ := inside i hi
  have legal := h.legal i hi
  rw [Entry.Legal, kind] at legal
  have fits := LaunchSpeeds.nominal_fits (f := ⟨0, (f i).left, (f i).right, a⟩)
    legal (B.strict _ hl _ hr)
  rw [nominal, Entry.nominal, kind]
  exact fits.band B hl hr

/-- Under the local speed bounds, precisely the stationary contacts and
the nonphysical fronts of speed c belong to the fixed set. -/
theorem StateRow.mem_rigid_iff (h : StateRow G b c ε F p f)
    (B : LaunchSpeeds.Bounds G Ω J) (inside : Inside Ω F f) (hc : J ≤ c)
    (hi : i ∈ F.labels) :
    i ∈ (F.withSpeeds (nominal G c f)).rigid c ↔
      (f i).kind = none ∨ ∃ s, (f i).kind = some (Family.contact, s) := by
  rw [Scene.rigid, Finset.mem_filter, and_iff_right
    (show i ∈ (F.withSpeeds (nominal G c f)).labels from hi)]
  change nominal G c f i = 0 ∨ nominal G c f i = c ↔ _
  cases kind : (f i).kind with
  | none => simp [nominal, Entry.nominal, kind]
  | some a =>
    have band := h.physical_band B inside hi kind
    obtain ⟨pos, le⟩ := B.sound _ (inside i hi).1
    rw [or_iff_left ((band.upper (pos.trans_le le)).trans_le hc).ne, band.zero_iff]
    rcases a with ⟨k, s⟩
    simp

/-- Every adjustment fixing the rigid set keeps the two prescribed speeds. -/
theorem fixed_speeds (adj : (F.withSpeeds (nominal G c f)).Adjustment
    ((F.withSpeeds (nominal G c f)).rigid c) δ w) (hi : i ∈ F.labels) :
    ((f i).kind = none → w i = c) ∧
    (∀ s, (f i).kind = some (Family.contact, s) → w i = 0) := by
  have fixed (e : nominal G c f i = 0 ∨ nominal G c f i = c) : w i = nominal G c f i :=
    adj.fixed i (Finset.mem_filter.mpr ⟨hi, e⟩)
  constructor
  · intro kind
    have e : nominal G c f i = c := by simp [nominal, Entry.nominal, kind]
    exact (fixed (Or.inr e)).trans e
  · intro s kind
    have e : nominal G c f i = 0 := by
      simp [nominal, Entry.nominal, kind, LaunchSpeeds.Front.nominal]
    exact (fixed (Or.inl e)).trans e

end Cycle
end PeriodicEuler
end
end
