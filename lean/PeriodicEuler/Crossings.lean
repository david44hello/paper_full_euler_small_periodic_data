-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Analysis

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Crossings

set_option autoImplicit false

/-! Lemma 2.3. Orient the covering line so G moves left relative to F.
A motion interval counts all meetings in (0,T], with the strengths on
that interval. Thus at its last instant the potential already includes
the unit jump for each arriving pair, still at its incoming strengths.
Local replacements then account for changes of strength at fixed position.
Several replacements at the same time need no intermediate motion. -/

/-- The periodic sawtooth with value 1 at the integers. -/
def saw (y : ℝ) : ℝ := y - ⌈y⌉ + 1

theorem saw_add_int (y : ℝ) (k : ℤ) : saw (y + k) = saw y := by
  rw [saw, saw, Int.ceil_add_intCast, Int.cast_add]
  ring

theorem saw_periodic : Function.Periodic saw 1 := by
  intro y
  simpa using saw_add_int y 1

theorem saw_on_unit {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) : saw y = y := by
  have he : ⌈y⌉ = 1 := Int.ceil_eq_iff.mpr (by simpa using hy)
  simp [saw, he]

@[simp] theorem saw_zero : saw 0 = 1 := by simp [saw]

@[simp] theorem saw_int (k : ℤ) : saw (k : ℝ) = 1 := by simp [saw]

theorem saw_bounds (y : ℝ) : 0 < saw y ∧ saw y ≤ 1 := by
  have h := Int.ceil_eq_iff.mp (rfl : ⌈y⌉ = ⌈y⌉)
  unfold saw
  constructor <;> linarith

/-- Integer translates crossed as a separation falls from a to b. -/
def levels (a b : ℝ) : Finset ℤ := Finset.Ico ⌈b⌉ ⌈a⌉

theorem mem_levels {a b : ℝ} {k : ℤ} :
    k ∈ levels a b ↔ b ≤ (k : ℝ) ∧ (k : ℝ) < a := by
  rw [levels, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]

/-- Exact variation, including every jump even during a multi-period flight. -/
theorem saw_balance {a b : ℝ} (h : b ≤ a) :
    saw a + (levels a b).card = saw b + (a - b) := by
  have hc : ((levels a b).card : ℝ) = (⌈a⌉ : ℝ) - ⌈b⌉ := by
    have hz : ((levels a b).card : ℤ) = ⌈a⌉ - ⌈b⌉ :=
      Int.card_Ico_of_le _ _ (Int.ceil_mono h)
    exact_mod_cast hz
  rw [hc, saw, saw]
  ring

variable {c C T F G : ℝ} {y : ℝ → ℝ}

/-- Relative motion of a lifted separation y = x_g - x_f. Secant bounds
also allow the test curve to have corners. -/
structure Relative (c C T : ℝ) (y : ℝ → ℝ) : Prop where
  continuous : ContinuousOn y (Set.Icc 0 T)
  speed : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T →
    c * (t - s) ≤ y s - y t ∧ y s - y t ≤ C * (t - s)

theorem Relative.of_deriv {v : ℝ → ℝ} (h : ContinuousOn y (Set.Icc 0 T))
    (hd : ∀ t ∈ Set.Ioo 0 T, HasDerivAt y (v t) t)
    (hv : ∀ t ∈ Set.Ioo 0 T, c ≤ -v t ∧ -v t ≤ C) : Relative c C T y := by
  refine ⟨h, ?_⟩
  intro s t hs hst ht
  have sub : Set.Ioo s t ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo hs ht
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope y v hst
    (h.mono (Set.Icc_subset_Icc hs ht)) (fun z hz => hd z (sub hz))
  have hp := sub_pos.mpr hst
  have eq := (eq_div_iff hp.ne').mp he
  obtain ⟨hl, hr⟩ := hv u (sub hu)
  constructor <;> linarith only [eq, mul_le_mul_of_nonneg_right hl hp.le,
    mul_le_mul_of_nonneg_right hr hp.le]

theorem Relative.affine (xf xg vf vg : ℝ) (hl : c ≤ vf - vg) (hr : vf - vg ≤ C) :
    Relative c C T (fun t => (xg + vg * t) - (xf + vf * t)) := by
  refine ⟨by fun_prop, ?_⟩
  intro s t _ hst _
  have hp := (sub_pos.mpr hst).le
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hl hp,
    mul_le_mul_of_nonneg_right hr hp]

theorem Relative.strictAnti (h : Relative c C T y) (hc : 0 < c) :
    StrictAntiOn y (Set.Icc 0 T) := by
  intro s hs t ht hst
  exact sub_pos.mp ((mul_pos hc (sub_pos.mpr hst)).trans_le (h.speed s t hs.1 hst ht.2).1)

/-- Counted translates correspond exactly to individual crossing times. -/
theorem Relative.crossing_iff (h : Relative c C T y) (hc : 0 < c) (hT : 0 ≤ T) (k : ℤ) :
    k ∈ levels (y 0) (y T) ↔ ∃! t, t ∈ Set.Ioc 0 T ∧ y t = (k : ℝ) := by
  rw [mem_levels]
  have ha := h.strictAnti hc
  constructor
  · intro hk
    obtain ⟨t, ht, he⟩ := intermediate_value_Ioc' hT h.continuous hk
    refine ⟨t, ⟨ht, he⟩, ?_⟩
    rintro u ⟨hu, eu⟩
    exact ha.injOn (Set.Ioc_subset_Icc_self hu) (Set.Ioc_subset_Icc_self ht) (eu.trans he.symm)
  · rintro ⟨t, ⟨ht, he⟩, _⟩
    rw [← he]
    have ht' := Set.Ioc_subset_Icc_self ht
    exact ⟨ha.antitoneOn ht' ⟨hT, le_rfl⟩ ht.2, ha ⟨le_rfl, hT⟩ ht' ht.1⟩

/-- All actual times of coincidence on the circle during a motion. -/
def meetingTimes (T : ℝ) (y : ℝ → ℝ) : Set ℝ :=
  {t | t ∈ Set.Ioc 0 T ∧ ∃ k : ℤ, y t = k}

theorem Relative.meetings_bij (h : Relative c C T y) (hc : 0 < c) (hT : 0 ≤ T) :
    Set.BijOn (fun t => ⌈y t⌉) (meetingTimes T y) (levels (y 0) (y T) : Set ℤ) := by
  have ha := h.strictAnti hc
  refine ⟨?_, ?_, ?_⟩
  · rintro t ⟨ht, k, hk⟩
    simp only [Finset.mem_coe, hk, Int.ceil_intCast, h.crossing_iff hc hT]
    exact ⟨t, ⟨ht, hk⟩, fun _ hu =>
      ha.injOn (Set.Ioc_subset_Icc_self hu.1) (Set.Ioc_subset_Icc_self ht) (hu.2.trans hk.symm)⟩
  · rintro t ⟨ht, k, hk⟩ u ⟨hu, l, hl⟩ he
    simp only [hk, hl, Int.ceil_intCast] at he
    exact ha.injOn (Set.Ioc_subset_Icc_self ht) (Set.Ioc_subset_Icc_self hu)
      (by rw [hk, hl, he])
  · intro k hk
    obtain ⟨t, ⟨ht, he⟩, _⟩ := (h.crossing_iff hc hT k).mp hk
    exact ⟨t, ⟨ht, k, he⟩, by simp [he]⟩

theorem Relative.meetings_finite (h : Relative c C T y) (hc : 0 < c) (hT : 0 ≤ T) :
    (meetingTimes T y).Finite :=
  (h.meetings_bij hc hT).finite_iff_finite.mpr (Finset.finite_toSet _)

theorem Relative.count (h : Relative c C T y) (hc : 0 < c) (hT : 0 ≤ T) :
    (meetingTimes T y).ncard = (levels (y 0) (y T)).card :=
  (h.meetings_bij hc hT).ncard_eq.trans (Set.ncard_coe_finset _)

theorem Relative.rate (h : Relative c C T y) (hc : 0 < c) (hT : 0 ≤ T) :
    saw (y 0) + (levels (y 0) (y T)).card ≤ saw (y T) + C * T := by
  rcases hT.eq_or_lt with he | ht
  · subst T
    simp [levels]
  obtain ⟨hl, hr⟩ := h.speed 0 T le_rfl ht le_rfl
  rw [saw_balance (sub_nonneg.mp ((mul_pos hc (sub_pos.mpr ht)).le.trans hl))]
  exact add_le_add le_rfl (by simpa using hr)

section Lists

variable {α β : Type*}

/-- Sum over the Cartesian product, retaining multiplicities. -/
def pairs (s : List α) (t : List β) (w : α → β → ℝ) : ℝ :=
  (s.map fun a => (t.map (w a)).sum).sum

theorem pairs_le {s : List α} {t : List β} {w v : α → β → ℝ}
    (h : ∀ a ∈ s, ∀ b ∈ t, w a b ≤ v a b) : pairs s t w ≤ pairs s t v :=
  List.sum_le_sum fun a ha => List.sum_le_sum (h a ha)

theorem pairs_add (s : List α) (t : List β) (w v : α → β → ℝ) :
    pairs s t (fun a b => w a b + v a b) = pairs s t w + pairs s t v := by
  simp only [pairs, List.sum_map_add]

theorem pairs_product (s : List α) (t : List β) (f : α → ℝ) (g : β → ℝ) :
    pairs s t (fun a b => f a * g b) = (s.map f).sum * (t.map g).sum := by
  simp only [pairs, List.sum_map_mul_left, List.sum_map_mul_right]

theorem pairs_scale (s : List α) (t : List β) (w : α → β → ℝ) (r : ℝ) :
    pairs s t (fun a b => w a b * r) = pairs s t w * r := by
  simp only [pairs, List.sum_map_mul_right]

theorem pairs_perm {s s' : List α} {t t' : List β} (hs : s.Perm s') (ht : t.Perm t')
    (w : α → β → ℝ) : pairs s t w = pairs s' t' w := by
  unfold pairs
  rw [(hs.map _).sum_eq]
  exact congrArg List.sum (List.map_congr_left fun a _ => (ht.map (w a)).sum_eq)

end Lists

/-- One representative on the line, with signed front strength. -/
structure Front where
  x : ℝ
  σ : ℝ

def Front.weight (f : Front) : ℝ := |f.σ|

def mass (s : List Front) : ℝ := (s.map Front.weight).sum

theorem mass_nonneg (s : List Front) : 0 ≤ mass s := by
  induction s with
  | nil => simp [mass]
  | cons f s ih => exact add_nonneg (abs_nonneg f.σ) ih

def kernel (f g : Front) : ℝ := f.weight * g.weight * saw (g.x - f.x)

def H (s t : List Front) : ℝ := pairs s t kernel

theorem H_bounds (s t : List Front) : 0 ≤ H s t ∧ H s t ≤ mass s * mass t := by
  constructor
  · have h : pairs s t (fun _ _ => 0) ≤ H s t := by
      apply pairs_le
      intro f _ g _
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (saw_bounds _).1.le
    simpa [pairs] using h
  · rw [mass, mass, ← pairs_product]
    apply pairs_le
    intro f _ g _
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (saw_bounds _).2

def Front.rep (f : Front) : Front := ⟨Int.fract f.x, f.σ⟩

theorem kernel_rep (f g : Front) : kernel f.rep g.rep = kernel f g := by
  have eq : g.rep.x - f.rep.x = g.x - f.x + (↑(⌊f.x⌋ - ⌊g.x⌋) : ℝ) := by
    simp only [Front.rep, Int.fract, Int.cast_sub]
    ring
  rw [kernel, kernel, eq, saw_add_int]
  rfl

theorem H_rep (s t : List Front) : H (s.map Front.rep) (t.map Front.rep) = H s t := by
  simp only [H, pairs, List.map_map, Function.comp_def, kernel_rep]

/-- Lists may be reordered and each representative translated independently. -/
def Same (s t : List Front) : Prop := (s.map Front.rep).Perm (t.map Front.rep)

theorem H_same {s t s' t' : List Front} (hs : Same s s') (ht : Same t t') :
    H s t = H s' t' := by
  rw [← H_rep s t, ← H_rep s' t']
  exact pairs_perm hs ht kernel

theorem H_append_left (s r t : List Front) : H (s ++ r) t = H s t + H r t := by
  simp only [H, pairs, List.map_append, List.sum_append]

theorem H_append_right (s t r : List Front) : H s (t ++ r) = H s t + H s r := by
  simp only [H, pairs, List.map_append, List.sum_append, List.sum_map_add]

/-- One path of constant strength during a motion interval. -/
structure Track where
  x : ℝ → ℝ
  σ : ℝ

def snapshot (t : ℝ) (f : Track) : Front := ⟨f.x t, f.σ⟩

def gap (f g : Track) (t : ℝ) : ℝ := g.x t - f.x t

def Speeds (c C T : ℝ) (s t : List Track) : Prop :=
  ∀ f ∈ s, ∀ g ∈ t, Relative c C T (gap f g)

def pairCross (T : ℝ) (f g : Track) : ℝ :=
  |f.σ| * |g.σ| * (meetingTimes T (gap f g)).ncard

def crossingsDuring (T : ℝ) (s t : List Track) : ℝ := pairs s t (pairCross T)

/-- The full list estimate for motion, retaining the crossing credit. -/
theorem motion_rate {s t : List Track} (hc : 0 < c) (hT : 0 ≤ T) (hv : Speeds c C T s t) :
    H (s.map (snapshot 0)) (t.map (snapshot 0)) + crossingsDuring T s t ≤
      H (s.map (snapshot T)) (t.map (snapshot T)) +
        mass (s.map (snapshot 0)) * mass (t.map (snapshot 0)) * (C * T) := by
  have h := pairs_le (s := s) (t := t)
    (w := fun f g => kernel (snapshot 0 f) (snapshot 0 g) + pairCross T f g)
    (v := fun f g => kernel (snapshot T f) (snapshot T g) + |f.σ| * |g.σ| * (C * T))
    (by
      intro f hf g hg
      have hr := mul_le_mul_of_nonneg_left ((hv f hf g hg).rate hc hT)
        (mul_nonneg (abs_nonneg f.σ) (abs_nonneg g.σ))
      rw [mul_add, mul_add] at hr
      rw [pairCross, (hv f hf g hg).count hc hT]
      exact hr)
  rw [pairs_add, pairs_add, pairs_scale, pairs_product] at h
  simpa only [H, crossingsDuring, pairs, mass, List.map_map, Function.comp_def,
    Front.weight, snapshot] using h

/-- On a short last motion into a unit curve, each arriving front
contributes its full strength, also when several arrive simultaneously. -/
theorem curve_arrivals {s : List Track} (curve : ℝ → ℝ) (hc : 0 < c) (hT : 0 < T)
    (hshort : C * T ≤ 1) (hv : Speeds c C T s [⟨curve, 1⟩])
    (meet : ∀ f ∈ s, ∃ k : ℤ, curve T - f.x T = k) :
    crossingsDuring T s [⟨curve, 1⟩] = mass (s.map (snapshot T)) := by
  simp only [crossingsDuring, pairs, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, mass, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro f hf
  let g : Track := ⟨curve, 1⟩
  have hr := hv f hf g (by simp [g])
  obtain ⟨k, hk⟩ := meet f hf
  have he : gap f g T = k := hk
  have h := hr.speed 0 T le_rfl hT le_rfl
  have ha : ⌈gap f g 0⌉ = k + 1 := by
    apply Int.ceil_eq_iff.mpr
    rw [Int.cast_add, Int.cast_one]
    constructor <;> linarith only [h, he, hshort, mul_pos hc hT]
  have hn : (meetingTimes T (gap f g)).ncard = 1 := by
    rw [hr.count hc hT.le, levels, ha, he, Int.ceil_intCast, Int.card_Ico]
    simp
  change |f.σ| * |(1 : ℝ)| * (meetingTimes T (gap f g)).ncard = |f.σ|
  simp [hn]

/-! A packet is a list of fronts at the event point. A packet may be
empty on either side of a replacement, allowing births and exits. -/

def packet (x : ℝ) (u : List ℝ) : List Front := u.map fun a => ⟨x, a⟩

def strength (u : List ℝ) : ℝ := (u.map abs).sum

def unitAt (x : ℝ) : Front := ⟨x, 1⟩

theorem mass_packet (x : ℝ) (u : List ℝ) : mass (packet x u) = strength u := by
  simp only [mass, packet, strength, List.map_map, Function.comp_def, Front.weight]

theorem strength_nonneg (u : List ℝ) : 0 ≤ strength u := by
  rw [← mass_packet 0]
  apply mass_nonneg

@[simp] theorem mass_unitAt (x : ℝ) : mass [unitAt x] = 1 := by
  simp [mass, Front.weight, unitAt]

theorem H_packet_left (x : ℝ) (u : List ℝ) (t : List Front) :
    H (packet x u) t = strength u * H [unitAt x] t := by
  have hk (a : ℝ) : kernel ⟨x, a⟩ = fun g => |a| * kernel (unitAt x) g := by
    funext g
    simp [kernel, Front.weight, unitAt, mul_assoc]
  simp only [H, pairs, packet, List.map_map, Function.comp_def, hk, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.sum_map_mul_left,
    List.sum_map_mul_right, strength]

theorem H_packet_right (x : ℝ) (s : List Front) (v : List ℝ) :
    H s (packet x v) = strength v * H s [unitAt x] := by
  have hk (f : Front) (a : ℝ) : kernel f ⟨x, a⟩ = |a| * kernel f (unitAt x) := by
    simp [kernel, Front.weight, unitAt, mul_assoc, mul_left_comm]
  simp only [H, pairs, packet, List.map_map, Function.comp_def, hk, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.sum_map_mul_right,
    List.sum_map_mul_left, strength]

/-- The mutual term is precisely the product of the two total strengths.
For a unit curve all simultaneous arrivals contribute their sum. -/
theorem H_packets (x : ℝ) (u v : List ℝ) :
    H (packet x u) (packet x v) = strength u * strength v := by
  rw [H_packet_left, H_packet_right]
  simp [H, pairs, unitAt, kernel, Front.weight]

theorem H_split (x : ℝ) (u v : List ℝ) (s t : List Front) :
    H (packet x u ++ s) (packet x v ++ t) =
      strength u * strength v + strength u * H [unitAt x] t +
      strength v * H s [unitAt x] + H s t := by
  rw [H_append_left, H_append_right, H_append_right, H_packets, H_packet_left,
    H_packet_right, ← add_assoc]

def decrease (a b : ℝ) : ℝ := max (a - b) 0

theorem decrease_nonneg (a b : ℝ) : 0 ≤ decrease a b := le_max_right _ _

/-- Loss on the crossing pair itself, including complete disappearance. -/
theorem product_loss {a b a' b' : ℝ} (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    a * b ≤ a' * b' + b * decrease a a' + a * decrease b b' := by
  have ha : a - decrease a a' ≤ a' := by
    linarith only [show a - a' ≤ decrease a a' from le_max_left _ _]
  have hd : b - decrease b b' ≤ b' := by
    linarith only [show b - b' ≤ decrease b b' from le_max_left _ _]
  have hn : 0 ≤ b - decrease b b' := sub_nonneg.mpr (max_le (sub_le_self _ hb') hb)
  linarith only [mul_le_mul ha hd hn ha', mul_nonneg (decrease_nonneg a a')
    (decrease_nonneg b b')]

/-- A packet paired with unchanged fronts has a coefficient in [0,R].
Increases and births can only help. -/
theorem spectator_loss (a b : ℝ) {w R : ℝ} (hw : 0 ≤ w) (hr : w ≤ R) :
    a * w ≤ b * w + R * decrease a b := by
  have h : a - b ≤ decrease a b := le_max_left _ _
  linarith only [mul_le_mul_of_nonneg_right h hw,
    mul_le_mul_of_nonneg_right hr (decrease_nonneg a b)]

structure Change where
  incoming : List ℝ
  outgoing : List ℝ
  rest : List Front

def Change.before (d : Change) (x : ℝ) := packet x d.incoming ++ d.rest

def Change.after (d : Change) (x : ℝ) := packet x d.outgoing ++ d.rest

def Change.loss (d : Change) := decrease (strength d.incoming) (strength d.outgoing)

theorem Change.exit_loss (d : Change) (h : d.outgoing = []) :
    d.loss = strength d.incoming := by
  have he : strength d.outgoing = 0 := by simp [strength, h]
  rw [loss, decrease, he, sub_zero, max_eq_left (strength_nonneg _)]

theorem Change.mass_before (d : Change) (x : ℝ) :
    mass (d.before x) = strength d.incoming + mass d.rest := by
  rw [← mass_packet x]
  simp only [before, mass, List.map_append, List.sum_append]

theorem Change.mass_after (d : Change) (x : ℝ) :
    mass (d.after x) = strength d.outgoing + mass d.rest := by
  rw [← mass_packet x]
  simp only [after, mass, List.map_append, List.sum_append]

/-- Combine the mutual and spectator terms. The two sets of partners
are disjoint, so each decrease is charged at most once against the full
opposite mass. This gives a slightly stronger constant than Lemma 2.3. -/
theorem interaction_loss (x : ℝ) (f g : Change) (hf : mass (f.before x) ≤ F)
    (hg : mass (g.before x) ≤ G) :
    H (f.before x) (g.before x) ≤ H (f.after x) (g.after x) + G * f.loss + F * g.loss := by
  have hprod := product_loss (a := strength f.incoming) (strength_nonneg g.incoming)
    (strength_nonneg f.outgoing) (strength_nonneg g.outgoing)
  obtain ⟨hf₀, hf₁⟩ := H_bounds [unitAt x] g.rest
  obtain ⟨hg₀, hg₁⟩ := H_bounds f.rest [unitAt x]
  rw [mass_unitAt, one_mul] at hf₁
  rw [mass_unitAt, mul_one] at hg₁
  have hfs := spectator_loss (strength f.incoming) (strength f.outgoing) hf₀ hf₁
  have hgs := spectator_loss (strength g.incoming) (strength g.outgoing) hg₀ hg₁
  rw [Change.mass_before] at hf hg
  unfold Change.before Change.after Change.loss
  rw [H_split, H_split]
  linarith only [hprod, hfs, hgs, mul_le_mul_of_nonneg_right hg
    (decrease_nonneg (strength f.incoming) (strength f.outgoing)),
    mul_le_mul_of_nonneg_right hf (decrease_nonneg (strength g.incoming) (strength g.outgoing))]

/-! Finite trajectories. Adjacent steps are joined by equality of the
two lists modulo independent translations and permutations. -/

structure Config where
  fs : List Front
  gs : List Front

def Config.value (p : Config) := H p.fs p.gs

def Config.Matches (p q : Config) : Prop := Same p.fs q.fs ∧ Same p.gs q.gs

def Config.Bounded (p : Config) (F G : ℝ) : Prop := mass p.fs ≤ F ∧ mass p.gs ≤ G

theorem Config.bounds {p : Config} (h : p.Bounded F G) : 0 ≤ p.value ∧ p.value ≤ F * G :=
  ⟨(H_bounds _ _).1, (H_bounds _ _).2.trans
    (mul_le_mul h.1 h.2 (mass_nonneg _) ((mass_nonneg _).trans h.1))⟩

inductive Step where
  | motion (T : ℝ) (s t : List Track)
  | interaction (x : ℝ) (f g : Change)

namespace Step

def start : Step → Config
  | motion _ s t => ⟨s.map (snapshot 0), t.map (snapshot 0)⟩
  | interaction x f g => ⟨f.before x, g.before x⟩

def finish : Step → Config
  | motion T s t => ⟨s.map (snapshot T), t.map (snapshot T)⟩
  | interaction x f g => ⟨f.after x, g.after x⟩

def time : Step → ℝ
  | motion T _ _ => T
  | interaction .. => 0

def products : Step → ℝ
  | motion T s t => crossingsDuring T s t
  | interaction .. => 0

def lossF : Step → ℝ
  | motion .. => 0
  | interaction _ f _ => f.loss

def lossG : Step → ℝ
  | motion .. => 0
  | interaction _ _ g => g.loss

def Kinematic (c C : ℝ) : Step → Prop
  | motion T s t => 0 ≤ T ∧ Speeds c C T s t
  | interaction .. => True

theorem losses_nonneg (e : Step) : 0 ≤ e.lossF ∧ 0 ≤ e.lossG := by
  cases e with
  | motion => exact ⟨le_rfl, le_rfl⟩
  | interaction => exact ⟨decrease_nonneg _ _, decrease_nonneg _ _⟩

theorem balance {e : Step} (hc : 0 < c) (hC : c ≤ C) (hb : e.start.Bounded F G)
    (hv : e.Kinematic c C) :
    e.start.value + e.products ≤ e.finish.value + F * G * (C * e.time) +
      G * e.lossF + F * e.lossG := by
  cases e with
  | motion T s t =>
    obtain ⟨ht, hs⟩ := hv
    have hm := mul_le_mul hb.1 hb.2 (mass_nonneg _) ((mass_nonneg _).trans hb.1)
    simp only [products, lossF, lossG, time, mul_zero, add_zero]
    exact (motion_rate hc ht hs).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hm (mul_nonneg (hc.le.trans hC) ht)))
  | interaction x f g =>
    simp only [products, lossF, lossG, time, mul_zero, add_zero]
    exact interaction_loss x f g hb.1 hb.2

end Step

/-- The trajectory premises. Each front is recorded once per period.
A motion has constant strengths and satisfies the relative speed bounds.
At a replacement only the packets at its point change. Include all selected
incoming fronts, and just the continuations and births in the selected
sets on output. An exiting packet with no continuation loses all its mass.
The other fronts are the same on both sides by construction. -/
inductive Schedule (c C F G : ℝ) : Config → List Step → Config → Prop where
  | nil {p : Config} (bound : p.Bounded F G) : Schedule c C F G p [] p
  | cons {p q : Config} {e : Step} {es : List Step}
      (join : p.Matches e.start) (bound : e.start.Bounded F G) (speed : e.Kinematic c C)
      (tail : Schedule c C F G e.finish es q) : Schedule c C F G p (e :: es) q

def duration (es : List Step) := (es.map Step.time).sum

def total (es : List Step) := (es.map Step.products).sum

def lossesF (es : List Step) := (es.map Step.lossF).sum

def lossesG (es : List Step) := (es.map Step.lossG).sum

theorem losses_nonneg (es : List Step) : 0 ≤ lossesF es ∧ 0 ≤ lossesG es := by
  induction es with
  | nil => simp [lossesF, lossesG]
  | cons e es ih =>
    exact ⟨add_nonneg e.losses_nonneg.1 ih.1, add_nonneg e.losses_nonneg.2 ih.2⟩

variable {p q : Config} {es : List Step}

theorem Schedule.final_bound (h : Schedule c C F G p es q) : q.Bounded F G := by
  induction h with
  | nil hb => exact hb
  | cons _ _ _ _ ih => exact ih

/-- Summing over the actual motion intervals and interactions cancels all
intermediate potentials. No potential inequalities are trajectory inputs. -/
theorem Schedule.telescope (h : Schedule c C F G p es q) (hc : 0 < c) (hC : c ≤ C) :
    p.value + total es ≤ q.value + F * G * (C * duration es) +
      G * lossesF es + F * lossesG es := by
  induction h with
  | nil => simp [total, duration, lossesF, lossesG]
  | @cons p q e es hj hb hv _ ih =>
    have he := Step.balance hc hC hb hv
    have hj' : p.value = e.start.value := H_same hj.1 hj.2
    simp only [total, duration, lossesF, lossesG, List.map_cons, List.sum_cons] at ih ⊢
    linarith only [hj', he, ih]

/-- The stronger time-dependent estimate before using the unit horizon. -/
theorem Schedule.estimate (h : Schedule c C F G p es q) (hc : 0 < c) (hC : c ≤ C) :
    total es ≤ (1 + C * duration es) * F * G + G * lossesF es + F * lossesG es := by
  have hp : 0 ≤ p.value := (H_bounds _ _).1
  linarith only [hp, Config.bounds h.final_bound |>.2, h.telescope hc hC]

/-- Lemma 2.3, allowing upper bounds for the two sums of decreases. -/
theorem Schedule.crossings_le {LF LG : ℝ} (h : Schedule c C F G p es q) (hc : 0 < c)
    (hC : c ≤ C) (ht : duration es ≤ 1) (hf : lossesF es ≤ LF) (hg : lossesG es ≤ LG) :
    total es ≤ (1 + C) * F * G + 2 * G * LF + 2 * F * LG := by
  have hF := (mass_nonneg _).trans h.final_bound.1
  have hG := (mass_nonneg _).trans h.final_bound.2
  have htime := mul_le_mul_of_nonneg_left ht (mul_nonneg (hc.le.trans hC) (mul_nonneg hF hG))
  obtain ⟨hl, hr⟩ := losses_nonneg es
  linarith only [h.estimate hc hC, htime, mul_le_mul_of_nonneg_left hf hG,
    mul_le_mul_of_nonneg_left hg hF, mul_nonneg hG hl, mul_nonneg hF hr]

/-- Crossings per period, with the actual sums of losses. -/
theorem Schedule.crossings (h : Schedule c C F G p es q) (hc : 0 < c) (hC : c ≤ C)
    (ht : duration es ≤ 1) :
    total es ≤ (1 + C) * F * G + 2 * G * lossesF es + 2 * F * lossesG es :=
  h.crossings_le hc hC ht le_rfl le_rfl

/-- The second list consists of the translates of one curve of strength 1.
At a replacement the curve can either participate or be a spectator. -/
def Step.UnitCurve (e : Step) : Prop :=
  ∃ x y, e.start.gs = [unitAt x] ∧ e.finish.gs = [unitAt y]

theorem Step.UnitCurve.loss_zero {e : Step} (h : e.UnitCurve) : e.lossG = 0 := by
  cases e with
  | motion => rfl
  | interaction x f g =>
    obtain ⟨u, v, hu, hv⟩ := h
    have he : mass (g.before x) = mass (g.after x) := by
      change g.before x = _ at hu
      change g.after x = _ at hv
      rw [hu, hv, mass_unitAt, mass_unitAt]
    rw [Change.mass_before, Change.mass_after] at he
    simp [Step.lossG, Change.loss, decrease, add_right_cancel he]

theorem Schedule.curve {LF : ℝ} (h : Schedule c C F 1 p es q) (hc : 0 < c) (hC : c ≤ C)
    (ht : duration es ≤ 1) (hf : lossesF es ≤ LF) (curve : ∀ e ∈ es, e.UnitCurve) :
    total es ≤ (1 + C) * F + 2 * LF := by
  have hz : lossesG es = 0 := by
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact (curve e he).loss_zero
  simpa using h.crossings_le hc hC ht hf hz.le

end Crossings
end PeriodicEuler
end
end
