-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CommonCuts
public import PeriodicEuler.StripProduct

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Classical Topology
namespace PeriodicEuler
namespace PassageCap

open PrefixLink.CrossingGeometry Family Diagram Crossings
open OneStep (Run)
open RunInput (CutIndex)
open Limits (Frozen)

set_option autoImplicit false

/-! The two time measures in the good-time selection. Times of a diagram
are relative to s. Each flight is open at departure and closed at arrival.
The unused slot of paths at n is the flight to the end of the unit interval. -/

variable {s m x T v C A K : ℝ} {d : Diagram} {i n : ℕ}

/-- Length of flight i, including the final piece after the n events. -/
def span (d : Diagram) (n i : ℕ) : ℝ :=
  if i = n then 1 - d.time i else d.dt i

/-- Individual speeds relative to a fixed cut. Execution alone gives only
pairwise speeds, which can be vacuous when there are no contacts. -/
structure Travel (d : Diagram) (n : ℕ) (C : ℝ) : Prop where
  terminal : d.time n < 1 → ∀ p, p = fast ∨ p = slow →
    Same (d.stage n p) (d.start n p)
  speed : ∀ i ≤ n, 0 < span d n i → ∃ u, 0 < u ∧
    (∀ f ∈ d.paths i fast, Moves u C (span d n i) f) ∧
    (∀ f ∈ d.paths i slow, Moves (-C) (-u) (span d n i) f)

/-- Local times of passage, identifying all integer translates of the cut. -/
def hits (T m : ℝ) (f : Track) : Set ℝ :=
  {t | t ∈ Ioc 0 T ∧ Int.fract (f.x t) = Int.fract m}

def post (m : ℝ) : Track := ⟨fun _ => m, 1⟩

theorem hits_fast (T m : ℝ) (f : Track) :
    hits T m f = meetingTimes T (gap f (post m)) := by
  ext t
  exact and_congr_right fun _ => eq_comm.trans Int.fract_eq_fract

theorem hits_slow (T m : ℝ) (f : Track) :
    hits T m f = meetingTimes T (gap (post m) f) := by
  ext t
  exact and_congr_right fun _ => Int.fract_eq_fract

abbrev Time (s : ℝ) := FiniteMeasure (Icc s (s+1))

def pointMass (s w : ℝ) (t : Icc s (s+1)) : Time s :=
  ⟨w.toNNReal • Measure.dirac t, by infer_instance⟩

/-- In the sums below all the atoms are inside the compact interval. -/
def atom (s t w : ℝ) : Time s :=
  if ht : t ∈ Icc s (s+1) then
    pointMass s w ⟨t, ht⟩
  else 0

def value (s : ℝ) (S : Set ℝ) : Time s →+ ℝ where
  toFun μ := (μ : Measure (Icc s (s+1))).real (Subtype.val ⁻¹' S)
  map_zero' := by simp
  map_add' μ ν := by rw [FiniteMeasure.toMeasure_add, measureReal_add_apply]

theorem value_map (μ : Time s) {S : Set ℝ} (hS : MeasurableSet S) :
    (μ.map Subtype.val : Measure ℝ).real S = value s S μ := by
  rw [measureReal_def, FiniteMeasure.toMeasure_map, Measure.map_apply measurable_subtypeVal hS]
  rfl

theorem value_univ (μ : Time s) : value s univ μ = (μ.mass : ℝ) := by
  change (μ : Measure (Icc s (s+1))).real (Subtype.val ⁻¹' (univ : Set ℝ)) = _
  rw [preimage_univ, FiniteMeasure.measureReal_eq_coe_coeFn]
  rfl

theorem value_atom {t w : ℝ} (S : Set ℝ) (ht : t ∈ Icc s (s+1)) (hw : 0 ≤ w) :
    value s S (atom s t w) = if t ∈ S then w else 0 := by
  rw [atom, dite_eq_left ht]
  change (w.toNNReal • Measure.dirac (⟨t, ht⟩ : Icc s (s+1))).real (Subtype.val ⁻¹' S) = _
  rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal w hw, measureReal_def, Measure.dirac_apply]
  by_cases h : t ∈ S <;> simp [Set.indicator, h]

/-- Keep multiplicity in the outer list, even for coincident tracks. -/
def trackTime (s x T m : ℝ) (f : Track) : Time s :=
  ∑ᶠ t ∈ hits T m f, atom s (s + x + t) |f.σ|

def flightTime (s x T m : ℝ) (fs gs : List Track) : Time s :=
  ((fs ++ gs).map (trackTime s x T m)).sum

def crossing (d : Diagram) (n : ℕ) (s m : ℝ) : Time s :=
  ∑ i ∈ Finset.range (n+1),
    flightTime s (d.time i) (span d n i) m (d.paths i fast) (d.paths i slow)

def difference (a : Change) := |strength a.outgoing - strength a.incoming|

def charge (d : Diagram) (i : ℕ) :=
  difference (d.change i fast) + difference (d.change i slow)

def changes (d : Diagram) (n : ℕ) (s : ℝ) : Time s :=
  ∑ i ∈ Finset.range n, atom s (s + d.time (i+1)) (charge d i)

def time (d : Diagram) (n : ℕ) (s : ℝ) (f : ℕ → Frozen) : CutIndex f → Time s
  | none => changes d n s
  | some ⟨_, m⟩ => crossing d n s m.val

def events (d : Diagram) (n : ℕ) (s : ℝ) : Finset ℝ :=
  (Finset.range n).image fun i => s + d.time (i+1)

theorem value_track (s : ℝ) (S : Set ℝ) {f : Track}
    (hx : 0 ≤ x) (he : x + T ≤ 1) (hf : (hits T m f).Finite) :
    value s S (trackTime s x T m f) =
      ∑ᶠ t ∈ hits T m f, if s + x + t ∈ S then |f.σ| else 0 := by
  rw [trackTime, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum,
    finsum_mem_eq_finite_toFinset_sum _ hf]
  refine Finset.sum_congr rfl fun t ht => value_atom S ?_ (abs_nonneg _)
  obtain ⟨⟨ht₁, ht₂⟩, _⟩ := hf.mem_toFinset.mp ht
  exact ⟨by linarith, by linarith⟩

theorem mass_track (s : ℝ) {f : Track}
    (hx : 0 ≤ x) (he : x + T ≤ 1) (hf : (hits T m f).Finite) :
    value s univ (trackTime s x T m f) = |f.σ| * (hits T m f).ncard := by
  rw [value_track s univ hx he hf, finsum_mem_eq_finite_toFinset_sum _ hf,
    Set.ncard_eq_toFinset_card _ hf]
  simp [mul_comm]

theorem clock (h : d.Layout n) (hi : i ≤ n) :
    0 ≤ d.time i ∧ 0 ≤ span d n i ∧ d.time i + span d n i ≤ 1 := by
  have hx := h.time_le (Nat.zero_le i) hi
  rw [h.zero] at hx
  refine ⟨hx, ?_⟩
  rcases hi.eq_or_lt with rfl | hi
  · simp only [span, ↓reduceIte]
    constructor <;> linarith only [h.horizon]
  · rw [span, ite_eq_right hi.ne, dt]
    exact ⟨sub_nonneg.mpr (h.forward i hi),
      by linarith only [(h.time_le hi le_rfl).trans h.horizon]⟩

theorem value_changes (h : d.Layout n) (s : ℝ) (S : Set ℝ) :
    value s S (changes d n s) =
      ∑ i ∈ Finset.range n, if s + d.time (i+1) ∈ S then charge d i else 0 := by
  rw [changes, map_sum]
  refine Finset.sum_congr rfl fun i hi => value_atom S ?_ (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hj : i+1 ≤ n := Finset.mem_range.mp hi
  exact ⟨le_add_of_nonneg_right (clock h hj).1, add_le_add_right
    ((h.time_le hj le_rfl).trans h.horizon) _⟩

theorem Travel.relative (a : Travel d n C) (h : d.Layout n) (hi : i ≤ n) (m : ℝ) :
    ∃ u, 0 < u ∧
      Speeds u C (span d n i) (d.paths i fast) [post m] ∧
      Speeds u C (span d n i) [post m] (d.paths i slow) := by
  rcases (clock h hi).2.1.eq_or_lt with hz | ht
  · rw [← hz]
    have r (f g : Track) : Relative 1 C 0 (gap f g) := by
      refine ⟨by rw [Icc_self]; apply continuousOn_singleton, ?_⟩
      exact fun _ _ hx hy he => ((hx.trans_lt hy).not_ge he).elim
    exact ⟨1, zero_lt_one, fun f _ g _ => r f g, fun f _ g _ => r f g⟩
  obtain ⟨u, hu, right, left⟩ := a.speed i hi ht
  have stop : Moves 0 0 (span d n i) (post m) := Moves.stationary fun _ _ => rfl
  refine ⟨u, hu, ?_, ?_⟩
  · intro f hf g hg
    obtain rfl := List.mem_singleton.mp hg
    exact (right f hf).relative stop (by simp) (by simp)
  · intro g hg f hf
    obtain rfl := List.mem_singleton.mp hg
    exact stop.relative (left f hf) (by simp) (by simp)

theorem Travel.finite (a : Travel d n C) (h : d.Layout n) (hi : i ≤ n) (m : ℝ)
    {f : Track} (hf : f ∈ d.paths i fast ++ d.paths i slow) :
    (hits (span d n i) m f).Finite := by
  obtain ⟨u, hu, right, left⟩ := a.relative h hi m
  rcases List.mem_append.mp hf with hr | hl
  · rw [hits_fast]
    exact (right f hr _ (List.mem_singleton_self _)).meetings_finite hu (clock h hi).2.1
  · rw [hits_slow]
    exact (left _ (List.mem_singleton_self _) f hl).meetings_finite hu (clock h hi).2.1

/-- Exact window formula. Each track contributes at every crossing of the
periodic cut in the window, including arrivals at an interaction. -/
theorem crossing_apply (a : Travel d n C) (h : d.Layout n) (s m : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    ((crossing d n s m).map Subtype.val : Measure ℝ).real S =
      ∑ i ∈ Finset.range (n+1), ((d.paths i fast ++ d.paths i slow).map fun f =>
        ∑ᶠ t ∈ hits (span d n i) m f,
          if s + d.time i + t ∈ S then |f.σ| else 0).sum := by
  rw [value_map _ hS, crossing, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  obtain ⟨hx, _, he⟩ := clock h hi'
  rw [flightTime, map_list_sum, List.map_map]
  exact congrArg List.sum <| List.map_congr_left fun _ hf =>
    value_track s S hx he (a.finite h hi' m hf)

theorem changes_apply (h : d.Layout n) (s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    ((changes d n s).map Subtype.val : Measure ℝ).real S =
      ∑ i ∈ Finset.range n, if s + d.time (i+1) ∈ S then charge d i else 0 :=
  (value_map _ hS).trans (value_changes h s S)

theorem mass_flight (s : ℝ) {fs gs : List Track}
    (hx : 0 ≤ x) (he : x + T ≤ 1) (ht : 0 ≤ T) (hu : 0 < v)
    (right : Speeds v C T fs [post m]) (left : Speeds v C T [post m] gs) :
    value s univ (flightTime s x T m fs gs) =
      crossingsDuring T fs [post m] + crossingsDuring T [post m] gs := by
  rw [flightTime, map_list_sum, List.map_map, List.map_append, List.sum_append]
  simp only [crossingsDuring, pairs, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Function.comp_def]
  apply congrArg₂ (· + ·)
  · apply congrArg List.sum
    refine List.map_congr_left fun f hf => ?_
    have fin := (right f hf _ (List.mem_singleton_self _)).meetings_finite hu ht
    rw [mass_track s hx he (by rw [hits_fast]; exact fin), hits_fast]
    simp [pairCross, post]
  · apply congrArg List.sum
    refine List.map_congr_left fun f hf => ?_
    have fin := (left _ (List.mem_singleton_self _) f hf).meetings_finite hu ht
    rw [mass_track s hx he (by rw [hits_slow]; exact fin), hits_slow]
    simp [pairCross, post]

/-- The event label may exchange the primary and secondary families.
Add the losses and the changes separately, before summing over events. -/
theorem accounts (h : d.Labels i) :
    (d.change i fast).loss + (d.change i slow).loss = (d.event i).L ∧
    charge d i = (d.event i).increase + (d.event i).L := by
  open PrefixLink in
  have packets (g : Packet → ℝ) :
      g (packetMass (d.change i fast)) + g (packetMass (d.change i slow)) =
      g (d.history.primary i) + g (d.history.secondary i) := by
    rw [h.masses.1, h.masses.2.2, History.fastPacket, History.slowPacket]
    cases d.history.fast i <;> simp [add_comm]
  have eq (x y : ℝ) : |y - x| = max (y-x) 0 + max (x-y) 0 := by
    rcases le_total x y with e | e
    · rw [abs_of_nonneg (sub_nonneg.mpr e), max_eq_left (sub_nonneg.mpr e),
        max_eq_right (sub_nonpos.mpr e), add_zero]
    · rw [abs_of_nonpos (sub_nonpos.mpr e), max_eq_right (sub_nonpos.mpr e),
        max_eq_left (sub_nonneg.mpr e), zero_add, neg_sub]
  refine ⟨packets PrefixLink.loss, ?_⟩
  refine (packets (fun z => |z.2 - z.1|)).trans ?_
  simp only [PrefixLink.History.primary, PrefixLink.History.secondary,
    history, UnitInteractions.Event.increase, UnitInteractions.Event.L]
  rw [eq, eq, add_add_add_comm]

/-- This also measures absolute changes of the two whole-period totals.
The flight preserves each mass, and bystanders cancel at the edit. -/
theorem mass_changes_eq (h : d.Layout n) (s : ℝ) :
    ((changes d n s).mass : ℝ) = ∑ i ∈ Finset.range n,
      (|mass (d.stage (i+1) fast) - mass (d.stage i fast)| +
       |mass (d.stage (i+1) slow) - mass (d.stage i slow)|) := by
  rw [← value_univ, value_changes h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have eq (p : Family) :
      |mass (d.stage (i+1) p) - mass (d.stage i p)| = difference (d.change i p) := by
    rw [abs_sub_comm, h.mass_change (Finset.mem_range.mp hi), abs_sub_comm]
    rfl
  rw [ite_eq_left (mem_univ _), eq, eq]
  rfl

theorem mass_changes (a : StripProduct.Control d n A K v C) (s : ℝ) :
    ((changes d n s).mass : ℝ) ≤ 4 * A := by
  rw [← value_univ, value_changes a.layout]
  simp only [mem_univ, ↓reduceIte]
  have total := a.unit
  have eq := Finset.sum_congr (s₁ := Finset.range n) rfl
    (fun i hi => (accounts (a.labels i (Finset.mem_range.mp hi))).2)
  rw [eq, Finset.sum_add_distrib]
  change _ + (UnitInteractions.totals d.event n).L ≤ _
  linarith only [UnitInteractions.increase_sum d.event n, total.soundSupply, total.soundLoss]

/-- The unit track is to the right in the fast pair and to the left in
the slow pair. Their potentials use the same cut and share one sound cap. -/
def potential (m : ℝ) (fs gs : List Front) :=
  H fs [unitAt m] + H [unitAt m] gs

theorem potential_bounds (m : ℝ) (fs gs : List Front) :
    0 ≤ potential m fs gs ∧ potential m fs gs ≤ mass fs + mass gs := by
  obtain ⟨ha, hb⟩ := H_bounds fs [unitAt m]
  obtain ⟨hc, hd⟩ := H_bounds [unitAt m] gs
  simp only [mass_unitAt, one_mul, mul_one] at hb hd
  exact ⟨add_nonneg ha hc, add_le_add hb hd⟩

theorem potential_same (m : ℝ) {fs gs fs' gs' : List Front}
    (hf : Same fs fs') (hg : Same gs gs') :
    potential m fs gs = potential m fs' gs' := by
  have hm : Same [unitAt m] [unitAt m] := List.Perm.rfl
  exact congrArg₂ (· + ·) (H_same hf hm) (H_same hm hg)

theorem flight_rate (s : ℝ) {fs gs : List Track}
    (hx : 0 ≤ x) (he : x + T ≤ 1) (ht : 0 ≤ T) (hu : 0 < v)
    (right : Speeds v C T fs [post m]) (left : Speeds v C T [post m] gs) :
    potential m (fs.map (snapshot 0)) (gs.map (snapshot 0)) +
      value s univ (flightTime s x T m fs gs) ≤
    potential m (fs.map (snapshot T)) (gs.map (snapshot T)) +
      (mass (fs.map (snapshot 0)) + mass (gs.map (snapshot 0))) * (C * T) := by
  have rate := add_le_add (motion_rate hu ht right) (motion_rate hu ht left)
  have snap (t : ℝ) : [post m].map (snapshot t) = [unitAt m] := rfl
  simp only [snap, mass_unitAt, one_mul, mul_one] at rate
  rw [mass_flight s hx he ht hu right left]
  unfold potential
  linarith only [rate]

theorem edit_rate (m x : ℝ) (f g : Change) :
    potential m (f.before x) (g.before x) ≤
      potential m (f.after x) (g.after x) + (f.loss + g.loss) := by
  obtain ⟨ha, hb⟩ := H_bounds [unitAt x] [unitAt m]
  obtain ⟨hc, hd⟩ := H_bounds [unitAt m] [unitAt x]
  simp only [mass_unitAt, one_mul] at hb hd
  have right := spectator_loss (strength f.incoming) (strength f.outgoing) ha hb
  have left := spectator_loss (strength g.incoming) (strength g.outgoing) hc hd
  simp only [potential, Change.before, Change.after, H_append_left, H_append_right,
    H_packet_left, H_packet_right, Change.loss]
  linarith only [right, left]

def atStage (d : Diagram) (m : ℝ) (i : ℕ) :=
  potential m (d.stage i fast) (d.stage i slow)

theorem advance (a : StripProduct.Control d n A K v C) (tr : Travel d n C)
    (hi : i ≤ n) (hf : Same (d.stage i fast) (d.start i fast))
    (hg : Same (d.stage i slow) (d.start i slow)) (s m : ℝ) :
    atStage d m i +
      value s univ (flightTime s (d.time i) (span d n i) m (d.paths i fast) (d.paths i slow)) ≤
    potential m ((d.paths i fast).map (snapshot (span d n i)))
      ((d.paths i slow).map (snapshot (span d n i))) + A * (C * span d n i) := by
  obtain ⟨u, hu, right, left⟩ := tr.relative a.layout hi m
  obtain ⟨hx, ht, he⟩ := clock a.layout hi
  have cap := (a.caps i hi).1
  rw [mass_same hf, mass_same hg] at cap
  rw [atStage, potential_same m hf hg]
  exact (flight_rate s hx he ht hu right left).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right cap (mul_nonneg (zero_le_one.trans a.one) ht)))

theorem step (a : StripProduct.Control d n A K v C) (tr : Travel d n C)
    (hi : i < n) (s m : ℝ) :
    value s univ (flightTime s (d.time i) (span d n i) m (d.paths i fast) (d.paths i slow)) ≤
      (atStage d m (i+1) - atStage d m i) +
      A * C * (d.time (i+1) - d.time i) + (d.event i).L := by
  have move := advance a tr hi.le (a.layout.launch i hi fast).same
    (a.layout.launch i hi slow).same s m
  rw [span, ite_eq_right hi.ne] at move
  have edit : potential m (d.finish i fast) (d.finish i slow) ≤
      atStage d m (i+1) + (d.event i).L := by
    rw [potential_same m (d.before i fast) (d.before i slow), atStage,
      ← potential_same m (a.layout.after hi fast) (a.layout.after hi slow),
      ← (accounts (a.labels i hi)).1]
    exact edit_rate _ _ _ _
  change atStage d m i + _ ≤ potential m (d.finish i fast) (d.finish i slow) +
    A * (C * (d.time (i+1) - d.time i)) at move
  rw [← mul_assoc] at move
  rw [span, ite_eq_right hi.ne]
  linarith only [move, edit]

theorem terminal (a : StripProduct.Control d n A K v C) (tr : Travel d n C)
    (s m : ℝ) :
    atStage d m n +
      value s univ (flightTime s (d.time n) (span d n n) m (d.paths n fast) (d.paths n slow)) ≤
    A + A * C * (1 - d.time n) := by
  have cap := (a.caps n le_rfl).1
  rcases a.layout.horizon.eq_or_lt with he | ht
  · have empty (f : Track) : hits 0 m f = ∅ := by ext; simp [hits]
    have zero (f : Track) : trackTime s (d.time n) 0 m f = 0 := by
      rw [trackTime, empty]
      simp
    have noFlight (fs gs : List Track) : flightTime s (d.time n) 0 m fs gs = 0 := by
      apply List.sum_eq_zero
      intro μ hμ
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hμ
      exact zero f
    rw [span, ite_eq_left rfl, sub_eq_zero.mpr he.symm, noFlight,
      map_zero, add_zero, mul_zero, add_zero]
    exact (potential_bounds m _ _).2.trans cap
  have hf := tr.terminal ht fast (.inl rfl)
  have hg := tr.terminal ht slow (.inr rfl)
  have endcap (T : ℝ) :
      potential m ((d.paths n fast).map (snapshot T))
        ((d.paths n slow).map (snapshot T)) ≤ A := by
    rw [mass_same hf, mass_same hg] at cap
    apply (potential_bounds _ _ _).2.trans
    simpa only [start, mass, List.map_map, Function.comp_def, Front.weight, snapshot] using cap
  refine (advance a tr le_rfl hf hg s m).trans (add_le_add (endcap _) ?_)
  rw [span, ite_eq_left rfl, mul_assoc]

/-- Sum both moving families against the same stationary unit track.
The unused time after the last event is charged at the same speed rate.
The argument includes n = 0 and simultaneous groups of events. -/
theorem mass_crossing (a : StripProduct.Control d n A K v C) (tr : Travel d n C)
    (s m : ℝ) : ((crossing d n s m).mass : ℝ) ≤ 8 * C * A := by
  have flights := Finset.sum_le_sum (s := Finset.range n) fun _ hi =>
    step a tr (Finset.mem_range.mp hi) s m
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub (atStage d m),
    ← Finset.mul_sum, Finset.sum_range_sub d.time, a.layout.zero, sub_zero] at flights
  have start : 0 ≤ atStage d m 0 := (potential_bounds m _ _).1
  have loss : 0 ≤ (UnitInteractions.totals d.event n).L := by
    simp only [UnitInteractions.totals, UnitInteractions.Event.L]
    exact Finset.sum_nonneg fun _ _ => add_nonneg (le_max_right _ _) (le_max_right _ _)
  have bound := a.unit.soundCurve
  simp only [UnitInteractions.totals] at loss bound
  rw [← value_univ, crossing, map_sum, Finset.sum_range_succ]
  linarith only [flights, start, terminal a tr s m, loss, bound]

/-! Identification of the atoms, including zero-length steps within a
simultaneous group. Translating a lift or permuting the list does not
change the total at one cut. -/

def atCut (m : ℝ) (fs : List Front) :=
  (fs.map fun f => if Int.fract f.x = Int.fract m then |f.σ| else 0).sum

theorem atCut_eq (m : ℝ) (fs : List Front) :
    atCut m fs = strength (localSigns m fs) := by
  induction fs with
  | nil => simp [atCut, strength, localSigns]
  | cons f fs ih =>
    by_cases he : Int.fract f.x = Int.fract m <;>
      simp [atCut, strength, localSigns, atSite, he] at ih ⊢ <;> exact ih

theorem atCut_same {fs gs : List Front} (m : ℝ) (h : Same fs gs) :
    atCut m fs = atCut m gs := by
  have eq (fs : List Front) : atCut m (fs.map Front.rep) = atCut m fs := by
    simp [atCut, Front.rep, Function.comp_def]
  rw [← eq fs, ← eq gs]
  exact (List.Perm.map _ h).sum_eq

theorem atCut_away (h : d.Layout n) (hi : i < n)
    (hm : Int.fract m ≠ Int.fract (d.site i)) (p : Family) :
    atCut m (d.stage (i+1) p) = atCut m (d.finish i p) := by
  rw [← atCut_same m (h.after hi p), atCut_same m (d.before i p)]
  have outside (u : List ℝ) : atCut m (packet (d.site i) u) = 0 := by
    simp [atCut, packet, Function.comp_def, hm.symm]
  have append (fs gs : List Front) : atCut m (fs ++ gs) = atCut m fs + atCut m gs := by
    simp [atCut]
  rw [Change.before, Change.after, append, append, outside, outside]

theorem separated {j : ℕ} (h : d.Layout n) (hij : i < j) (hj : j ≤ n) :
    d.time i + span d n i ≤ d.time j := by
  rw [span, ite_eq_right (hij.trans_le hj).ne, dt, add_sub_cancel]
  exact h.time_le hij hj

/-- At any instant of a positive flight, including its right endpoint,
the atom is exactly the mass of both instantaneous sound lists at the cut. -/
theorem crossing_singleton (a : Travel d n C) (h : d.Layout n) (hi : i ≤ n)
    {u : ℝ} (hu : u ∈ Ioc 0 (span d n i)) (s m : ℝ) :
    ((crossing d n s m).map Subtype.val : Measure ℝ).real {s + d.time i + u} =
      atCut m ((d.paths i fast).map (snapshot u)) +
      atCut m ((d.paths i slow).map (snapshot u)) := by
  rw [crossing_apply a h s m (measurableSet_singleton _),
    Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  · unfold atCut
    rw [List.map_map, List.map_map, ← List.sum_append, ← List.map_append]
    apply congrArg List.sum
    refine List.map_congr_left fun f hf => ?_
    have fin := a.finite h hi m hf
    rw [finsum_mem_eq_finite_toFinset_sum _ fin]
    have test : u ∈ fin.toFinset ↔ Int.fract (f.x u) = Int.fract m :=
      fin.mem_toFinset.trans ⟨fun e => e.2, fun e => ⟨hu, e⟩⟩
    simp only [mem_singleton_iff, add_right_inj, Finset.sum_ite_eq', test,
      Function.comp_def, snapshot]
    rfl
  · intro j hj hji
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    apply List.sum_eq_zero
    intro w hw
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hw
    refine finsum_mem_eq_zero_of_forall_eq_zero fun t ht => ite_eq_right ?_
    rw [mem_singleton_iff]
    rcases lt_or_gt_of_ne hji with prev | later
    · linarith only [ht.1.2, hu.1, separated h prev hi]
    · linarith only [ht.1.1, hu.2, separated h later hj']

/-- An event at the cut counts its incoming strengths, even if it is
not the first event in its simultaneous group. The intervening edits
are all away from this site, so multiplicities are preserved. -/
theorem crossing_event (a : Travel d n C) (h : d.Layout n) (hi : i < n)
    (s : ℝ) (hm : Int.fract m = Int.fract (d.site i)) :
    ((crossing d n s m).map Subtype.val : Measure ℝ).real {s + d.time (i+1)} =
      strength (d.change i fast).incoming + strength (d.change i slow).incoming := by
  let V := ((crossing d n s m).map Subtype.val : Measure ℝ).real {s + d.time (i+1)}
  have positive (j : ℕ) (hj : j ≤ i) (ht : d.time (j+1) = d.time (i+1))
      (hp : 0 < d.dt j) : V = atCut m (d.finish j fast) + atCut m (d.finish j slow) := by
    have hn := hj.trans_lt hi
    have hd : d.dt j ∈ Ioc 0 (span d n j) :=
      ⟨hp, le_of_eq (by rw [span, ite_eq_right hn.ne])⟩
    have e := crossing_singleton a h hn.le hd s m
    rw [show s + d.time j + d.dt j = s + d.time (i+1) by unfold dt; linarith only [ht]] at e
    exact e
  have arrive (j : ℕ) (hj : j ≤ i) (ht : d.time (j+1) = d.time (i+1)) :
      V = atCut m (d.finish j fast) + atCut m (d.finish j slow) := by
    induction j with
    | zero =>
      apply positive _ hj ht
      rw [dt, h.zero, sub_zero]
      exact h.later (hj.trans_lt hi)
    | succ j ih =>
      have hn := hj.trans_lt hi
      rcases (sub_nonneg.mpr (h.forward _ hn)).eq_or_lt with hz | hp
      · have ht' := (sub_eq_zero.mp hz.symm).symm.trans ht
        have hjn := Nat.lt_of_succ_lt hn
        have away : Int.fract m ≠ Int.fract (d.site j) := by
          intro he
          exact (Nat.ne_of_lt hj) (h.distinct j hjn i hi (Prod.ext ht' (he.symm.trans hm)))
        have keep (p : Family) : atCut m (d.finish (j+1) p) = atCut m (d.finish j p) := by
          have hzero : d.dt (j+1) = 0 := hz.symm
          rw [← atCut_away h hjn away p, atCut_same m (h.launch _ hn p).same, finish, hzero]
          rfl
        rw [keep, keep]
        exact ih (Nat.le_of_succ_le hj) ht'
      · exact positive _ hj ht hp
  have site (p : Family) : atCut m (d.finish i p) = strength (d.change i p).incoming := by
    change _ = strength (localSigns (d.site i) (d.finish i p))
    rw [← atCut_eq]
    simp only [atCut, hm]
  exact (arrive i le_rfl rfl).trans (congrArg₂ (· + ·) (site fast) (site slow))

/-- A single cap simultaneously for every fixed cut and for changes. -/
def cap (b C : ℝ) := (16 * C * b).toNNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Set E} {r : Run} {δ L b l c a k ε : ℝ}

/-- The initial sample, scale and physical execution imply the uniform
bound at every index, with no a priori assumptions on later stages. -/
theorem of_execution (run : d.Execution r Ω δ L C b l) (tr : Travel d r.last C)
    (scale : OneStep.Scale b l c) (num : PrefixLink.Constants L δ C c)
    (ha : a ≤ b) (hk : k ≤ l) (he : ε ≤ b^2 / 2) (sample : r.Sample a k ε)
    (s : ℝ) (f : ℕ → Frozen) (j : CutIndex f) :
    (time d r.last s f j).mass ≤ cap b C := by
  obtain ⟨v, ctrl⟩ := StripProduct.Control.of_execution run scale num ha hk he sample
  have hc := zero_le_one.trans num.one
  have hb := scale.pos
  rw [← NNReal.coe_le_coe, cap, Real.coe_toNNReal _ (by positivity)]
  rcases j with _ | ⟨_, m⟩
  · refine (mass_changes ctrl s).trans ?_
    linarith only [hb, mul_le_mul_of_nonneg_right num.one hb.le]
  · refine (mass_crossing ctrl tr s m.val).trans ?_
    exact le_of_eq (by ring)

variable {R : ℕ → Run} {err : ℕ → ℝ} {D : ℕ → Diagram}

/-- Tracking gives the initial samples eventually. No stage cap is an
input, and no subsequence or observation time is needed for this bound. -/
theorem eventually_bound (h : PrefixLink.Tracking R err a k b l c Ω δ L C)
    (ha : a ≤ b) (hk : k ≤ l)
    (runs : ∀ᶠ q in atTop, (D q).Execution (R q) Ω δ L C b l ∧ Travel (D q) (R q).last C)
    (s : ℝ) (f : ℕ → Frozen) :
    ∀ᶠ q in atTop, ∀ j, (time (D q) (R q).last s f j).mass ≤ cap b C := by
  have hb := h.scale.pos
  filter_upwards [runs, h.sample, h.vanish.eventually_lt_const (by positivity : 0 < b^2/2)]
    with q run sample he
  exact of_execution run.1 run.2 h.scale h.constants ha hk he.le sample s f

/-- Supply the uniformly bounded array required by CommonCuts. Where
the execution hypotheses are only eventual, the array can differ from
the geometric measures at finitely many indices. -/
theorem bounded_time (h : PrefixLink.Tracking R err a k b l c Ω δ L C)
    (ha : a ≤ b) (hk : k ≤ l)
    (runs : ∀ᶠ q in atTop, (D q).Execution (R q) Ω δ L C b l ∧ Travel (D q) (R q).last C)
    (s : ℝ) (f : ℕ → Frozen) :
    ∃ ν : ℕ → CutIndex f → Time s, (∀ q j, (ν q j).mass ≤ cap b C) ∧
      ∀ᶠ q in atTop, ν q = time (D q) (R q).last s f := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_bound h ha hk runs s f)
  refine ⟨fun q => if N ≤ q then time (D q) (R q).last s f else 0, ?_, ?_⟩
  · intro q j
    dsimp only
    split
    · next hq => exact hN q hq j
    · exact bot_le
  · exact (eventually_ge_atTop N).mono fun _ hq => ite_eq_left hq

/-- A diagonal subsequence for the actual measures. The finite initial
part before the estimates hold does not affect weak convergence. -/
theorem select (h : PrefixLink.Tracking R err a k b l c Ω δ L C)
    (ha : a ≤ b) (hk : k ≤ l)
    (runs : ∀ᶠ q in atTop, (D q).Execution (R q) Ω δ L C b l ∧ Travel (D q) (R q).last C)
    (s : ℝ) (f : ℕ → Frozen) :
    ∃ (σ : ℕ → ℕ) (μ : CutIndex f → FiniteMeasure ℝ), StrictMono σ ∧
      (∀ j, Tendsto (fun q =>
        (time (D (σ q)) (R (σ q)).last s f j).map Subtype.val) atTop (𝓝 (μ j))) ∧
      ∀ᵐ t : ℝ, (∀ j, (μ j : Measure ℝ) {t} = 0) ∧
        ∀ q, t ∉ events (D q) (R q).last s := by
  obtain ⟨ν, bound, agree⟩ := bounded_time h ha hk runs s f
  obtain ⟨σ, μ, hσ, weak, good⟩ := Limits.weak_subsequence ν
    (fun q => events (D q) (R q).last s) bound
  refine ⟨σ, μ, hσ, fun j => (weak j).congr' ?_, good⟩
  filter_upwards [hσ.tendsto_atTop.eventually agree] with q hq
  rw [hq]

/-- Assemble the CommonCuts input when local tracing is available.
The tracing estimate only needs the explicit geometric measures on the
tail of the sequence. The event sets use the entire original sequence. -/
theorem passages (h : PrefixLink.Tracking R err a k b l c Ω δ L C)
    (ha : a ≤ b) (hk : k ≤ l)
    (runs : ∀ᶠ q in atTop, (D q).Execution (R q) Ω δ L C b l ∧ Travel (D q) (R q).last C)
    {f : ℕ → Frozen} {p : ℕ → ℝ → RunInput.Row} {B : ℝ} (hB : 0 < B)
    (follow : ∀ t ∈ Ioo s (s+1), (∀ q, t ∉ events (D q) (R q).last s) →
      ∀ z ∈ Ioo (0:ℝ) 1, ∀ (j : ℕ) (m : ↥(f j).cuts),
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ q in atTop, ∃ g : Limits.Following,
        Limits.V ((p q t).lift z) (Ioo (m.val-ρ) (m.val+ρ)) ≤ g.G 0 + err q ∧
        g.passages ≤ B * ((crossing (D q) (R q).last s m.val).map Subtype.val : Measure ℝ).real
          (Icc (t-B*ρ) (t+B*ρ)) ∧
        g.changes ≤ B * ((changes (D q) (R q).last s).map Subtype.val : Measure ℝ).real
          (Icc (t-B*ρ) (t+B*ρ))) :
    Nonempty (RunInput.Passages s p f err) := by
  obtain ⟨ν, bound, agree⟩ := bounded_time h ha hk runs s f
  refine ⟨⟨ν, cap b C, bound, fun q => events (D q) (R q).last s, B, hB, ?_⟩⟩
  intro t ht avoid z hz j m
  filter_upwards [follow t ht avoid z hz j m] with ρ hρ
  filter_upwards [agree, hρ] with q eq trace
  rw [eq]
  exact trace

end PassageCap
end PeriodicEuler
end
end
