-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.InitialFans

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace LocalGeneration

open UnitInteractions Finiteness

set_option autoImplicit false

/-! The two incident physical labels at one binary replacement. The first
belongs to the primary sound x. Its partner is, respectively, k, z or y
in the three cases of Event.Solver. A tie keeps the first label at a merge.
The signed lists below retain every copy of a split rarefaction. -/

structure Tags where
  first : ℕ
  other : ℕ
  base : ℕ

variable {e : Event} {C Δ ε B : ℝ} {g : ℕ → ℕ} {t : Tags}

def partner (e : Event) : ℝ := e.y + e.z + e.k

/-- The nonzero conditions distinguish two live fronts from zero slots
allowed by the estimates in Event.Solver. -/
structure Live (e : Event) : Prop where
  first : e.x ≠ 0
  other : partner e ≠ 0

/-- The signed input slots contain exactly two fronts. -/
def Binary (e : Event) : Prop :=
  (front e.x + front e.y + front e.z + front e.k).card = 2

theorem Binary.live (b : Binary e) (s : Event.Solver C e) : Live e := by
  have two : (front e.x).card + (front (partner e)).card = 2 := by
    have hz : front 0 = 0 := by simp [front]
    cases s with
    | contact hy h | different hy h | same hy h =>
      simpa [Binary, partner, hy, h, hz] using b
  unfold front at two
  split_ifs at two <;> simp at two
  exact ⟨by assumption, by assumption⟩

inductive Pattern (e : Event) : Prop where
  | contact (hy : e.y = 0) (hz : e.z = 0) (hk : e.k ≠ 0)
  | different (hy : e.y = 0) (hz : e.z ≠ 0) (hk : e.k = 0)
  | same (hy : e.y ≠ 0) (hz : e.z = 0) (hk : e.k = 0)

theorem Live.pattern (h : Live e) (s : Event.Solver C e) : Pattern e := by
  have hp := h.other
  cases s with
  | contact hy hz => exact .contact hy hz (by simpa [partner, hy, hz] using hp)
  | different hy hk => exact .different hy (by simpa [partner, hy, hk] using hp) hk
  | same hz hk => exact .same (by simpa [partner, hz, hk] using hp) hz hk

def merge (e : Event) : Bool := decide (e.y ≠ 0)

/-- At a merge the only continuation has signed strength u, even when
the label used for that strength came in on y. -/
def otherOut (e : Event) : ℝ :=
  if e.z ≠ 0 then e.v else if e.k ≠ 0 then e.l else 0

def newMass (e : Event) : ℝ :=
  (if e.z = 0 then |e.v| else 0) + (if e.k = 0 then |e.l| else 0)

theorem newMass_nonneg (e : Event) : 0 ≤ newMass e := by
  unfold newMass
  split_ifs <;> positivity

def size (e : Event) := |e.x| + |e.y| + |e.z| + |e.k|

def gain (e : Event) := e.increase + max (|e.l| - |e.k|) 0

theorem gain_le (e : Event) : gain e ≤ e.N + e.M :=
  add_le_add e.increase_le (max_le (abs_sub_abs_le_abs_sub _ _) (abs_nonneg _))

/-- Both the primary and the contact can grow in a contact interaction.
At unit size the two error bounds cost at most twice the solver constant. -/
theorem gain_bound (s : Event.Solver C e) (hc : 0 ≤ C) (hs : size e ≤ 1) :
    gain e ≤ 2 * C * (e.X₁ + e.X₂ + e.X₃) := by
  have ha : |e.x| + |e.y| + |e.z| ≤ 1 :=
    (le_add_of_nonneg_right (abs_nonneg e.k)).trans hs
  obtain ⟨hn, hm, _⟩ := Event.bounds hc ha s
  simp only [one_pow, one_mul] at hn hm
  linarith only [gain_le e, hn, hm]

namespace Tags

/-- Order by generation, swapping the associated strengths together with
the labels. In the same-family case the high label always disappears. -/
def pair (t : Tags) (g : ℕ → ℕ) (e : Event) : Pair :=
  if g t.first ≤ g t.other then
    ⟨t.other, t.first, merge e, |partner e|, |e.x|, |e.u|, |otherOut e|, newMass e⟩
  else
    ⟨t.first, t.other, merge e, |e.x|, |partner e|,
      if merge e then |e.u| else |otherOut e|, if merge e then 0 else |e.u|, newMass e⟩

theorem generations (t : Tags) (g : ℕ → ℕ) (e : Event) :
    g (t.pair g e).lo = min (g t.first) (g t.other) ∧
    g (t.pair g e).hi = max (g t.first) (g t.other) := by
  unfold pair
  split <;> simp only <;> omega

theorem pair_size (t : Tags) (g : ℕ → ℕ) (h : Pattern e) :
    (t.pair g e).a + (t.pair g e).b = size e := by
  unfold pair
  split <;> cases h with
  | contact hy hz hk | different hy hz hk | same hy hz hk =>
    simp [partner, size, hy, hz, hk, add_comm]

theorem product (t : Tags) (g : ℕ → ℕ) (h : Pattern e) :
    (t.pair g e).product = e.X₁ + e.X₂ + e.X₃ := by
  unfold pair
  split <;> cases h with
  | contact hy hz hk | different hy hz hk | same hy hz hk =>
    simp [Pair.product, partner, Event.X₁, Event.X₂, Event.X₃, hy, hz, hk, abs_mul, mul_comm]

/-- The two positive parts are taken separately by family. In particular
the signed sum x + y never replaces |x| + |y| in the incoming mass. -/
theorem full_gain (t : Tags) (g : ℕ → ℕ) (h : Pattern e) :
    (t.pair g e).full.gain = gain e := by
  unfold pair
  split <;> cases h with
  | contact hy hz hk | different hy hz hk | same hy hz hk =>
    simp [Pair.full, Slice.gain, gain, Event.increase, merge, partner, newMass, otherOut,
      hy, hz, hk, add_comm, add_left_comm, add_assoc]

private theorem of_gain (t : Tags) (g : ℕ → ℕ) (p : Pattern e) (hs : size e ≤ Δ)
    (hg : gain e ≤ B * (e.X₁ + e.X₂ + e.X₃)) : (t.pair g e).Local g B Δ := by
  have ho := t.generations g e
  refine ⟨by rw [ho.1, ho.2]; exact min_le_max, ?_, ?_, ?_, ?_, ?_,
    (t.pair_size g p).trans_le hs, ?_⟩
  · unfold pair; split <;> exact abs_nonneg _
  · unfold pair; split <;> exact abs_nonneg _
  · unfold pair; split_ifs <;> simp only <;> positivity
  · unfold pair; split_ifs <;> simp only <;> positivity
  · unfold pair; split <;> exact newMass_nonneg _
  · rw [t.full_gain g p, t.product g p]
    exact hg

theorem pair_local (t : Tags) (g : ℕ → ℕ) (h : Live e) (s : Event.Solver C e)
    (hc : 0 ≤ C) (hb : 2 * C ≤ B) (hs : size e ≤ Δ) (hd : Δ ≤ 1) :
    (t.pair g e).Local g B Δ := by
  apply t.of_gain g (h.pattern s) hs
  exact (gain_bound s hc (hs.trans hd)).trans
    (mul_le_mul_of_nonneg_right hb (by unfold Event.X₁ Event.X₂ Event.X₃; positivity))

theorem of_resolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {δ L : ℝ} (t : Tags) (g : ℕ → ℕ) (h : Live e)
    (r : PrefixLink.Resolution Ω δ L e) (scale : Interaction.Scale L δ)
    (hb : 2 * (44 * L ^ 2) ≤ B) (hs : size e ≤ Δ) (hd : Δ ≤ 1) :
    (t.pair g e).Local g B Δ :=
  t.pair_local g h (r.solver scale le_rfl) (by positivity) hb hs hd

/-- Use the incoming packets from PrefixLink and the pre-event mass cap.
This includes a contact in the size of the pair. -/
theorem of_physical {r : OneStep.Run} {d : PrefixLink.History} {i : ℕ}
    (t : Tags) (g : ℕ → ℕ) (p : PrefixLink.Physical r d) (hi : i < r.last)
    (b : Binary (d.event i)) (s : Event.Solver C (d.event i))
    (hc : 0 ≤ C) (hb : 2 * C ≤ B) (cap : r.A i + r.K i ≤ Δ) (hd : Δ ≤ 1) :
    (t.pair g (d.event i)).Local g B Δ := by
  obtain ⟨ha, hk⟩ := p.incoming hi
  exact t.pair_local g (b.live s) s hc hb ((add_le_add ha hk).trans cap) hd

theorem simplified (t : Tags) (g : ℕ → ℕ) (p : Pattern e)
    (hu : e.u = e.x + e.y) (hv : e.v = e.z) (hl : e.l = e.k) (j : ℕ) :
    ((t.pair g e).view g j).gain = 0 := by
  have zero : (t.pair g e).Local g 0 (size e) := by
    apply t.of_gain g p le_rfl
    exact (gain_le e).trans (by simp [Event.N, Event.M, hu, hv, hl])
  apply le_antisymm
  · cases j with
    | zero => simpa [Pair.view] using zero.gain
    | succ j => simpa only [zero_mul] using zero.next_gain j
  · refine add_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) ?_
    unfold Pair.view Pair.full
    split_ifs <;> first | exact zero.w | exact le_rfl

end Tags

/-- The new secondary sound packet (if any) precedes the new contact.
There is always an incident primary sound, so u is never cut. -/
def births (ε : ℝ) (e : Event) : List ℝ :=
  (if e.z = 0 then InitialFans.split ε e.v else []) ++
  (if e.k = 0 then InitialFans.single e.l else [])

theorem birth_mass (he : 0 < ε) (e : Event) :
    mass ↑(births ε e) = newMass e := by
  have hz : mass 0 = 0 := by simp [mass]
  unfold births newMass
  split_ifs <;> simp [← Multiset.coe_add, (InitialFans.split_output he _).total, hz]

/-- Use signed strengths until the projection to the book. -/
def magnitudes (r : Roster) : Roster := r.map fun z => (z.1, |z.2|)

theorem ids_magnitudes (r : Roster) : Roster.ids (magnitudes r) = Roster.ids r := by
  rw [Roster.ids, magnitudes, Multiset.map_map]
  rfl

theorem magnitudes_add (r s : Roster) :
    magnitudes (r + s) = magnitudes r + magnitudes s := by simp [magnitudes]

theorem magnitudes_one (i : ℕ) (x : ℝ) :
    magnitudes (Roster.one i x) = Roster.one i |x| := by
  by_cases hx : x = 0 <;> simp [magnitudes, Roster.one, hx]

theorem values_one (i : ℕ) (x : ℝ) : Roster.values (Roster.one i x) = front x := by
  by_cases hx : x = 0 <;> simp [Roster.values, Roster.one, front, hx]

theorem values_add (r s : Roster) :
    Roster.values (r + s) = Roster.values r + Roster.values s := by simp [Roster.values]

namespace Tags

def incoming (t : Tags) (e : Event) : Roster :=
  Roster.one t.first e.x + Roster.one t.other (partner e)

def kept (t : Tags) (g : ℕ → ℕ) (e : Event) : Roster :=
  if merge e then Roster.one (t.pair g e).lo e.u
  else Roster.one t.first e.u + Roster.one t.other (otherOut e)

def spawn (t : Tags) (ε : ℝ) (e : Event) : Roster :=
  ↑((births ε e).zipIdx t.base |>.map fun z => (z.2, z.1))

def outgoing (t : Tags) (g : ℕ → ℕ) (ε : ℝ) (e : Event) : Roster :=
  t.kept g e + t.spawn ε e

theorem spawn_values (t : Tags) (ε : ℝ) (e : Event) :
    Roster.values (t.spawn ε e) = ↑(births ε e) := by
  rw [Roster.values, spawn, Multiset.map_coe, List.map_map]
  exact congrArg (fun l : List ℝ => (l : Multiset ℝ)) (List.zipIdx_map_fst ..)

theorem incoming_mass (t : Tags) (p : Pattern e) :
    mass (Roster.values (magnitudes (t.incoming e))) = size e := by
  rw [incoming, magnitudes_add, magnitudes_one, magnitudes_one, values_add,
    values_one, values_one, mass_add, mass_front, mass_front, abs_abs, abs_abs]
  cases p with
  | contact hy hz hk | different hy hz hk | same hy hz hk =>
    simp [partner, size, hy, hz, hk]

theorem spawn_mass (t : Tags) (g : ℕ → ℕ) (he : 0 < ε) (e : Event) :
    mass (Roster.values (magnitudes (t.spawn ε e))) = (t.pair g e).w := by
  have m (r : Roster) : mass (Roster.values (magnitudes r)) = mass (Roster.values r) := by
    simp [mass, Roster.values, magnitudes]
  rw [m, spawn_values, birth_mass he]
  unfold pair
  split <;> rfl

theorem signed_in (t : Tags) (h : Pattern e) :
    Roster.values (t.incoming e) = front e.x + front e.y + front e.z + front e.k := by
  have zero : front 0 = 0 := by simp [front]
  cases h with
  | contact hy hz hk | different hy hz hk | same hy hz hk =>
    simp [incoming, values_add, values_one, partner, hy, hz, hk, zero]

/-- The actual signed output packets. The primary is unsplit, a continuing
secondary is unsplit, and an absent secondary uses the mesh rule at birth. -/
theorem signed_out (t : Tags) (g : ℕ → ℕ) (ε : ℝ) (h : Pattern e) :
    Roster.values (t.outgoing g ε e) =
      front e.u + InitialFans.outgoing ε |e.z| e.v + front e.l := by
  cases h with
  | contact hy hz hk | different hy hz hk | same hy hz hk =>
    simp [outgoing, kept, merge, values_add, values_one, spawn_values, otherOut,
      births, hy, hz, hk, InitialFans.outgoing, ← Multiset.coe_add, add_comm, add_left_comm, add_assoc]

/-- The signed superposition rule produces no new physical labels,
even at a merge or at complete cancellation. -/
theorem no_spawn (t : Tags) (ε : ℝ) (hv : e.v = e.z) (hl : e.l = e.k) :
    t.spawn ε e = 0 := by
  have hb : births ε e = [] := by
    unfold births
    split_ifs <;> simp_all [InitialFans.single]
  simp [spawn, hb]

theorem incoming_eq (t : Tags) (g : ℕ → ℕ) (e : Event) :
    magnitudes (t.incoming e) = Roster.one (t.pair g e).lo (t.pair g e).b +
      Roster.one (t.pair g e).hi (t.pair g e).a := by
  unfold pair
  split <;> simp [incoming, magnitudes_add, magnitudes_one, add_comm]

theorem kept_eq (t : Tags) (g : ℕ → ℕ) (e : Event) :
    magnitudes (t.kept g e) = Roster.one (t.pair g e).lo (t.pair g e).u +
      (if (t.pair g e).same then 0 else Roster.one (t.pair g e).hi (t.pair g e).v) := by
  unfold kept pair
  split_ifs <;> simp_all [magnitudes_add, magnitudes_one, add_comm]

theorem spawn_nodup (t : Tags) (ε : ℝ) (e : Event) :
    ((t.spawn ε e).map Prod.fst).Nodup := by
  rw [spawn, Multiset.map_coe, List.map_map]
  change (↑(((births ε e).zipIdx t.base).map Prod.snd) : Multiset ℕ).Nodup
  rw [List.zipIdx_map_snd, Multiset.coe_nodup]
  exact List.nodup_range'

theorem spawn_ge {f : ℕ} (hf : f ∈ Roster.ids (magnitudes (t.spawn ε e))) :
    t.base ≤ f := by
  simp only [Roster.ids, magnitudes, spawn, Multiset.map_coe, List.map_map,
    Multiset.mem_toFinset, Multiset.mem_coe] at hf
  change f ∈ ((births ε e).zipIdx t.base).map Prod.snd at hf
  rw [List.zipIdx_map_snd, List.mem_range'] at hf
  omega

/-- Write the next generation only at the indices assigned at this event. -/
def assign (t : Tags) (g : ℕ → ℕ) (ε : ℝ) (e : Event) (f : ℕ) : ℕ :=
  if f ∈ Roster.ids (magnitudes (t.spawn ε e)) then max (g t.first) (g t.other) + 1
  else g f

theorem old {f : ℕ} (h : f < t.base) (g : ℕ → ℕ) (ε : ℝ) (e : Event) :
    t.assign g ε e f = g f :=
  ite_eq_right (fun hf => h.not_ge (spawn_ge hf))

structure Valid (t : Tags) : Prop where
  distinct : t.first ≠ t.other
  first : t.first < t.base
  other : t.other < t.base

theorem Valid.pair (ht : t.Valid) (g : ℕ → ℕ) (ε : ℝ) (e : Event) :
    t.pair (t.assign g ε e) e = t.pair g e := by
  simp only [Tags.pair, old ht.first, old ht.other]

theorem Valid.born (ht : t.Valid) (g : ℕ → ℕ) {f : ℕ}
    (hf : f ∈ Roster.ids (magnitudes (t.spawn ε e))) :
    t.assign g ε e f = t.assign g ε e (t.pair g e).hi + 1 := by
  have hi := (t.generations (t.assign g ε e) e).2
  rw [ht.pair, old ht.first, old ht.other] at hi
  rw [hi, assign, ite_eq_left hf]

/-- Locality survives the actual extension of the generation function. -/
theorem Valid.local_assigned (ht : t.Valid) (g : ℕ → ℕ) (ε : ℝ) (h : Live e)
    (s : Event.Solver C e) (hc : 0 ≤ C) (hb : 2 * C ≤ B) (hs : size e ≤ Δ) (hd : Δ ≤ 1) :
    (t.pair g e).Local (t.assign g ε e) B Δ := by
  rw [← ht.pair g ε e]
  exact t.pair_local _ h s hc hb hs hd

/-- At each cutoff the Pair.view slots read off the actual continuing
labels. Even equal newborn pieces are retained with multiplicity and
their total mass is exactly the last slot of the slice. -/
theorem Valid.filtered (ht : t.Valid) (g : ℕ → ℕ) (he : 0 < ε) (e : Event) (j : ℕ) :
    let G := t.assign g ε e
    let s := (t.pair g e).view G j
    let newborn := Roster.tail G j (magnitudes (t.spawn ε e))
    Roster.tail G j (magnitudes (t.incoming e)) = front s.x + front s.y + front s.z ∧
    Roster.tail G j (magnitudes (t.outgoing g ε e)) = front s.u + front s.v + newborn ∧
    mass newborn = s.w := by
  let G := t.assign g ε e
  have ho : G (t.pair g e).lo ≤ G (t.pair g e).hi := by
    rw [← ht.pair g ε e, (t.generations G e).1, (t.generations G e).2]
    exact min_le_max
  have born : ∀ f ∈ Roster.ids (magnitudes (t.spawn ε e)), G f = G (t.pair g e).hi + 1 :=
    fun _ hf => ht.born g hf
  have hz : front 0 = 0 := by simp [front]
  have hm : mass 0 = 0 := by simp [mass]
  have ht0 : Roster.tail G j 0 = 0 := by simp [Roster.tail, Roster.values]
  dsimp only [G] at ho born ht0 ⊢
  rw [t.incoming_eq g, outgoing, magnitudes_add, kept_eq]
  cases hs : (t.pair g e).same <;>
    simp only [Pair.view, Pair.full, hs, Bool.false_eq_true, ↓reduceIte,
      Roster.tail_add, Roster.tail_one, Roster.tail_uniform born, ht0] <;>
    split_ifs <;> first | omega | simp [hz, hm, t.spawn_mass g he]

/-- A book need only agree with the generation assignment on the new
labels. Other entries can already record generations for later events. -/
theorem update {b : Book} {i : ℕ} {r : Roster} (ht : t.Valid) (he : 0 < ε) (h : Live e)
    (event : b.event i = t.pair b.gen e)
    (spawn : b.spawn i = magnitudes (t.spawn ε e))
    (tags : ∀ f ∈ Roster.ids (t.spawn ε e), b.gen f = t.assign b.gen ε e f)
    (away : t.first ∉ Roster.ids r ∧ t.other ∉ Roster.ids r)
    (pre : b.live i = magnitudes (t.incoming e) + r)
    (post : b.live (i+1) = magnitudes (t.outgoing b.gen ε e) + r) :
    b.Update i := by
  constructor
  · intro f hf
    rw [Book.born, spawn] at hf
    have htag := tags f (by rwa [← ids_magnitudes])
    rw [htag, event, (t.generations b.gen e).2, assign, ite_eq_left hf]
  · rw [spawn, event, spawn_mass t b.gen he]
  · rw [event, pair]
    split
    · exact ht.distinct.symm
    · exact ht.distinct
  · rw [event, pair]
    split <;> simp [h.first, h.other]
  · refine ⟨r, ?_, ?_, ?_⟩
    · rw [event, pair]
      split <;> first | exact away.1 | exact away.2
    · rw [pre, event, t.incoming_eq b.gen]
    · rw [post, event, spawn, outgoing, magnitudes_add, kept_eq]

/-- Read both local book obligations from one signed replacement.
The only size hypothesis concerns the actual pre-event roster. The
generation map is obtained by writing the new labels into g. -/
theorem Valid.replacement {b : Book} {i : ℕ} {r : Roster} (ht : t.Valid) (he : 0 < ε)
    (binary : Binary e) (s : Event.Solver C e) (hc : 0 ≤ C) (hb : 2 * C ≤ B)
    (cap : mass (Roster.values (b.live i)) ≤ Δ) (hd : Δ ≤ 1)
    (gen : b.gen = t.assign g ε e) (event : b.event i = t.pair g e)
    (spawn : b.spawn i = magnitudes (t.spawn ε e))
    (away : t.first ∉ Roster.ids r ∧ t.other ∉ Roster.ids r)
    (pre : b.live i = magnitudes (t.incoming e) + r)
    (post : b.live (i+1) = magnitudes (t.outgoing g ε e) + r) :
    (b.event i).Local b.gen B Δ ∧ b.Update i := by
  have h := binary.live s
  rw [pre, values_add, mass_add, t.incoming_mass (h.pattern s)] at cap
  have hs := (le_add_of_nonneg_right (mass_nonneg _)).trans cap
  constructor
  · rw [event, gen]
    exact ht.local_assigned g ε h s hc hb hs hd
  · apply update ht he h _ spawn _ away pre
    · rw [gen, outgoing, kept, ht.pair]
      exact post
    · rw [gen, ht.pair, event]
    · intro f hf
      rw [gen, assign, ite_eq_left (by rwa [ids_magnitudes]), assign,
        ite_eq_left (by rwa [ids_magnitudes]), old ht.first, old ht.other]

end Tags

end LocalGeneration
end PeriodicEuler
end
end
