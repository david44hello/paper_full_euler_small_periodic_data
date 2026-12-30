-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.FreeFlight
public import PeriodicEuler.LocalGeneration
public import PeriodicEuler.TransverseGeneration

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace TurnCount

open Finiteness Crossings PrefixLink.CrossingGeometry
open LocalGeneration TransverseGeneration
open scoped Classical
set_option autoImplicit false

/-! Lemma 2.5, counting in a unit interval. Keep the physical tracks of the
marked diagram, including zero length flights. A lift may change by an
arbitrary integer at each edit. A nonphysical label is its PP birth index. -/

variable {C v Δ ε θ J B H V : ℝ} {i j k f g : ℕ} {d : Diagram} {b : Book}
  {t : Marks} {tags : ℕ → Tags}

/-- Number of unit intervals met by [0,C], counting a possible closed endpoint. -/
def turns (C : ℝ) : ℕ := ⌊C⌋₊ + 1

/-- Positions of two labels at a common time, faster label first. -/
structure Sample where
  time : ℝ
  x : ℝ
  y : ℝ

namespace Sample

def meet (a : Sample) := Int.fract a.y = Int.fract a.x
def point (a : Sample) := (a.time, Int.fract a.x)

/-- Relative travel on the covering line. At a change of representatives the
integer correction cancels the change of lift. The last field keeps the site
even on a block of simultaneous replacements. -/
structure Travel (v C : ℝ) (a z : Sample) : Prop where
  order : a.time ≤ z.time
  bounds : ∃ m : ℤ, v * (z.time - a.time) ≤ (a.y - a.x) - (z.y - z.x) + m ∧
    (a.y - a.x) - (z.y - z.x) + m ≤ C * (z.time - a.time)
  sync : a.time = z.time → Int.fract a.x = Int.fract z.x

variable {a u z : Sample}

theorem Travel.trans (h : Travel v C a u) (h' : Travel v C u z) : Travel v C a z := by
  refine ⟨h.order.trans h'.order, ?_, ?_⟩
  · obtain ⟨m, hm, hm'⟩ := h.bounds
    obtain ⟨n, hn, hn'⟩ := h'.bounds
    refine ⟨m+n, ?_, ?_⟩ <;> push_cast
    · linarith only [hm, hn]
    · linarith only [hm', hn']
  · intro e
    exact (h.sync (le_antisymm h.order (h'.order.trans_eq e.symm))).trans
      (h'.sync (le_antisymm h'.order (e.symm.trans_le h.order)))

theorem Travel.edit (he : a.time = z.time) (hx : Int.fract a.x = Int.fract z.x)
    (hy : Int.fract a.y = Int.fract z.y) : Travel v C a z := by
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp hx
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.mp hy
  refine ⟨he.le, ⟨m-n, ?_, ?_⟩, fun _ => hx⟩ <;>
    rw [he, sub_self, mul_zero, Int.cast_sub] <;> linarith only [hm, hn]

/-- Two meetings at different times require at least one complete turn. -/
theorem Travel.separation (h : Travel v C a z) (hv : 0 < v) (ha : a.meet) (hz : z.meet)
    (hlt : a.time < z.time) : 1 ≤ C * (z.time - a.time) := by
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp ha
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.mp hz
  obtain ⟨l, hl, hu⟩ := h.bounds
  rw [hm, hn, ← Int.cast_sub, ← Int.cast_add] at hl hu
  have pos : (0 : ℝ) < ↑(m - n + l) := (mul_pos hv (sub_pos.mpr hlt)).trans_le hl
  have one : 1 ≤ m - n + l := Int.add_one_le_of_lt (by exact_mod_cast pos)
  exact le_trans (by exact_mod_cast one) hu

theorem Travel.same_point (h : Travel v C a z) (hv : 0 < v) (hc : 0 ≤ C)
    (ha : a.meet) (hz : z.meet) (ht : 0 ≤ a.time)
    (eq : ⌊C * a.time⌋₊ = ⌊C * z.time⌋₊) : a.point = z.point := by
  rcases h.order.eq_or_lt with he | hl
  · exact Prod.ext he (h.sync he)
  have low := Nat.floor_le (mul_nonneg hc ht)
  rw [eq] at low
  have sep := h.separation hv ha hz hl
  linarith only [low, Nat.lt_floor_add_one (C * z.time), sep]

/-- Charge a meeting to the integer part of C times its time. The injection
is proved from travel and distinct spacetime sites. -/
theorem count {s : Finset ℕ} (a : ℕ → Sample) (hv : 0 < v) (hc : 0 ≤ C)
    (hits : ∀ i ∈ s, (a i).meet)
    (clock : ∀ i ∈ s, (a i).time ∈ Set.Icc (0 : ℝ) 1)
    (compare : ∀ i ∈ s, ∀ j ∈ s, Travel v C (a i) (a j) ∨ Travel v C (a j) (a i))
    (unique : ∀ i ∈ s, ∀ j ∈ s, (a i).point = (a j).point → i = j) :
    s.card ≤ turns C := by
  rw [← Finset.card_range (turns C)]
  refine Finset.card_le_card_of_injOn (fun i => ⌊C * (a i).time⌋₊) ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
      (Nat.floor_mono (mul_le_of_le_one_right hc (clock i hi).2)))
  · intro i hi j hj e
    apply unique i hi j hj
    rcases compare i hi j hj with h | h
    · exact h.same_point hv hc (hits i hi) (hits j hj) (clock i hi).1 e
    · exact (h.same_point hv hc (hits j hj) (hits i hi) (clock j hj).1 e.symm).symm

end Sample

/-- A diagram observation uses a closed flight, so the same time can
be represented at either side of an edit. -/
structure Stamp where
  row : ℕ
  offset : ℝ

namespace Stamp

variable {F G : ℕ → Track} {len : ℕ → ℝ} {p q : Stamp}

def read (d : Diagram) (F G : ℕ → Track) (p : Stamp) : Sample :=
  ⟨d.time p.row + p.offset, (F p.row).x p.offset, (G p.row).x p.offset⟩

def fits (len : ℕ → ℝ) (p : Stamp) := 0 ≤ p.offset ∧ p.offset ≤ len p.row

def before (p q : Stamp) := p.row ≤ q.row ∧ (p.row = q.row → p.offset ≤ q.offset)

theorem total (p q : Stamp) : p.before q ∨ q.before p := by
  unfold before
  rcases lt_trichotomy p.row q.row with h | h | h
  · exact .inl ⟨h.le, fun e => (h.ne e).elim⟩
  · rcases le_total p.offset q.offset with h' | h'
    · exact .inl ⟨h.le, fun _ => h'⟩
    · exact .inr ⟨h.ge, fun _ => h'⟩
  · exact .inr ⟨h.le, fun e => (h.ne e).elim⟩

def joins (d : Diagram) (F : ℕ → Track) (k : ℕ) :=
  Int.fract ((F k).x (d.dt k)) = Int.fract ((F (k+1)).x 0)

private theorem flight {x y : ℝ} (h : Relative v C (len i) (gap (F i) (G i)))
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ len i) :
    Sample.Travel v C (read d F G ⟨i,x⟩) (read d F G ⟨i,y⟩) := by
  refine ⟨add_le_add_right hxy _, ⟨0, ?_⟩, ?_⟩
  · simp only [read, Int.cast_zero, add_zero, add_sub_add_left_eq_sub]
    rcases hxy.eq_or_lt with rfl | hl
    · simp
    · exact h.speed _ _ hx hl hy
  · intro he
    exact congrArg (fun z => Int.fract ((F i).x z)) (add_left_cancel he)

/-- Concatenate the two partial flights and all intervening complete flights.
Relative speed is required only while the labels coexist. -/
theorem travel (hp : p.fits len) (hq : q.fits len) (h : p.before q)
    (speed : ∀ k, p.row ≤ k → k ≤ q.row → Relative v C (len k) (gap (F k) (G k)))
    (step : ∀ k, p.row ≤ k → k < q.row → 0 ≤ len k ∧ len k = d.dt k ∧
      joins d F k ∧ joins d G k) :
    Sample.Travel v C (p.read d F G) (q.read d F G) := by
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  change i ≤ j ∧ (i = j → x ≤ y) at h
  change 0 ≤ y ∧ y ≤ len j at hq
  change ∀ k, i ≤ k → k ≤ j → _ at speed
  change ∀ k, i ≤ k → k < j → _ at step
  induction j generalizing y with
  | zero =>
    have e : i = 0 := Nat.eq_zero_of_le_zero h.1
    subst i
    exact flight (speed 0 le_rfl le_rfl) hp.1 (h.2 rfl) hq.2
  | succ j ih =>
    rcases h.1.eq_or_lt with e | lt
    · subst i
      exact flight (speed _ le_rfl le_rfl) hp.1 (h.2 rfl) hq.2
    have le : i ≤ j := Nat.le_of_lt_succ lt
    obtain ⟨hy, e, hf, hg⟩ := step j le (Nat.lt_succ_self _)
    have prev := ih (len j) ⟨le, fun eq => by subst i; exact hp.2⟩ ⟨hy, le_rfl⟩
      (fun k a b => speed k a (by omega)) (fun k a b => step k a (by omega))
    have seam : Sample.Travel v C (read d F G ⟨j,len j⟩) (read d F G ⟨j+1,0⟩) := by
      rw [e]
      exact .edit (by simp [read, Diagram.dt]) hf hg
    exact (prev.trans seam).trans (flight (speed _ h.1 le_rfl) le_rfl hq.1 hq.2)

end Stamp


/-- The allocation pointer may skip unused numbers. The last clause only
specifies the simplified solver's two secondary outputs below threshold. -/
structure Tagged (d : Diagram) (b : Book) (tags : ℕ → Tags) (ε θ : ℝ) : Prop where
  initial : ∀ f ∈ b.initial, f < (tags 0).base
  next : ∀ i < b.n, (tags i).base + (births ε (d.event i)).length ≤ (tags (i+1)).base
  pair : ∀ i < b.n, b.event i = (tags i).pair b.gen (d.event i)
  spawn : ∀ i < b.n, b.spawn i = magnitudes ((tags i).spawn ε (d.event i))
  simplified : ∀ i < b.n, (b.event i).product < θ →
    (d.event i).v = (d.event i).z ∧ (d.event i).l = (d.event i).k

namespace Tagged

theorem birth (h : Tagged d b tags ε θ) (i : ℕ) (hi : i < b.n) (f : ℕ)
    (hf : f ∈ b.born i) : θ ≤ (b.event i).product := by
  by_contra! lt
  obtain ⟨hv, hl⟩ := h.simplified i hi lt
  rw [Book.born, h.spawn i hi, ids_magnitudes, Tags.no_spawn _ _ hv hl] at hf
  simp [Roster.ids] at hf

theorem interval (h : Tagged d b tags ε θ) (hi : i < b.n) (hf : f ∈ b.born i) :
    (tags i).base ≤ f ∧ f < (tags (i+1)).base := by
  rw [Book.born, h.spawn i hi, ids_magnitudes] at hf
  simp only [Roster.ids, Tags.spawn, Multiset.map_coe, List.map_map,
    Multiset.mem_toFinset, Multiset.mem_coe] at hf
  change f ∈ ((births ε (d.event i)).zipIdx (tags i).base).map Prod.snd at hf
  rw [List.zipIdx_map_snd, List.mem_range'] at hf
  have := h.next i hi
  omega

theorem old (h : Tagged d b tags ε θ) (a : Edits b C Δ) (hi : i ≤ b.n)
    (hk : k ≤ i) (hf : f ∈ Roster.ids (b.live k)) : f < (tags i).base := by
  induction i generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact h.initial f hf
  | succ i ih =>
    have prev {j : ℕ} (hj : j ≤ i) (mem : f ∈ Roster.ids (b.live j)) :
        f < (tags (i+1)).base :=
      (ih (by omega) hj mem).trans_le ((Nat.le_add_right _ _).trans (h.next i hi))
    rcases hk.eq_or_lt with rfl | lt
    · rcases Finset.mem_union.mp ((a.update i hi).survivors hf) with p | p
      · exact prev le_rfl p
      · exact (h.interval hi p).2
    · exact prev (by omega) hf

theorem fresh (h : Tagged d b tags ε θ) (a : Edits b C Δ)
    (i : ℕ) (hi : i < b.n) (k : ℕ) (hk : k ≤ i) :
    Disjoint (b.born i) (Roster.ids (b.live k)) :=
  Finset.disjoint_left.mpr fun _ hf hg =>
    (h.old a hi.le hk hg).not_ge (h.interval hi hf).1

/-- A continuing slot is either the old label or empty. -/
private theorem one_le (f : ℕ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (Roster.one f x).map Prod.fst ≤ (Roster.one f y).map Prod.fst := by
  by_cases hx : x = 0 <;> simp [Roster.one, hy, hx]

private theorem survived (a : b.Update i) :
    (b.live (i+1)).map Prod.fst ≤ (b.live i).map Prod.fst + (b.spawn i).map Prod.fst := by
  obtain ⟨r, _, pre, post⟩ := a.edit
  rw [pre, post]
  simp only [Multiset.map_add]
  rw [add_right_comm _ ((b.spawn i).map Prod.fst)]
  refine add_le_add_left (add_le_add_left (add_le_add (one_le _ _ a.incoming.2) ?_) _) _
  split
  · simp
  · exact one_le _ _ a.incoming.1

theorem nodup (h : Tagged d b tags ε θ) (a : Edits b C Δ)
    (init : ((b.live 0).map Prod.fst).Nodup) (hi : i ≤ b.n) :
    ((b.live i).map Prod.fst).Nodup := by
  induction i with
  | zero => exact init
  | succ i ih =>
    apply Multiset.nodup_of_le (survived (a.update i hi))
    refine Multiset.nodup_add.mpr ⟨ih (by omega), ?_, ?_⟩
    · rw [h.spawn i hi, magnitudes, Multiset.map_map]
      exact Tags.spawn_nodup _ _ _
    · exact Multiset.disjoint_left.mpr fun {_} hf hg =>
        Finset.disjoint_left.mp (h.fresh a i hi i le_rfl)
          (Multiset.mem_toFinset.mpr hg) (Multiset.mem_toFinset.mpr hf)

private theorem mass_bound (a : Edits b C Δ) (hi : i < b.n) : (b.event i).w ≤ Δ := by
  have ht := a.total (i+1) hi
  obtain ⟨r, _, _, post⟩ := (a.update i hi).edit
  rw [post] at ht
  simp only [values_add, UnitInteractions.mass_add] at ht
  rw [← (a.update i hi).newborn]
  exact le_trans ((le_add_of_nonneg_left (add_nonneg
    (UnitInteractions.mass_nonneg _) (UnitInteractions.mass_nonneg _))).trans
    (le_add_of_nonneg_right (UnitInteractions.mass_nonneg _))) ht

/-- Count actual split pieces. At most one secondary sound packet and
one contact can start here. Their mass fits in the post-event roster. -/
theorem fan (h : Tagged d b tags ε θ) (a : Edits b C Δ) (he : 0 < ε)
    (i : ℕ) (hi : i < b.n) : (b.born i).card ≤ ⌈3 + Δ / ε⌉₊ := by
  have card : (b.born i).card ≤ (births ε (d.event i)).length := by
    rw [Book.born, h.spawn i hi, ids_magnitudes, Roster.ids]
    apply (Multiset.toFinset_card_le _).trans
    simp [Tags.spawn]
  have hm := mass_bound a hi
  rw [h.pair i hi] at hm
  have bound : newMass (d.event i) ≤ Δ := by
    unfold Tags.pair at hm
    split at hm <;> exact hm
  have pieces (e : UnitInteractions.Event) :
      ((births ε e).length : ℝ) ≤ 2 + newMass e / ε := by
    have hs := InitialFans.split_count he e.v
    have hl := div_nonneg (abs_nonneg e.l) he.le
    unfold births newMass
    rw [List.length_append, Nat.cast_add, add_div]
    unfold InitialFans.single
    split_ifs <;> simp only [List.length_nil, List.length_cons, Nat.cast_zero, Nat.cast_add,
      Nat.cast_one, zero_div] <;> linarith only [hs, hl]
  have total : ((births ε (d.event i)).length : ℝ) ≤ 3 + Δ / ε :=
    (pieces _).trans (add_le_add (by norm_num) (div_le_div_of_nonneg_right bound he.le))
  exact card.trans (by exact_mod_cast total.trans (Nat.le_ceil _))

end Tagged


/-- The elementary roster properties needed for motion. In particular these
do not require a crossing estimate or any bound on the number of events. -/
structure Rows (d : Diagram) (b : Book) (t : Marks) : Prop where
  layout : d.Layout b.n
  labels : t.Labels d b
  update : ∀ i < b.n, b.Update i
  fresh : ∀ i < b.n, ∀ k < i, Disjoint (b.born i) (Roster.ids (b.live k))
  nodup : ∀ i ≤ b.n, ((b.live i).map Prod.fst).Nodup

theorem Tagged.rows (h : Tagged d b tags ε θ) (a : Edits b C Δ) (lay : d.Layout b.n)
    (lab : t.Labels d b) (init : ((b.live 0).map Prod.fst).Nodup) : Rows d b t :=
  ⟨lay, lab, a.update, fun i hi k hk => h.fresh a i hi k hk.le, fun _ => h.nodup a init⟩

def alive (b : Book) (i f : ℕ) := f ∈ Roster.ids (b.live i)

/-- Outside its lifetime this value is immaterial. -/
def track (t : Marks) (f i : ℕ) : Track :=
  if h : ∃ u, (f,u) ∈ t.row i then h.choose else ⟨fun _ => 0, 0⟩

namespace Rows

theorem between (r : Rows d b t) (hj : j ≤ b.n) (left : alive b i f) (right : alive b j f)
    (hik : i ≤ k) (hkj : k ≤ j) : alive b k f := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact right
  | succ j ih =>
    rcases hkj.eq_or_lt with rfl | lt
    · exact right
    rcases Finset.mem_union.mp ((r.update j hj).survivors right) with old | new
    · exact ih (by omega) old (by omega)
    rcases hik.eq_or_lt with rfl | h
    · exact left
    exact (Finset.disjoint_left.mp (r.fresh j hj i (by omega)) new left).elim

theorem front (r : Rows d b t) (hi : i ≤ b.n) (hf : alive b i f) : f ∈ b.fronts := by
  induction i with
  | zero => exact Finset.mem_union_left _ hf
  | succ i ih =>
    rcases Finset.mem_union.mp ((r.update i hi).survivors hf) with old | new
    · exact ih (by omega) old
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, new⟩)

theorem live_iff (r : Rows d b t) (hi : i ≤ b.n) :
    alive b i f ↔ ∃ u, (f,u) ∈ t.row i := by
  rw [alive, r.labels.live i hi]
  simp [Roster.ids, Marks.bookRow, Function.comp_def]

theorem mem (r : Rows d b t) (hi : i ≤ b.n) (hf : alive b i f) :
    (f,track t f i) ∈ t.row i := by
  have ex := (r.live_iff hi).mp hf
  rw [track, dite_eq_left ex]
  exact ex.choose_spec

theorem eq (r : Rows d b t) (hi : i ≤ b.n) {u : Track} (hu : (f,u) ∈ t.row i) :
    track t f i = u := by
  have nd := r.nodup i hi
  rw [r.labels.live i hi, Marks.bookRow, Multiset.map_coe, List.map_map,
    Multiset.coe_nodup] at nd
  change ((t.row i).map Prod.fst).Nodup at nd
  exact congrArg Prod.snd (List.inj_on_of_nodup_map nd
    (r.mem hi ((r.live_iff hi).mpr ⟨u,hu⟩)) hu rfl)

theorem path (r : Rows d b t) (hi : i < b.n) (hf : alive b i f) :
    track t f i ∈ d.paths i (t.family f) := by
  rw [← r.labels.paths i hi]
  exact List.mem_map.mpr ⟨(f,_), List.mem_filter.mpr ⟨r.mem hi.le hf,
    decide_eq_true ⟨rfl, Nat.zero_le _⟩⟩, rfl⟩

private def location (s : ℝ) (z : ℕ × Track) := (z.1, Int.fract (z.2.x s))

private theorem align {l w : List (ℕ × Track)} {s : ℝ} (h : Marks.Aligned s l w) :
    (l.map (location s)).Perm (w.map (location 0)) := by
  obtain ⟨a, c, rfl, h⟩ := h
  apply ((List.perm_append_comm (l₁ := a) (l₂ := c)).map (location s)).trans
  generalize c ++ a = l at h ⊢
  induction h with
  | nil => exact .nil
  | @cons z w _ _ he _ ih =>
    have e : location s z = location 0 w := Prod.ext he.1 (congrArg Front.x he.2)
    rw [List.map_cons, List.map_cons, e]
    exact .cons _ ih

private theorem away_iff (r : Rows d b t) (hi : i ≤ b.n) (hf : alive b i f)
    (s x y : ℝ) :
    (f,y) ∈ (Marks.bystanders x s (t.row i)).map (location s) ↔
      Int.fract ((track t f i).x s) = y ∧ y ≠ Int.fract x := by
  constructor
  · intro hm
    obtain ⟨⟨g,u⟩, hgu, e⟩ := List.mem_map.mp hm
    obtain ⟨hu, ha⟩ := List.mem_filter.mp hgu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [r.eq hi hu]
    exact ⟨rfl, fun e => by simp [atSite, Marks.frame, snapshot, e] at ha⟩
  · rintro ⟨rfl,ha⟩
    exact List.mem_map.mpr ⟨(f,_), List.mem_filter.mpr ⟨r.mem hi hf,
      by simp [atSite, Marks.frame, snapshot, ha]⟩, rfl⟩

/-- A surviving label is either a matched bystander on both sides, or
at the interaction site on both sides. No speed or matching at zero
duration has to be postulated. -/
theorem joins (r : Rows d b t) (hi : i < b.n) (hf : alive b i f) (hg : alive b (i+1) f) :
    Stamp.joins d (track t f) i := by
  have eqv (y : ℝ) := (r.away_iff hi.le hf (d.dt i) (d.site i) y).symm.trans
    ((align (r.labels.unchanged i hi)).mem_iff.trans (r.away_iff hi hg 0 (d.site i) y))
  unfold Stamp.joins
  by_cases h : Int.fract ((track t f i).x (d.dt i)) = Int.fract (d.site i)
  · by_cases h' : Int.fract ((track t f (i+1)).x 0) = Int.fract (d.site i)
    · exact h.trans h'.symm
    · exact ((eqv _).mpr ⟨rfl,h'⟩).1
  · exact ((eqv _).mp ⟨rfl,h⟩).1.symm

end Rows


/-- Incidence of a physical label at the end of a flight. -/
def arrives (d : Diagram) (b : Book) (t : Marks) (i f : ℕ) :=
  alive b i f ∧ Int.fract ((track t f i).x (d.dt i)) = Int.fract (d.site i)

namespace Rows

theorem arrival (r : Rows d b t) (hi : i < b.n) {u : Track} {a : ℝ}
    (h : t.Arrives d i f u a) : arrives d b t i f :=
  ⟨(r.live_iff hi.le).mpr ⟨u,h.1⟩, by rw [r.eq hi.le h.1]; exact h.2.1⟩

private theorem clock (r : Rows d b t) (hi : i ≤ b.n) :
    d.time i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨r.layout.zero.symm.trans_le (r.layout.time_le (Nat.zero_le _) hi),
    (r.layout.time_le hi le_rfl).trans r.layout.horizon⟩

/-- Count any selection of meetings of the same two physical labels, with
the order determined by speed, independently of their generations. -/
theorem physical (r : Rows d b t) (hv : 0 < v) (hc : 0 ≤ C)
    (speed : ∀ k < b.n, Speeds v C (d.dt k) (d.paths k (t.family f)) (d.paths k (t.family g)))
    {s : Finset ℕ} (hits : ∀ i ∈ s, i < b.n ∧ arrives d b t i f ∧ arrives d b t i g) :
    s.card ≤ turns C := by
  let p : ℕ → Stamp := fun i => ⟨i,d.dt i⟩
  let a := fun i => (p i).read d (track t f) (track t g)
  have fits (i : ℕ) (hi : i ∈ s) : (p i).fits d.dt :=
    ⟨sub_nonneg.mpr (r.layout.forward i (hits i hi).1), le_rfl⟩
  have time (i : ℕ) : (a i).time = d.time (i+1) := by simp [a, p, Stamp.read, Diagram.dt]
  have site (i : ℕ) (hi : i ∈ s) : (a i).point = d.point i :=
    Prod.ext (time i) (hits i hi).2.1.2
  have go (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (le : i ≤ j) :
      Sample.Travel v C (a i) (a j) := by
    obtain ⟨_, fi, gi⟩ := hits i hi
    obtain ⟨jb, fj, gj⟩ := hits j hj
    have liveF {k : ℕ} := r.between (k := k) jb.le fi.1 fj.1
    have liveG {k : ℕ} := r.between (k := k) jb.le gi.1 gj.1
    refine Stamp.travel (fits i hi) (fits j hj) ⟨le, fun e => le_of_eq (congrArg d.dt e)⟩ ?_ ?_
    · intro k ik kj
      have kb : k < b.n := lt_of_le_of_lt kj jb
      exact speed k kb _ (r.path kb (liveF ik kj)) _ (r.path kb (liveG ik kj))
    · intro k ik kj
      have kb : k < b.n := lt_trans kj jb
      exact ⟨sub_nonneg.mpr (r.layout.forward k kb), rfl,
        r.joins kb (liveF ik kj.le) (liveF (Nat.le_succ_of_le ik) kj),
        r.joins kb (liveG ik kj.le) (liveG (Nat.le_succ_of_le ik) kj)⟩
  refine Sample.count a hv hc ?_ ?_ ?_ ?_
  · intro i hi
    exact (hits i hi).2.2.2.trans (hits i hi).2.1.2.symm
  · intro i hi
    rw [time]
    exact r.clock (hits i hi).1
  · intro i hi j hj
    exact (le_total i j).imp (go i hi j hj) (go j hj i hi)
  · intro i hi j hj eq
    rw [site i hi, site j hj] at eq
    exact r.layout.distinct i (hits i hi).1 j (hits j hj).1 eq

/-- The physical-pair field of Book.Counting. Positive speed gaps may
vary with the nonempty flight, as in the marked accounting theorem. -/
theorem turns (r : Rows d b t) (hc : 0 < C)
    (move : ∀ i < b.n, 0 < d.dt i → ∃ v, 0 < v ∧ d.Motion v C i) (p : ℕ × ℕ) :
    ((b.different (Finset.range b.n)).filter fun i => b.labels i = p).card ≤
      TurnCount.turns C := by
  let s := (b.different (Finset.range b.n)).filter fun i => b.labels i = p
  have hits (i : ℕ) (hi : i ∈ s) :
      i < b.n ∧ arrives d b t i p.1 ∧ arrives d b t i p.2 ∧ t.family p.1 ≠ t.family p.2 := by
    obtain ⟨hm, eq⟩ := Finset.mem_filter.mp hi
    obtain ⟨h, hne⟩ := Finset.mem_filter.mp hm
    have ib := Finset.mem_range.mp h
    rw [← eq]
    exact ⟨ib, r.arrival ib (r.labels.high i ib), r.arrival ib (r.labels.low i ib),
      fun e => hne ((r.labels.same i ib).mpr e)⟩
  change s.card ≤ _
  rcases s.eq_empty_or_nonempty with e | ⟨i,hi⟩
  · simp [e]
  obtain ⟨v,hv,_,motion⟩ := Diagram.Motion.uniform r.layout le_rfl hc move
  rcases Marks.speed_order motion (hits i hi).2.2.2 with sp | sp
  · exact r.physical hv hc.le sp fun k hk =>
      ⟨(hits k hk).1, (hits k hk).2.1, (hits k hk).2.2.1⟩
  · exact r.physical hv hc.le sp fun k hk =>
      ⟨(hits k hk).1, (hits k hk).2.2.1, (hits k hk).2.1⟩

end Rows


/-- Mixed events can occur in the last partial flight. Its physical tracks
are the tracks marked in row n, up to the end H of this prefix. -/
def span (d : Diagram) (n : ℕ) (H : ℝ) (i : ℕ) :=
  if i = n then H - d.time i else d.dt i

/-- A rigid nonphysical line from event f, written in the local clock of row i. -/
def ray (d : Diagram) (V : ℝ) (f i : ℕ) : Track :=
  ⟨fun s => d.site f + V * (d.time i + s - d.time (f+1)), 0⟩

theorem ray_joins : Stamp.joins d (ray d V f) i := by
  simp [Stamp.joins, ray, Diagram.dt]

/-- All birth sites use the same relative speeds. -/
theorem ray_relative {u : Track} {T : ℝ}
    (h : Relative v C T (fun s => u.x s - V * s)) :
    Relative v C T (gap (ray d V f i) u) := by
  have eq : gap (ray d V f i) u = fun s =>
      (u.x s - V * s) - (d.site f + V * (d.time i - d.time (f+1))) := by
    funext s
    unfold gap ray
    dsimp
    ring
  rw [eq]
  refine ⟨h.continuous.sub continuousOn_const, ?_⟩
  intro x y hx hxy hy
  rw [sub_sub_sub_cancel_right]
  exact h.speed x y hx hxy hy

def mixedPoint (d : Diagram) (V : ℝ) (f : ℕ) (p : Stamp) :=
  (d.time p.row + p.offset, Int.fract ((ray d V f p.row).x p.offset))

def mixedHit (d : Diagram) (t : Marks) (V : ℝ) (f g : ℕ) (p : Stamp) :=
  ∃ u, (g,u) ∈ t.row p.row ∧ Int.fract (u.x p.offset) = (mixedPoint d V f p).2

/-- Read the mixed incidence from a pending free-flight pair. Representatives
of both tracks can differ from the scene's representatives by any integer. -/
theorem mixedHit.of_incoming {ι : Type*} {F : FreeFlight.Scene ι} {q : ι × ι}
    {p : Stamp} {u : Track} (h : F.Incoming q) (hu : (g,u) ∈ t.row p.row)
    (first : F.site q.1 0 = (mixedPoint d V f p).2)
    (second : F.site q.2 0 = Int.fract (u.x p.offset)) :
    mixedHit d t V f g p :=
  ⟨u, hu, second.symm.trans (h.same.trans first)⟩

/-- Each mixed event gives the row and time offset on the physical track.
The birth event precedes the row. The uniqueness condition only concerns
a single spacetime point, as for Diagram.Layout. -/
structure Mixed (d : Diagram) (b : Book) (t : Marks) (stamp : ℕ → Stamp)
    (H V v C : ℝ) : Prop where
  horizon : H ≤ 1
  born : ∀ i < b.m, (b.mixed i).1 < (stamp i).row
  row : ∀ i < b.m, (stamp i).row ≤ b.n
  fits : ∀ i < b.m, (stamp i).fits (span d b.n H)
  hit : ∀ i < b.m, mixedHit d t V (b.mixed i).1 (b.mixed i).2 (stamp i)
  distinct : ∀ i < b.m, ∀ j < b.m,
    mixedPoint d V (b.mixed i).1 (stamp i) = mixedPoint d V (b.mixed j).1 (stamp j) → i = j
  speed : ∀ k ≤ b.n, ∀ z ∈ t.row k, Relative v C (span d b.n H k) (fun s => z.2.x s - V*s)

variable {stamp : ℕ → Stamp}

namespace Mixed

theorem mixed (h : Mixed d b t stamp H V v C) (r : Rows d b t) (i : ℕ) (hi : i < b.m) :
    (b.mixed i).1 < b.n ∧ (b.mixed i).2 ∈ b.fronts := by
  have ib := h.row i hi
  obtain ⟨u, hu, _⟩ := h.hit i hi
  exact ⟨lt_of_lt_of_le (h.born i hi) ib, r.front ib ((r.live_iff ib).mpr ⟨u,hu⟩)⟩

private theorem clock (h : Mixed d b t stamp H V v C) (r : Rows d b t) (hi : i < b.m) :
    d.time (stamp i).row + (stamp i).offset ∈ Set.Icc (0 : ℝ) 1 := by
  have ib := h.row i hi
  obtain ⟨lo, up⟩ := h.fits i hi
  refine ⟨add_nonneg (r.clock ib).1 lo, ?_⟩
  rcases ib.eq_or_lt with e | lt
  · rw [span, ite_eq_left e] at up
    linarith only [up, h.horizon]
  · rw [span, ite_eq_right lt.ne, Diagram.dt] at up
    linarith only [up, (r.clock lt).2]

/-- The mixed-pair field of Book.Counting. Indices of the mixed list need
not be in time order. Two observations can even name different endpoints
of the same zero-duration block. -/
theorem mixedTurns (h : Mixed d b t stamp H V v C) (r : Rows d b t) (hv : 0 < v) (hc : 0 ≤ C)
    (p : ℕ × ℕ) :
    ((Finset.range b.m).filter fun i => b.mixed i = p).card ≤ turns C := by
  let s := (Finset.range b.m).filter fun i => b.mixed i = p
  let a := fun i => (stamp i).read d (ray d V p.1) (track t p.2)
  have lt (i : ℕ) (hi : i ∈ s) := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have eq (i : ℕ) (hi : i ∈ s) : b.mixed i = p := (Finset.mem_filter.mp hi).2
  have hit (i : ℕ) (hi : i ∈ s) : alive b (stamp i).row p.2 ∧ (a i).meet := by
    have z := h.hit i (lt i hi)
    rw [eq i hi] at z
    obtain ⟨u, hu, same⟩ := z
    have ib := h.row i (lt i hi)
    refine ⟨(r.live_iff ib).mpr ⟨u,hu⟩, ?_⟩
    unfold a Sample.meet Stamp.read
    dsimp only
    rw [r.eq ib hu]
    exact same
  have go (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (le : (stamp i).before (stamp j)) :
      Sample.Travel v C (a i) (a j) := by
    have jb := h.row j (lt j hj)
    have live {k : ℕ} := r.between (k := k) jb (hit i hi).1 (hit j hj).1
    refine Stamp.travel (h.fits i (lt i hi)) (h.fits j (lt j hj)) le ?_ ?_
    · intro k ik kj
      have kb := kj.trans jb
      exact ray_relative (h.speed k kb _ (r.mem kb (live ik kj)))
    · intro k ik kj
      have kb := lt_of_lt_of_le kj jb
      rw [span, ite_eq_right kb.ne]
      exact ⟨sub_nonneg.mpr (r.layout.forward k kb), rfl, ray_joins,
        r.joins kb (live ik kj.le) (live (Nat.le_succ_of_le ik) kj)⟩
  refine Sample.count a hv hc (fun i hi => (hit i hi).2) (fun i hi => h.clock r (lt i hi)) ?_ ?_
  · intro i hi j hj
    exact (Stamp.total (stamp i) (stamp j)).imp (go i hi j hj) (go j hj i hi)
  · intro i hi j hj e
    apply h.distinct i (lt i hi) j (lt j hj)
    rw [eq i hi, eq j hj]
    exact e

end Mixed


/-- Supply the mixed speed field from individual secant bounds, also
for a track with corners. -/
theorem relative_of_moves {lo hi T : ℝ} {u : Track} (m : Diagram.Moves lo hi T u)
    (low : v ≤ V - hi) (high : V - lo ≤ C) :
    Relative v C T (fun s => u.x s - V * s) := by
  change Relative v C T (gap ⟨fun s => V * s, 0⟩ u)
  simpa only [zero_add] using
    (Diagram.Moves.affine 0 V 0 le_rfl le_rfl).relative m low high

/-- In an affine free flight only the two velocities are needed. -/
theorem relative_of_scene {ι : Type*} {F : FreeFlight.Scene ι} {z : ι} {T : ℝ}
    (low : v ≤ V - F.speed z) (high : V - F.speed z ≤ C) :
    Relative v C T (fun s => ((F.track z).x s) - V * s) := by
  simpa only [FreeFlight.Scene.track, zero_add] using
    (Relative.affine (T := T) 0 (F.x z) V (F.speed z) low high)

/-- Assemble all seven counting fields on a finite prefix. The mesh constants
J,B are used only for the sampled data. The solver constant A need not be
the relative speed bound C. -/
theorem Tagged.counting {A : ℝ} (h : Tagged d b tags ε θ)
    (a : Edits b A Δ) (lay : d.Layout b.n) (lab : t.Labels d b)
    (init : ((b.live 0).map Prod.fst).Nodup)
    (start : b.initial.card ≤ (Limits.mesh J B Δ (turns C) ε).start)
    (he : 0 < ε) (hc : 0 < C)
    (move : ∀ i < b.n, 0 < d.dt i → ∃ u, 0 < u ∧ d.Motion u C i)
    (mix : Mixed d b t stamp H V v C) (hv : 0 < v) :
    b.Counting (Limits.mesh J B Δ (turns C) ε) θ := by
  have r := h.rows a lay lab init
  exact ⟨start, h.birth, h.fan a he, r.fresh, r.turns hc move,
    mix.mixed r, mix.mixedTurns r hv hc.le⟩

/-- With the same marked data as in TransverseGeneration, both prefix
certificates used by FreeFlight.Tracker.Inputs.through_unit follow. -/
theorem Tagged.certificates (h : Tagged d b tags ε θ)
    (a : Edits b C Δ) (lay : d.Layout b.n) (lab : t.Labels d b)
    (init : ((b.live 0).map Prod.fst).Nodup)
    (start : b.initial.card ≤ (Limits.mesh J B Δ (turns C) ε).start)
    (he : 0 < ε) (small : Smallness C Δ) (unit : b.products ≤ 32 * C * Δ ^ 2)
    (one : ∀ f ∈ b.initial, b.gen f = 1)
    (move : ∀ i < b.n, 0 < d.dt i → ∃ u, 0 < u ∧ d.Motion u C i)
    (mix : Mixed d b t stamp H V v C) (hv : 0 < v) :
    b.Accounts C Δ ∧ b.Counting (Limits.mesh J B Δ (turns C) ε) θ :=
  ⟨lab.accounts lay a small unit one move,
    h.counting a lay lab init start he (zero_lt_one.trans_le small.one) move mix hv⟩

open Filter

/-- Uniform limits on samples of a fixed plan, independent of the threshold
and of how far a prefix has been executed. -/
def planLimits {F : RiemannSolver} {u : Profile} (p : Sampling.Plan F u) (Δ C ε : ℝ) :=
  Limits.mesh (3 * (5 + 4 * (Sampling.combined p.exact).real Set.univ))
    ((Sampling.packet p.exact).sound + 1) Δ (turns C) ε

/-- For the actual initial fans both initial-label hypotheses are theorems.
The eventual quantifier is outside the choice of a book or a threshold. -/
theorem eventual_counting {F : RiemannSolver} {u : Profile} (p : Sampling.Plan F u)
    (Δ : ℝ) (hc : 0 < C) :
    ∀ᶠ n in atTop, ∀ {d : Diagram} {b : Book} {t : Marks} {tags : ℕ → Tags}
      {stamp : ℕ → Stamp} {θ A H V v : ℝ},
      b.live 0 = p.initialRoster n (p.η n) →
      Tagged d b tags (p.η n) θ → Edits b A Δ → d.Layout b.n → t.Labels d b →
      (∀ i < b.n, 0 < d.dt i → ∃ w, 0 < w ∧ d.Motion w C i) →
      Mixed d b t stamp H V v C → 0 < v →
      b.Counting (planLimits p Δ C (p.η n)) θ := by
  filter_upwards [p.eventual_initial_count Δ (turns C)] with n bound
  intro d b t tags stamp θ A H V v live h a lay lab move mix hv
  unfold planLimits
  apply h.counting a lay lab _ _ (p.grid n).grid.positive hc move mix hv
  · rw [live]
    exact p.initial_nodup n _
  · rw [Book.initial, live]
    exact bound

end TurnCount
end PeriodicEuler
end
end

