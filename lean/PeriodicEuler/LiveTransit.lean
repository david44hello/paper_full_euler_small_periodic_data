-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TransitRows
public import PeriodicEuler.FlightWidth
public import PeriodicEuler.StripProduct
public import PeriodicEuler.ContactRoster
public import PeriodicEuler.PassageCap

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Width.LiveTransit

open PrefixLink.CrossingGeometry Family Crossings TransitRows

set_option autoImplicit false

/-! Lemma 3.3. A refined grid can split a diagram flight at arbitrarily
many boundary crossings. At an edit we compare entire packets at a point of the circle.
For the moving family the window of lifts shrinks at the upper speed, so
every incoming copy needed at the next cut was present at the last one.
For the stationary family each point is charged once per visit at its
largest mass, even when this mass is attained after entry.
-/

variable {d : Diagram} {n j i : ℕ} {s b A K u v C δ : ℝ} {g : Grid s b}

/-- Unsigned mass at a circular position, with multiplicities. -/
def site (l : List Front) (x : ℝ) : ℝ :=
  (l.map fun f => if Int.fract f.x = x then f.weight else 0).sum

theorem site_nonneg (l : List Front) (x : ℝ) : 0 ≤ site l x := by
  induction l with
  | nil => simp [site]
  | cons f l ih =>
    exact add_nonneg (ite_nonneg (abs_nonneg f.σ) le_rfl) ih

theorem site_sum (l : List Front) (S : Finset ℝ) :
    ∑ x ∈ S, site l x ≤ mass l := by
  induction l with
  | nil => simp [site, mass]
  | cons f l ih =>
    simp only [site, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
      Finset.sum_ite_eq, mass]
    exact add_le_add (by split <;> first | exact le_rfl | exact abs_nonneg _) ih

theorem site_same {l r : List Front} (h : Same l r) (x : ℝ) : site l x = site r x := by
  simpa only [site, List.map_map, Function.comp_def, Front.rep, Front.weight] using!
    (List.Perm.map (fun f : Front => if f.x = x then f.weight else 0) h).sum_eq

theorem site_packet (l : List Front) (x y : ℝ) (p : List ℝ) :
    site (packet y p ++ l) x =
      (if Int.fract y = x then strength p else 0) + site l x := by
  by_cases h : Int.fract y = x <;>
    simp [site, packet, strength, Function.comp_def, h, Front.weight]

theorem site_edit (h : d.Layout n) (hj : j < n) (p : Family) (x : ℝ) :
    site (d.stage (j+1) p) x - site (d.finish j p) x =
      if Int.fract (d.site j) = x then
        strength (d.change j p).outgoing - strength (d.change j p).incoming else 0 := by
  rw [← site_same (h.after hj p), site_same (d.before j p), Change.after,
    Change.before, site_packet, site_packet, add_sub_add_right_eq_sub]
  split <;> simp

theorem sound_edit (h : d.Layout n) (hj : j < n) (lab : d.Labels j) (x : ℝ) :
    max (site (d.stage (j+1) slow) x - site (d.finish j slow) x) 0 ≤
      if Int.fract (d.site j) = x then (d.event j).N else 0 := by
  rw [site_edit h hj]
  split
  · apply le_trans _ (d.event j).increase_le
    change max ((PrefixLink.packetMass (d.change j slow)).2 -
      (PrefixLink.packetMass (d.change j slow)).1) 0 ≤ _
    rw [lab.masses.2.2, PrefixLink.History.slowPacket]
    split
    · exact le_add_of_nonneg_left (le_max_right _ _)
    · exact le_add_of_nonneg_right (le_max_right _ _)
  · exact max_le le_rfl le_rfl

/-- A stationary site changes only at its own edit. Bystanders, including
those at the seam of the chosen period, are read modulo translation. -/
theorem contact_edit (h : d.Layout n) (fixed : ContactRoster.Fixed d n)
    (hj : j < n) (lab : d.Labels j) (x : ℝ) :
    site (d.stage (j+1) contact) x - site (d.stage j contact) x ≤
      if Int.fract (d.site j) = x then (d.event j).M else 0 := by
  have eq : d.start j contact = d.finish j contact := by
    apply List.map_congr_left
    intro f hf
    simp only [snapshot, fixed j hj f hf]
  rw [site_same (h.launch j hj contact).same, eq, site_edit h hj]
  split
  · change (PrefixLink.packetMass (d.change j contact)).2 -
      (PrefixLink.packetMass (d.change j contact)).1 ≤ _
    rw [lab.masses.2.1]
    exact abs_sub_abs_le_abs_sub _ _
  · exact le_rfl

def contactCost (d : Diagram) (j : ℕ) (x : ℝ) :=
  if Int.fract (d.site j) = x then (d.event j).M else 0

theorem contactCost_nonneg (d : Diagram) (j : ℕ) (x : ℝ) :
    0 ≤ contactCost d j x := by
  unfold contactCost
  split <;> first | exact le_rfl | exact abs_nonneg _

theorem contact_bound (c : StripProduct.Control d n A K u C)
    (fixed : ContactRoster.Fixed d n) (hj : j ≤ n) (x : ℝ) :
    site (d.stage j contact) x ≤
      site (d.stage 0 contact) x + ∑ m ∈ Finset.range n, contactCost d m x := by
  rw [← sub_le_iff_le_add', ← Finset.sum_range_sub (fun m => site (d.stage m contact) x)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
    (fun m _ _ => contactCost_nonneg d m x))
  exact Finset.sum_le_sum fun m hm =>
    let lt := (Finset.mem_range.mp hm).trans_le hj
    contact_edit c.layout fixed lt (c.labels m lt) x

/-- Take the union of all stationary positions, including new contacts. -/
def labels (d : Diagram) (n : ℕ) : Finset ℝ :=
  (Finset.range (n+1)).biUnion fun j =>
    ((d.stage j contact).map fun f => Int.fract f.x).toFinset

/-- Times on a common refinement. An extra cut retains the old stage.
A change of stage processes exactly one event, even at a repeated cut.
The last (unindexed by an event) flight is used only if it exists. -/
structure Clock (d : Diagram) (n : ℕ) (g : Grid s b) where
  stage : ℕ → ℕ
  first : stage 0 = 0
  valid : ∀ i < g.size, stage i ≤ n
  start : ∀ i < g.size, s + d.time (stage i) ≤ g.cut i
  finish : ∀ i < g.size, g.cut (i+1) ≤ s + d.time (stage i) + PassageCap.span d n (stage i)
  step : ∀ i, i+1 < g.size → stage (i+1) = stage i ∨ stage (i+1) = stage i + 1
  terminal : ∀ i < g.size, stage i = n → d.time n < 1

namespace Clock

variable (t : Clock d n g) (p : Strip g v δ)

def stationary : Stationary p ℝ where
  labels := labels d n
  loc := id
  σ i x := if i < g.size then site (d.stage (t.stage i) contact) x else 0

/-- For a nonzero observation one can check membership using just the
current contact list and the two boundary positions. -/
theorem active_iff (hi : i < g.size) (q : Stationary.Copy ℝ) :
    q ∈ ((t.stationary p).active i).filter (fun a => |(t.stationary p).σ i a.1| ≠ 0) ↔
      q.1 + q.2 ∈ Icc (p.L (i+1)) (p.R i) ∧ site (d.stage (t.stage i) contact) q.1 ≠ 0 := by
  rw [Finset.mem_filter, (t.stationary p).active_iff hi]
  have eq : |(t.stationary p).σ i q.1| = site (d.stage (t.stage i) contact) q.1 := by
    simp only [stationary, ite_eq_left hi, abs_of_nonneg (site_nonneg _ _)]
  rw [eq]
  refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
  by_contra away
  apply h.2
  apply List.sum_eq_zero
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hw
  apply ite_eq_right
  intro he
  exact away (Finset.mem_biUnion.mpr ⟨t.stage i, Finset.mem_range.mpr
    (Nat.lt_succ_of_le (t.valid i hi)), List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hf, he⟩)⟩)

/-- Maxima can occur in different cells. Bound each by the initial
content at that site and the edits there before summing in space. -/
theorem contact_maxima (c : StripProduct.Control d n A K u C)
    (fixed : ContactRoster.Fixed d n) :
    ∑ x ∈ (t.stationary p).labels, (t.stationary p).cap x ≤ K + 64 * C ^ 2 * A ^ 3 := by
  refine le_trans ?_ c.unit.contactMaxima
  let S := labels d n
  have hx (x : ℝ) : (t.stationary p).cap x ≤
      site (d.stage 0 contact) x + ∑ m ∈ Finset.range n, contactCost d m x := by
    apply Finset.sup'_le
    intro i _
    simp only [stationary]
    split
    · rename_i hi
      rw [abs_of_nonneg (site_nonneg _ _)]
      exact contact_bound c fixed (t.valid i hi) x
    · rw [abs_zero]
      exact add_nonneg (site_nonneg _ _) (Finset.sum_nonneg fun m _ => contactCost_nonneg d m x)
  refine (Finset.sum_le_sum (s := S) (fun x _ => hx x)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := S) (t := Finset.range n)]
  refine add_le_add ((site_sum _ _).trans (c.caps 0 (Nat.zero_le _)).2) ?_
  apply Finset.sum_le_sum
  intro m _
  rw [show (∑ x ∈ S, contactCost d m x) =
    (if Int.fract (d.site m) ∈ S then (d.event m).M else 0) from
      Finset.sum_ite_eq S _ (fun _ => (d.event m).M)]
  split <;> first | exact le_rfl | exact abs_nonneg _

end Clock

/-! Lift a whole periodic list. The list index, as well as the integer
shift, is retained so coincident fronts are counted with multiplicity. -/

def shifts (l r x : ℝ) : Finset ℤ := Finset.Icc ⌈l - x⌉ ⌊r - x⌋

variable {l r x y : ℝ} {M : ℕ}

theorem mem_shifts {k : ℤ} : k ∈ shifts l r x ↔ x + k ∈ Icc l r := by
  rw [shifts, Finset.mem_Icc, Int.ceil_le, Int.le_floor, mem_Icc]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith only [h, h']

theorem shifts_card (hr : r - l < M) (x : ℝ) : (shifts l r x).card ≤ M := by
  rw [shifts, Int.card_Icc]
  have hz : ⌊r - x⌋ - ⌈l - x⌉ < (M : ℤ) := by
    have h : (⌊r - x⌋ : ℝ) - (⌈l - x⌉ : ℝ) < (M : ℝ) := by
      linarith only [hr, Int.floor_le (r - x), Int.le_ceil (l - x)]
    exact_mod_cast h
  omega

theorem lifts_card (S : Finset ℝ) (hr : r - l < M) (y : ℝ) :
    (S.filter (fun x => x ∈ Icc l r ∧ Int.fract y = Int.fract x)).card ≤ M := by
  refine le_trans ?_ (shifts_card hr (Int.fract y))
  apply Finset.card_le_card_of_injOn (fun x => ⌊x⌋)
  · intro x hx
    obtain ⟨_, hx, he⟩ := Finset.mem_filter.mp hx
    exact mem_shifts.mpr (by rwa [he, Int.fract_add_floor])
  · intro x hx z hz e
    have h := (Finset.mem_filter.mp hx).2.2.symm.trans (Finset.mem_filter.mp hz).2.2
    calc
      x = Int.fract x + ⌊x⌋ := (Int.fract_add_floor _).symm
      _ = Int.fract z + ⌊z⌋ := by rw [h, show ⌊x⌋ = ⌊z⌋ from e]
      _ = z := Int.fract_add_floor _

/-- If the required shift is present, exactly one copy contributes at
this position. The hypothesis is tested at the observation time, which
need not be the time used to form the roster. -/
theorem copy_sum (T : Finset ℤ) (x y w : ℝ)
    (complete : ∀ k : ℤ, y + k = x → k ∈ T) :
    (∑ k ∈ T, if y + k = x then w else 0) =
      if Int.fract y = Int.fract x then w else 0 := by
  by_cases he : Int.fract y = Int.fract x
  · obtain ⟨k, hk⟩ := Int.fract_eq_fract.mp he.symm
    have h : y + k = x := by linarith only [hk]
    rw [Finset.sum_eq_single_of_mem k (complete k h), ite_eq_left h, ite_eq_left he]
    intro j _ hj
    apply ite_eq_right
    intro e
    exact hj (Int.cast_injective (add_left_cancel (e.trans h.symm)))
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
    rintro rfl
    exact he (Int.fract_add_intCast _ _).symm

def track (fs : List Track) (j : ℕ) : Track :=
  fs[j]?.getD ⟨fun _ => 0, 0⟩

theorem track_mem {fs : List Track} (hj : j < fs.length) : track fs j ∈ fs := by
  simp only [track, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

theorem sum_tracks (fs : List Track) (f : Track → ℝ) :
    ∑ j ∈ Finset.range fs.length, f (track fs j) = (fs.map f).sum := by
  have h : (fs.map f).sum = ∑ j : Fin fs.length, f (fs.get j) := by
    simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_def] using
      congrArg (fun s => (s.map f).sum) (List.ofFn_get fs).symm
  rw [h, Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have lt := Finset.mem_range.mp hj
  simp [track, lt]

abbrev Copy := Σ _ : ℕ, ℤ

def liftRow (fs : List Track) (a z l r : ℝ) : Row Copy where
  roster := (Finset.range fs.length).sigma fun j => shifts l r ((track fs j).x a)
  start q := (track fs q.1).x a + q.2
  stop q := (track fs q.1).x z + q.2
  amp q := |(track fs q.1).σ|
  nonneg _ _ := abs_nonneg _

theorem lift_total (fs : List Track) (a z : ℝ) (hr : r - l < M) :
    (liftRow fs a z l r).total ≤ M * mass (fs.map (snapshot a)) := by
  simp only [Row.total, liftRow, Finset.sum_sigma, mass, List.map_map,
    Function.comp_def, Front.weight, snapshot]
  rw [← sum_tracks, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (shifts_card hr _)) (abs_nonneg _)

theorem lift_site (fs : List Track) (a z t l r x : ℝ)
    (complete : ∀ f ∈ fs, ∀ k : ℤ, f.x t + k = x → f.x a + k ∈ Icc l r) :
    (liftRow fs a z l r).atSite (fun q => (track fs q.1).x t + q.2) x =
      site (fs.map (snapshot t)) (Int.fract x) := by
  simp only [Row.atSite, liftRow, Finset.sum_filter, Finset.sum_sigma, site,
    List.map_map, Function.comp_def, snapshot, Front.weight]
  rw [← sum_tracks]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact copy_sum _ _ _ _ fun k hk =>
    mem_shifts.mpr (complete _ (track_mem (Finset.mem_range.mp hj)) k hk)

theorem lift_away (fs : List Track) (a z : ℝ) (hx : x ∉ Icc l r) :
    (liftRow fs a z l r).atSite (liftRow fs a z l r).start x = 0 := by
  apply Finset.sum_eq_zero
  intro q hq
  obtain ⟨h, rfl⟩ := Finset.mem_filter.mp hq
  exact (hx (mem_shifts.mp (Finset.mem_sigma.mp h).2)).elim

namespace Clock

variable (t : Clock d n g) (p : Strip g v δ) (tr : PassageCap.Travel d n C)

def depart (i : ℕ) := g.cut i - (s + d.time (t.stage i))
def arrive (i : ℕ) := g.cut (i+1) - (s + d.time (t.stage i))
def paths (i : ℕ) := d.paths (t.stage i) slow

theorem launch (c : StripProduct.Control d n A K u C) (tr : PassageCap.Travel d n C)
    (hi : i < g.size) :
    Same (d.stage (t.stage i) slow) ((t.paths i).map (snapshot 0)) := by
  rcases (t.valid i hi).eq_or_lt with he | h
  · rw [paths, he]
    exact tr.terminal (t.terminal i hi he) _ (.inr rfl)
  · exact (c.layout.launch _ h slow).same

/-- A change of index forces the sample times on both sides of the
cut. For a subdivision without an edit the two samples are identical. -/
theorem seam (hi : i+1 < g.size) (he : t.stage (i+1) = t.stage i + 1) :
    t.stage i < n ∧ t.arrive i = d.dt (t.stage i) ∧ t.depart (i+1) = 0 := by
  have hj : t.stage i < n := he.ge.trans (t.valid (i+1) hi)
  have hb := t.finish i (Nat.lt_of_succ_lt hi)
  rw [PassageCap.span, ite_eq_right hj.ne, Diagram.dt] at hb
  have ha := t.start (i+1) hi
  rw [he] at ha
  refine ⟨hj, ?_, ?_⟩
  · unfold arrive Diagram.dt
    linarith only [ha, hb]
  · rw [depart, he]
    linarith only [ha, hb]

include tr in
theorem travel (hi : i < g.size) (f : Track) (hf : f ∈ t.paths i) :
    f.x (t.arrive i) ≤ f.x (t.depart i) ∧
      f.x (t.depart i) - f.x (t.arrive i) ≤ C * (g.cut (i+1) - g.cut i) := by
  have ha : 0 ≤ t.depart i := sub_nonneg.mpr (t.start i hi)
  have hb : t.arrive i ≤ PassageCap.span d n (t.stage i) :=
    sub_le_iff_le_add'.mpr (t.finish i hi)
  have eq : t.arrive i - t.depart i = g.cut (i+1) - g.cut i := by
    unfold arrive depart
    ring
  rcases (g.step i).eq_or_lt with he | hlt
  · rw [← eq, show t.arrive i = t.depart i by rw [← sub_eq_zero, eq, he, sub_self]]
    simp
  have h : t.depart i < t.arrive i := sub_pos.mp (eq.symm ▸ sub_pos.mpr hlt)
  obtain ⟨w, hw, _, left⟩ := tr.speed _ (t.valid i hi) ((ha.trans_lt h).trans_le hb)
  obtain ⟨h₁, h₂⟩ := (left f hf).speed _ _ ha h hb
  rw [← eq]
  constructor <;> linarith only [h₁, h₂, mul_pos hw (sub_pos.mpr h)]

/-- Upper endpoint of the backward window. Its lower endpoint is the
initial left boundary. -/
def reach (p : Strip g v δ) (C : ℝ) (i : ℕ) :=
  p.R g.size + C * (b - g.cut i)

def flights : Flights p Copy where
  row i := liftRow (t.paths i) (t.depart i) (t.arrive i) (p.L 0) (reach p C i)
  toward i hi q hq := by
    have hf := track_mem (Finset.mem_range.mp (Finset.mem_sigma.mp hq).1)
    exact add_le_add_left (t.travel tr hi _ hf).1 _
  instant i _ he q _ := by simp only [liftRow, depart, arrive, he]

/-- Every copy arriving in the next window had its departure in the
previous window. Thus moving the window never creates spurious mass. -/
theorem complete (tr : PassageCap.Travel d n C) (hi : i < g.size)
    (hx : x ∈ Icc (p.L 0) (reach p C (i+1)))
    (f : Track) (hf : f ∈ t.paths i) (k : ℤ) (hk : f.x (t.arrive i) + k = x) :
    f.x (t.depart i) + k ∈ Icc (p.L 0) (reach p C i) := by
  obtain ⟨hl, hr⟩ := t.travel tr hi f hf
  rw [mem_Icc, reach] at hx ⊢
  constructor <;> linarith only [hx, hl, hr, hk]

theorem supply_eq (hi : i+1 < g.size) (hx : x ∈ Icc (p.L 0) (reach p C (i+1))) :
    (t.flights p tr).supply (i+1) x =
      max (site ((t.paths (i+1)).map (snapshot (t.depart (i+1)))) (Int.fract x) -
        site ((t.paths i).map (snapshot (t.arrive i))) (Int.fract x)) 0 := by
  unfold Flights.supply
  refine congrArg (fun z : ℝ => max z 0) (congrArg₂ (· - ·) ?_ ?_)
  · exact lift_site _ _ _ _ _ _ x (fun _ _ _ he => he.symm ▸ hx)
  · exact lift_site _ _ _ _ _ _ x (t.complete p tr (Nat.lt_of_succ_lt hi) hx)

theorem supply_away (hx : x ∉ Icc (p.L 0) (reach p C (i+1))) :
    (t.flights p tr).supply (i+1) x = 0 := by
  rw [Flights.supply, max_eq_right]
  exact sub_nonpos.mpr ((lift_away _ _ _ hx).le.trans (Row.atSite_nonneg _ _ _))

theorem added_same (hi : i+1 < g.size) (he : t.stage (i+1) = t.stage i) :
    (t.flights p tr).added (i+1) = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ Icc (p.L 0) (reach p C (i+1))
  · rw [t.supply_eq p tr hi hx]
    simp only [paths, depart, arrive, he, sub_self, max_self]
  · exact t.supply_away p tr hx

theorem added_edit (c : StripProduct.Control d n A K u C)
    (hi : i+1 < g.size) (he : t.stage (i+1) = t.stage i + 1)
    (hr : reach p C (i+1) - p.L 0 < M) :
    (t.flights p tr).added (i+1) ≤ M * (d.event (t.stage i)).N := by
  obtain ⟨hj, hin, hout⟩ := t.seam hi he
  let S := (t.flights p tr).sites (i+1)
  let E := d.event (t.stage i)
  have hE : 0 ≤ E.N := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let test := fun x : ℝ =>
    x ∈ Icc (p.L 0) (reach p C (i+1)) ∧ Int.fract (d.site (t.stage i)) = Int.fract x
  have bound (x : ℝ) : (t.flights p tr).supply (i+1) x ≤ if test x then E.N else 0 := by
    by_cases hx : x ∈ Icc (p.L 0) (reach p C (i+1))
    · rw [t.supply_eq p tr hi hx, hin, hout, ← site_same (t.launch c tr hi), he]
      simp only [test, hx, true_and]
      exact sound_edit c.layout hj (c.labels _ hj) (Int.fract x)
    · rw [t.supply_away p tr hx]
      split <;> first | assumption | exact le_rfl
  refine (Finset.sum_le_sum (s := S) fun x _ => bound x).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lifts_card S hr _)) hE

theorem reach_le (hC : 0 ≤ C) (i : ℕ) : reach p C i ≤ reach p C 0 :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (g.mono (Nat.zero_le _)) _) hC)

/-- The initial population and all additions through row i. Subdividing
a flight costs nothing, and no event can be charged twice. -/
theorem sound_prefix (c : StripProduct.Control d n A K u C)
    (hr : reach p C 0 - p.L 0 < M) (hi : i < g.size) :
    ∑ k ∈ Finset.range (i+1), (t.flights p tr).added k ≤
      M * (A + ∑ j ∈ Finset.range (t.stage i), (d.event j).N) := by
  induction i with
  | zero =>
    rw [Finset.sum_range_one, Flights.added_zero, t.first, Finset.range_zero,
      Finset.sum_empty, add_zero]
    refine (lift_total (t.paths 0) (t.depart 0) (t.arrive 0) hr).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have eq : t.depart 0 = 0 := by simp only [depart, g.first, t.first, c.layout.zero,
      add_zero, sub_self]
    rw [eq, ← mass_same (t.launch c tr hi)]
    exact (le_add_of_nonneg_left (mass_nonneg _)).trans (c.caps _ (t.valid _ hi)).1
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have prev := ih (Nat.lt_of_succ_lt hi)
    rcases t.step i hi with he | he
    · rw [t.added_same p tr hi he, he, add_zero]
      exact prev
    · have h := t.added_edit p tr c hi he
        ((sub_le_sub (reach_le p (zero_le_one.trans c.one) (i+1)) le_rfl).trans_lt hr)
      rw [he, Finset.sum_range_succ (n := t.stage i), ← add_assoc, mul_add]
      exact add_le_add prev h

/-- The sound budget on the covering line, including initial contents,
comes from Lemma 2.4 on just one period of the given diagram. -/
theorem sound_additions (c : StripProduct.Control d n A K u C)
    (hr : reach p C 0 - p.L 0 < M) :
    ∑ i ∈ Finset.range g.size, (t.flights p tr).added i ≤ M * (2 * A) := by
  generalize h : g.size = k
  cases k with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    have hA := (add_nonneg (mass_nonneg _) (mass_nonneg _)).trans
      (c.caps 0 (Nat.zero_le _)).1
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hA)
  | succ i =>
    have hi : i < g.size := h.ge
    refine (t.sound_prefix p tr c hr hi).trans
      (mul_le_mul_of_nonneg_left (le_trans (add_le_add le_rfl ?_) c.unit.soundSupply)
        (Nat.cast_nonneg _))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (t.valid i hi))
      fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

end Clock

/-- A strip member automatically belongs to the finite backward window.
This removes the auxiliary truncation when matching front indices. -/
theorem Clock.inside_iff (t : Clock d n g) (p : Strip g v δ)
    (tr : PassageCap.Travel d n C) (hC : 0 ≤ C) (hi : i < g.size) (q : Copy) :
    q ∈ ((t.flights p tr).inside i).roster ↔
      q.1 < (t.paths i).length ∧
      (track (t.paths i) q.1).x (t.depart i) + q.2 ≤ p.R i ∧
      p.L (i+1) ≤ (track (t.paths i) q.1).x (t.arrive i) + q.2 := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_range.mp (Finset.mem_sigma.mp h₁).1, h₂⟩
  intro h
  refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
    ⟨Finset.mem_range.mpr h.1, mem_shifts.mpr ?_⟩, h.2⟩
  have hm := (t.travel tr hi _ (track_mem h.1)).1
  have hb : g.cut i ≤ b := (g.mono hi.le).trans g.last.le
  refine ⟨(p.left_le (Nat.zero_le _) hi).trans (h.2.2.trans (add_le_add_left hm _)),
    h.2.1.trans ((p.right_le hi.le le_rfl).trans ?_)⟩
  exact le_add_of_nonneg_right (mul_nonneg hC (sub_nonneg.mpr hb))

/-! Reading the selected copies on the width grid. Only the finite lists
on nonempty cells are compared. In particular the terminal trace is free
to be the incoming row. -/

variable {P : FlightGrid s b} {a : FlightBounds} {U : Flow} {D : ℝ → ℝ}

/-- A strength-preserving matching on the nonzero terms. The two types
of indices can be completely different. -/
def Matches {α β : Type*} (S : Finset α) (f : α → ℝ)
    (T : Finset β) (h : β → ℝ) : Prop :=
  ∃ e : ↥(S.filter fun i => f i ≠ 0) ≃ ↥(T.filter fun i => h i ≠ 0),
    ∀ i : ↥(S.filter fun i => f i ≠ 0), f i = h (e i)

private theorem filter_zero {γ : Type*} (r : Finset γ) (w : γ → ℝ) :
    ∑ i ∈ r, w i = ∑ i ∈ r with w i ≠ 0, w i := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases hi : w i = 0 <;> simp [hi]

theorem Matches.sum_eq {α β : Type*} {S : Finset α} {f : α → ℝ} {T : Finset β}
    {h : β → ℝ} (m : Matches S f T h) : ∑ i ∈ S, f i = ∑ j ∈ T, h j := by
  obtain ⟨e, he⟩ := m
  rw [filter_zero S f, filter_zero T h, ← Finset.sum_coe_sort _ f, ← Finset.sum_coe_sort _ h]
  exact Fintype.sum_equiv e (fun i => f i.val) (fun j => h j.val) he

namespace Clock

variable (t : Clock d n P.grid) (p : Strip P.grid v δ) (tr : PassageCap.Travel d n C)

/-- Equalities of finite row observations. The moving indices are
(track number, shift), the fixed indices are (circular position, shift). -/
structure Readout (t : Clock d n P.grid) (p : Strip P.grid v δ)
    (tr : PassageCap.Travel d n C) : Prop where
  sound : ∀ i < P.grid.size, P.grid.cut i < P.grid.cut (i+1) →
    (P.flight i).V false = ((t.flights p tr).inside i).total
  contact : ∀ i < P.grid.size, P.grid.cut i < P.grid.cut (i+1) →
    (P.flight i).K = ∑ q ∈ (t.stationary p).active i, |(t.stationary p).σ i q.1|

/-- Per-front identifications suffice in place of row equalities. -/
theorem readout_of_matches
    (hz : ∀ i < P.grid.size, P.grid.cut i < P.grid.cut (i+1) →
      Matches (Finset.range (P.flight i).n)
        (fun j => if (P.flight i).family j = false then (P.flight i).sound j else 0)
        ((t.flights p tr).inside i).roster ((t.flights p tr).inside i).amp)
    (hk : ∀ i < P.grid.size, P.grid.cut i < P.grid.cut (i+1) →
      Matches (Finset.range (P.flight i).n) (P.flight i).contact
        ((t.stationary p).active i) (fun q => |(t.stationary p).σ i q.1|)) :
    t.Readout (P := P) p tr :=
  ⟨fun i hi h => (hz i hi h).sum_eq, fun i hi h => (hk i hi h).sum_eq⟩

variable {t p tr}

theorem Readout.moving (h : t.Readout (P := P) p tr) :
    (t.flights p tr).moving.Reads P.Vz := by
  intro i hi r hr
  rw [FlightGrid.Vz_on hi hr]
  exact h.sound i hi (hr.1.trans hr.2)

theorem Readout.fixed (h : t.Readout (P := P) p tr) :
    (t.stationary p).Reads P.Kp := by
  intro i hi r hr
  rw [FlightGrid.Kp_on hi hr]
  exact h.contact i hi (hr.1.trans hr.2)

/-- Smallness already in the diagram control absorbs the cubic
coefficient, so both mass bounds can use twice the copy count. -/
theorem contact_square (c : StripProduct.Control d n A K u C) :
    K + 64 * C ^ 2 * A ^ 3 ≤ 2 * (K + A ^ 2) := by
  have hk := (mass_nonneg _).trans (c.caps 0 (Nat.zero_le _)).2
  linarith only [hk, mul_le_mul_of_nonneg_right c.small (sq_nonneg A),
    mul_nonneg (mul_nonneg (sq_nonneg C) hk) (sq_nonneg A)]

/-- Crossing witnesses use the supplied grid, its own wave observations,
and the actual supremum of the physical width. The two speed floors can
differ, since only the strip speed enters the transit potentials. -/
def crossings (t : Clock d n P.grid) (p : Strip P.grid v (sSup (D '' Icc s b)))
    (c : StripProduct.Control d n a.A K u C) (tr : PassageCap.Travel d n C)
    (fixed : ContactRoster.Fixed d n) (read : t.Readout (P := P) p tr)
    (hr : reach p C 0 - p.L 0 < M) : P.Crossings a D where
  v := v
  B := M * 2
  K := K
  speed := p.speed
  budget := by positivity
  contact := (mass_nonneg _).trans (c.caps 0 (Nat.zero_le _)).2
  fronts := (t.flights p tr).moving.fronts read.moving
  fixed := (t.stationary p).fixed read.fixed
  frontMass := (t.flights p tr).frontMass read.moving (by
    rw [mul_assoc]
    exact t.sound_additions p tr c hr)
  contactMass := by
    have hs : p.R P.grid.size - p.L 0 < M := by
      have h := mul_nonneg (zero_le_one.trans c.one) (sub_nonneg.mpr P.grid.time)
      rw [reach, P.grid.first] at hr
      linarith only [h, hr]
    apply (t.stationary p).contactMass read.fixed hs (t.contact_maxima p c fixed)
    rw [mul_assoc (M : ℝ) 2]
    exact mul_le_mul_of_nonneg_left (contact_square c) (Nat.cast_nonneg _)

end Clock

/-! At a cut the spatial width bound follows by continuity from either
incident nonempty cell. Only endpoint positions and a speed ceiling for
the finitely many states are needed. -/

def gap (f : Subflight) (t : ℝ) := f.pos t (f.n+1) - f.pos t 0

theorem gap_on {f : Subflight} {I : Set ℝ} {t : ℝ}
    (h : f.Regular a U D I) (ht : t ∈ I) (cap : ∀ i ≤ f.n, a.speed (f.state i) ≤ a.cMax) :
    gap f t ∈ Icc 0 (D t) := by
  have hn (j : ℕ) (hj : j ∈ Finset.range (f.n+1)) :
      0 ≤ f.pos t (j+1) - f.pos t j :=
    sub_nonneg.mpr (h.cells.ordered t ht j (Finset.mem_range.mp hj))
  rw [gap, ← Finset.sum_range_sub (f.pos t), h.width ht,
    h.cells.width_eq ht a.max_nonneg, Finset.mul_sum]
  refine ⟨Finset.sum_nonneg hn, Finset.sum_le_sum fun j hj => ?_⟩
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hp : 0 < f.root a.speed j := Real.sqrt_pos.mpr (h.motion.pos j le)
  have hs : 1 ≤ Real.sqrt a.cMax * (f.root a.speed j)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hp]
    exact Real.sqrt_le_sqrt (cap j le)
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (hn j hj) hs

/-- On a nondegenerate time interval every cut value is an endpoint of
a positive length cell, even if the value occurs many times. -/
theorem cuts {Q : ℝ → Prop} (g : Grid s b) (ht : s < b)
    (step : ∀ i < g.size, g.cut i < g.cut (i+1) → Q (g.cut i) ∧ Q (g.cut (i+1))) :
    ∀ i ≤ g.size, Q (g.cut i) := by
  have start (i : ℕ) (hi : i ≤ g.size) (hs : s < g.cut i) : Q s := by
    induction i with
    | zero => exact (hs.ne g.first.symm).elim
    | succ i ih =>
      rcases (g.first.ge.trans (g.mono (Nat.zero_le i))).eq_or_lt with he | h
      · rw [he]
        exact (step i hi (he.symm.trans_lt hs)).1
      · exact ih (Nat.le_of_succ_le hi) h
  intro i hi
  induction i with
  | zero =>
    rw [g.first]
    exact start _ le_rfl (ht.trans_eq g.last.symm)
  | succ i ih =>
    rcases (g.step i).eq_or_lt with he | h
    · rw [← he]
      exact ih (Nat.le_of_succ_le hi)
    · exact (step i hi h).2

/-- Cut positions of the strip on the same grid as the subflights.
Only values at the grid cuts are used. -/
structure Edges (P : FlightGrid s b) (a : FlightBounds) (v C : ℝ) where
  left : ℝ → ℝ
  right : ℝ → ℝ
  speed : 0 < v
  advance : ∀ i < P.grid.size, v * (P.grid.cut (i+1) - P.grid.cut i) ≤
    left (P.grid.cut (i+1)) - left (P.grid.cut i)
  forward : ∀ i < P.grid.size, right (P.grid.cut i) ≤ right (P.grid.cut (i+1))
  upper : ∀ i < P.grid.size, right (P.grid.cut (i+1)) - right (P.grid.cut i) ≤
    C * (P.grid.cut (i+1) - P.grid.cut i)
  short : right s - left s ≤ 1
  ends : ∀ i < P.grid.size, P.grid.cut i < P.grid.cut (i+1) →
    ∀ t, t = P.grid.cut i ∨ t = P.grid.cut (i+1) →
      left t = (P.flight i).pos t 0 ∧ right t = (P.flight i).pos t ((P.flight i).n+1)
  ceiling : ∀ i < P.grid.size, P.grid.cut i < P.grid.cut (i+1) →
    ∀ j ≤ (P.flight i).n, a.speed ((P.flight i).state j) ≤ a.cMax

namespace Edges

variable (e : Edges P a v C) (h : P.Regular a U D) (ht : s < b)

include h ht in
theorem cut_gap : ∀ i ≤ P.grid.size,
    e.right (P.grid.cut i) - e.left (P.grid.cut i) ∈ Icc 0 (D (P.grid.cut i)) := by
  apply cuts (Q := fun t => e.right t - e.left t ∈ Icc 0 (D t)) P.grid ht
  intro i hi hlt
  have bound (t : ℝ) (he : t = P.grid.cut i ∨ t = P.grid.cut (i+1)) :
      e.right t - e.left t ∈ Icc 0 (D t) := by
    obtain ⟨hl, hr⟩ := e.ends i hi hlt t he
    rw [hl, hr]
    have hc : Continuous (gap (P.flight i)) := by
      unfold gap Subflight.pos
      fun_prop
    have hd := h.continuous.mono (P.grid.sub hi)
    have hm : t ∈ Icc (P.grid.cut i) (P.grid.cut (i+1)) := by
      rcases he with rfl | rfl
      · exact left_mem_Icc.mpr hlt.le
      · exact right_mem_Icc.mpr hlt.le
    have eq : closure (P.grid.cell i) = Icc (P.grid.cut i) (P.grid.cut (i+1)) :=
      closure_Ioo hlt.ne
    rw [← eq] at hd hm
    have hw := fun z (hz : z ∈ P.grid.cell i) =>
      gap_on (h.cell i hi hlt) hz (e.ceiling i hi hlt)
    exact ⟨le_on_closure (fun z hz => (hw z hz).1) continuousOn_const hc.continuousOn hm,
      le_on_closure (fun z hz => (hw z hz).2) hc.continuousOn hd hm⟩
  exact ⟨bound _ (.inl rfl), bound _ (.inr rfl)⟩

def strip : Strip P.grid v (sSup (D '' Icc s b)) where
  left := e.left
  right := e.right
  speed := e.speed
  advance := e.advance
  forward := e.forward
  width i hi := by
    have hgap := e.cut_gap h ht i hi
    have hm : P.grid.cut i ∈ Icc s b :=
      ⟨P.grid.first.ge.trans (P.grid.mono (Nat.zero_le i)), (P.grid.mono hi).trans P.grid.last.le⟩
    exact ⟨hgap.1, hgap.2.trans (le_csSup
      (isCompact_Icc.image_of_continuousOn h.continuous).bddAbove ⟨_, hm, rfl⟩)⟩

end Edges

/-- A single uniform integer for both families. The initial width is
at most one, and the two extreme speeds are bounded by C. -/
def copies (C : ℝ) : ℕ := ⌊1 + 2 * C⌋₊ + 1

theorem Clock.duration (t : Clock d n g) (lay : d.Layout n) : b - s ≤ 1 := by
  have last := g.last
  generalize he : g.size = k at last
  cases k with
  | zero => linarith only [g.first, last]
  | succ i =>
    have hi : i < g.size := he.ge
    linarith only [t.finish i hi, (PassageCap.clock lay (t.valid i hi)).2.2, last]

theorem Edges.window (e : Edges P a v C) (h : P.Regular a U D) (ht : s < b)
    (t : Clock d n P.grid) (c : StripProduct.Control d n a.A K u C) :
    Clock.reach (e.strip h ht) C 0 - (e.strip h ht).L 0 < copies C := by
  have step := Finset.sum_le_sum (s := Finset.range P.grid.size)
    fun i hi => e.upper i (Finset.mem_range.mp hi)
  rw [Finset.sum_range_sub (fun i => e.right (P.grid.cut i)), ← Finset.mul_sum,
    Finset.sum_range_sub, P.grid.first, P.grid.last] at step
  have hs := mul_le_mul_of_nonneg_left (t.duration c.layout) (zero_le_one.trans c.one)
  simp only [Clock.reach, Strip.R, Strip.L, strip, P.grid.first, P.grid.last, copies,
    Nat.cast_add, Nat.cast_one]
  linarith only [step, hs, e.short, Nat.lt_floor_add_one (1 + 2 * C)]

/-- Whole-period data, shared by all strips in the oriented run. -/
structure Period (a : FlightBounds) where
  diagram : Diagram
  n : ℕ
  K : ℝ
  u : ℝ
  C : ℝ
  control : StripProduct.Control diagram n a.A K u C
  travel : PassageCap.Travel diagram n C
  fixed : ContactRoster.Fixed diagram n

/-- Start the calculation directly from a sampled execution. All stage
caps and both unit interaction estimates then follow from the bootstrap. -/
def Period.of_execution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {r : OneStep.Run} {L c α k ε : ℝ}
    (run : d.Execution r Ω δ L C b l) (scale : OneStep.Scale b l c)
    (num : PrefixLink.Constants L δ C c) (ha : α ≤ b) (hk : k ≤ l)
    (he : ε ≤ b^2 / 2) (sample : r.Sample α k ε) (sound : a.A = 2*b)
    (tr : PassageCap.Travel d r.last C) (fixed : ContactRoster.Fixed d r.last) :
    Period a :=
  let h := StripProduct.Control.of_execution run scale num ha hk he sample
  ⟨d, r.last, 2*l + b^2, h.choose, C, by rw [sound]; exact h.choose_spec, tr, fixed⟩

/-- The remaining identifications for one physical width. No potential,
sum of additions or bound on label maxima is an input. -/
structure Data (q : Period a) (U : Flow) (v s b : ℝ) (D : ℝ → ℝ) where
  grid : FlightGrid s b
  time : s < b
  regular : grid.Regular a U D
  clock : Clock q.diagram q.n grid.grid
  edges : Edges grid a v q.C
  read : clock.Readout (P := grid) (edges.strip regular time) q.travel

namespace Data

variable {q : Period a} (w : Data q U v s b D)

def crossings : w.grid.Crossings a D :=
  w.clock.crossings (w.edges.strip w.regular w.time) q.control q.travel q.fixed w.read
    (w.edges.window w.regular w.time w.clock q.control)

def run : Width.Run s b D := w.regular.toRun w.crossings

theorem grid_eq : w.run.grid = w.grid.grid := rfl
theorem waves_eq : w.run.waves = w.grid.waves := rfl
theorem budget_eq : w.run.B = (copies q.C : ℝ) * 2 := rfl

variable {R : FiniteStrips.Run} {I : Decay.Piece} {X : FiniteStrips.Model} {ε : ℝ}

/-- The only comparison for transport is between numerical constants. -/
theorem caps (hc : X.c ≤ a.c) (hC : a.C ≤ X.C) (ha : a.A ≤ X.A) (he : a.ε ≤ ε)
    (hρ : 2 * ((copies q.C : ℝ) * 2) / v * (q.K + X.A ^ 2) ≤ X.ρ * X.κ) :
    FiniteStrips.WidthCaps X ε w.run :=
  ⟨hc, hC, ha, he, hρ⟩

/-- A witness in exactly the form used by FiniteStrips.Run.width_fields
when the run already has its coefficient and wave observations. -/
theorem physical (w : Data q U v s b (R.D I))
    (hθ : EqOn (R.theta I) w.run.theta (Icc s b))
    (hw : EqOn (R.waves I) w.grid.waves (Icc s b))
    (hc : X.c ≤ a.c) (hC : a.C ≤ X.C) (ha : a.A ≤ X.A) (he : a.ε ≤ ε)
    (hρ : 2 * ((copies q.C : ℝ) * 2) / v * (q.K + X.A ^ 2) ≤ X.ρ * X.κ) :
    ∃ r : Width.Run s b (R.D I),
      FiniteStrips.WidthMatch R I r ∧ FiniteStrips.WidthCaps X ε r :=
  w.regular.physical w.crossings hθ hw hc hC ha he hρ

end Data

/-! Integration for a whole family. Keep the physical width, side rules
and source function of R. Choose both the wave observations and the
coefficient from the same width run on each eligible piece. -/

section Integration

open FiniteStrips

variable {q : Period a} {X : Model} {ε : ℝ}

abbrev FamilyData (q : Period a) (U : Flow) (v : ℝ) (X : Model) (i : ℕ)
    (R : FiniteStrips.Run) :=
  ∀ I, Sound.eligible X i I → Data q U v (X.T i) (X.T (i+1)) (R.D I)

variable {R : FiniteStrips.Run} (w : FamilyData q U v X i R)

def integrated : FiniteStrips.Run :=
  R.withWidths (P := Sound.eligible X i) (fun I hi => (w I hi).run)

theorem integrated_D : (integrated w).D = R.D := rfl

theorem integrated_waves {I : Decay.Piece} (hi : Sound.eligible X i I) :
    (integrated w).waves I = (w I hi).grid.waves := by
  simp only [integrated, Run.withWidths, dite_eq_left hi, Data.waves_eq]

/-- The source inequality (H2) is independent of the transit calculation.
In particular no matching hypothesis on an external theta is needed. -/
theorem width_fields (ht : X.T i < X.T (i+1))
    (hc : X.c ≤ a.c) (hC : a.C ≤ X.C) (ha : a.A ≤ X.A) (he : a.ε ≤ ε)
    (hρ : 2 * ((copies q.C : ℝ) * 2) / v * (q.K + X.A ^ 2) ≤ X.ρ * X.κ)
    (charges : ∀ I, Sound.eligible X i I →
      (integrated w).HasCharges I (X.T i) (X.T (i+1))) :
    (∀ I, Short I → Ends (X.good (i+1)) I → Bounds X i (integrated w) I ε) ∧
    (∀ I, Short I → Ends (X.good (i+1)) I → 0 ≤ (integrated w).source I ∧
      0 ≤ ((integrated w).waves I (X.T i)).V ∧ 0 ≤ ((integrated w).waves I (X.T (i+1))).V) ∧
    (∀ I, Sound.eligible X i I → Sound.RegularStrip (integrated w) I (X.T i) (X.T (i+1))) := by
  refine (integrated w).width_fields ht ?_ charges
  intro I hi
  exact ⟨(w I hi).run, R.withWidths_match (P := Sound.eligible X i)
    (fun J hj => (w J hj).run) hi, (w I hi).caps hc hC ha he hρ⟩

end Integration

end Width.LiveTransit
end PeriodicEuler
end
end
