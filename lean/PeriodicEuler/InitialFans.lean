-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RestartMesh
public import PeriodicEuler.Finiteness
public import PeriodicEuler.GasSolver

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace PeriodicEuler
set_option autoImplicit false

namespace InitialFans

open UnitInteractions

variable {ε x y : ℝ}

/-- An unsplit wave, with no placeholder at strength zero. -/
def single (x : ℝ) : List ℝ := if x = 0 then [] else [x]

@[simp] theorem single_coe (x : ℝ) : (single x : Multiset ℝ) = front x := by
  by_cases hx : x = 0 <;> simp [single, front, hx]

@[simp] theorem single_sum (x : ℝ) : (single x).sum = x := by
  by_cases hx : x = 0 <;> simp [single, hx]

/-- The ordered pieces at birth, including shocks and absent families. -/
def split (ε x : ℝ) : List ℝ :=
  if 0 < x then List.replicate ⌈x / ε⌉₊ (x / ⌈x / ε⌉₊) else single x

@[simp] theorem split_zero (ε : ℝ) : split ε 0 = [] := by simp [split, single]

theorem split_shock (ε : ℝ) (hx : x < 0) : split ε x = [x] := by
  simp [split, single, hx.not_gt, hx.ne]

theorem split_rare (he : 0 < ε) (hx : 0 < x) :
    split ε x = List.replicate ⌈x / ε⌉₊ (x / ⌈x / ε⌉₊) ∧
    0 < ⌈x / ε⌉₊ ∧ 0 < x / (⌈x / ε⌉₊ : ℝ) ∧ x / (⌈x / ε⌉₊ : ℝ) ≤ ε := by
  have hn := Nat.ceil_pos.mpr (div_pos hx he)
  exact ⟨ite_eq_left hx, hn, div_pos hx (by exact_mod_cast hn), (Finiteness.split_fan hx.le he).2⟩

theorem mem_split (he : 0 < ε) (hy : y ∈ split ε x) :
    (x < 0 ∧ y = x) ∨ (0 < x ∧ y = x / ⌈x / ε⌉₊ ∧ 0 < y ∧ y ≤ ε) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [split_shock ε hx, List.mem_singleton] at hy
    exact .inl ⟨hx,hy⟩
  · simp at hy
  · obtain ⟨hs,_,hp,hle⟩ := split_rare he hx
    rw [hs] at hy
    obtain rfl := List.eq_of_mem_replicate hy
    exact .inr ⟨hx,rfl,hp,hle⟩

theorem split_sum (he : 0 < ε) (x : ℝ) : (split ε x).sum = x := by
  by_cases hx : 0 < x
  · obtain ⟨hs,hn,_⟩ := split_rare he hx
    rw [hs, List.sum_replicate, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  · rw [split, ite_eq_right hx, single_sum]

theorem split_output (he : 0 < ε) (x : ℝ) : Output 0 x ↑(split ε x) := by
  refine ⟨?_, fun h => (h rfl).elim⟩
  by_cases hx : 0 < x
  · obtain ⟨hs,_,hp,_⟩ := split_rare he hx
    have h := split_sum he x
    rw [hs] at h
    rw [mass, Multiset.map_coe, Multiset.sum_coe, hs, List.map_replicate,
      abs_of_pos hp, abs_of_pos hx]
    exact h
  · rw [split, ite_eq_right hx, single_coe, mass_front]

/-- At later events the very same construction applies exactly when
the incoming mass of this family vanishes. -/
def outgoing (ε p x : ℝ) : Multiset ℝ :=
  if p = 0 then ↑(split ε x) else front x

theorem outgoing_spec (he : 0 < ε) (p x : ℝ) :
    Output p x (outgoing ε p x) ∧ (outgoing ε p x).sum = x := by
  by_cases hp : p = 0
  · subst p
    rw [outgoing, ite_eq_left rfl, Multiset.sum_coe]
    exact ⟨split_output he x, split_sum he x⟩
  · rw [outgoing, ite_eq_right hp]
    exact ⟨⟨mass_front _, fun _ => rfl⟩, by rw [← single_coe, Multiset.sum_coe, single_sum]⟩

theorem split_count (he : 0 < ε) (x : ℝ) : ((split ε x).length : ℝ) ≤ 1 + |x| / ε := by
  apply le_trans _ (Finiteness.split_fan (abs_nonneg x) he).1
  suffices (split ε x).length ≤ max 1 ⌈|x| / ε⌉₊ by exact_mod_cast this
  by_cases hx : 0 < x
  · rw [(split_rare he hx).1, List.length_replicate, abs_of_pos hx]
    exact le_max_right _ _
  · rw [split, ite_eq_right hx]
    apply le_trans _ (le_max_left _ _)
    unfold single
    split <;> simp

/-- A whole family of ordered launch packets at their actual lifts. -/
def launch {W : Measure Circle} {bad : Set Circle} {η : ℝ} (m : Sampling.CircleMesh W bad η)
    (f : Circle → List ℝ) : List Crossings.Front :=
  (List.range m.grid.n).flatMap fun i => Crossings.packet (m.lift i) (f (m.node i))

open PrefixLink.CrossingGeometry

private theorem flatten_nodes {α : Type*} {W : Measure Circle} {bad : Set Circle} {η : ℝ}
    (m : Sampling.CircleMesh W bad η) (f : Circle → List α) :
    (((List.range m.grid.n).flatMap fun i => f (m.node i)) : Multiset α) =
      ∑ q ∈ m.mesh.nodes, (f q : Multiset α) := by
  classical
  have flat (k : ℕ) : (((List.range k).flatMap fun i => f (m.node i)) : Multiset α) =
      ∑ i ∈ Finset.range k, (f (m.node i) : Multiset α) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        ← Multiset.coe_add, ih, Finset.sum_range_succ]
  exact (flat _).trans (Finset.sum_image (f := fun q => (f q : Multiset α)) m.node_inj).symm

theorem roster_launch {W : Measure Circle} {bad : Set Circle} {η : ℝ}
    (m : Sampling.CircleMesh W bad η) (f : Circle → List ℝ) :
    roster (launch m f) = ∑ q ∈ m.mesh.nodes, (f q : Multiset ℝ) := by
  rw [← flatten_nodes]
  simp [roster, launch, Crossings.packet, List.map_flatMap, Function.comp_def]

/-- Equality of the signed whole-period sum, also for the contact family. -/
theorem signed_sum {m : Sampling.Mesh Circle} {μ ν : SignedMeasure Circle}
    {W : Measure Circle} [IsFiniteMeasure W] {C η : ℝ}
    (h : m.Sample μ ν W C η) (f : Circle → List ℝ) (hs : ∀ q, (f q).sum = μ {q}) :
    (∑ q ∈ m.nodes, (f q : Multiset ℝ)).sum = μ univ := by
  classical
  let addSum : Multiset ℝ →+ ℝ := ⟨⟨Multiset.sum, by simp⟩, Multiset.sum_add⟩
  have hz : μ (univ \ ↑m.nodes) = 0 := μ.null_of_totalVariation_zero (by
    rw [← compl_eq_univ_sdiff, h.supported])
  have hd : (m.nodes : Set Circle).PairwiseDisjoint (fun q => ({q} : Set Circle)) :=
    fun _ _ _ _ hne => disjoint_singleton.mpr hne
  have eq : (↑m.nodes : Set Circle) = ⋃ q ∈ m.nodes, ({q} : Set Circle) :=
    (biUnion_of_singleton (m.nodes : Set Circle)).symm
  change addSum _ = _
  rw [map_sum, ← μ.of_add_of_sdiff m.nodes.measurableSet MeasurableSet.univ (subset_univ _),
    hz, add_zero, eq, μ.of_biUnion_finset hd (fun q _ => .singleton q)]
  exact Finset.sum_congr rfl fun q _ => (Multiset.sum_coe _).trans (hs q)

end InitialFans

namespace Sampling.Plan

open InitialFans PrefixLink.CrossingGeometry Family
open UnitInteractions (Output front mass_add mass_front)

variable {F : RiemannSolver} {u : Profile} (p : Plan F u) (n : ℕ) {ε : ℝ}

/-- The sign convention is the same for the two sounds. The contact
strength is the signed jump of entropy between the two middle states. -/
def atom (a : Family) (q : Circle) : ℝ :=
  match a with
  | fast => (p.sampled n).acoustic.μw {q}
  | slow => (p.sampled n).acoustic.μz {q}
  | contact => (p.sampled n).μc {q}

def pieces (ε : ℝ) (a : Family) (q : Circle) : List ℝ :=
  match a with
  | fast | slow => InitialFans.split ε (p.atom n a q)
  | contact => single (p.atom n a q)

theorem pieces_sum (he : 0 < ε) (a : Family) (q : Circle) :
    (p.pieces n ε a q).sum = p.atom n a q := by
  cases a <;> simp only [pieces, split_sum he, single_sum]

theorem pieces_output (he : 0 < ε) (a : Family) (q : Circle) :
    Output 0 (p.atom n a q) ↑(p.pieces n ε a q) := by
  cases a with
  | fast | slow => exact split_output he _
  | contact =>
    rw [pieces, single_coe]
    exact ⟨mass_front _, fun _ => rfl⟩

def initialStage (ε : ℝ) (a : Family) := launch (p.grid n) (p.pieces n ε a)

theorem initialStage_roster (ε : ℝ) (a : Family) :
    roster (p.initialStage n ε a) =
      ∑ q ∈ (p.grid n).mesh.nodes, (p.pieces n ε a q : Multiset ℝ) :=
  roster_launch _ _

/-- Stage zero of a diagram. No flights or events are read at prefix zero. -/
def initialDiagram (ε : ℝ) : Diagram where
  time _ := 0
  site _ := 0
  stage _ := p.initialStage n ε
  paths _ _ := []
  event _ := ⟨0,0,0,0,0,0,0⟩
  primaryFast _ := false

theorem initialLayout (ε : ℝ) : (p.initialDiagram n ε).Layout 0 :=
  ⟨rfl, by simp, by simp, zero_le_one, by simp, by simp, by simp⟩

/-- Supply the initial rosters to a history independently of how
the continuation chooses the cut or the lifts of the fronts. -/
def fansOfRosters (he : 0 < ε) {d : PrefixLink.History}
    (sound : d.sounds 0 = roster (p.initialStage n ε fast) + roster (p.initialStage n ε slow))
    (contacts : d.contacts 0 = roster (p.initialStage n ε contact)) :
    p.Fans n d where
  w q := ↑(p.pieces n ε fast q)
  z q := ↑(p.pieces n ε slow q)
  wsplit q _ := p.pieces_output n he fast q
  zsplit q _ := p.pieces_output n he slow q
  sounds := by simp only [sound, initialStage_roster]
  contacts := by simp only [contacts, initialStage_roster, pieces, single_coe, atom]

/-- All subsequent stages and choices of speeds remain free. -/
def initialFans (he : 0 < ε) {D : Diagram} (start : D.stage 0 = p.initialStage n ε) :
    p.Fans n D.history :=
  p.fansOfRosters n he (by simp only [Diagram.history, start])
    (by simp only [Diagram.history, start])

/-- Using the mesh tolerance itself needs no extra positivity hypothesis. -/
def meshFans : p.Fans n (p.initialDiagram n (p.η n)).history :=
  p.initialFans n (p.grid n).grid.positive rfl

theorem exists_fans (he : 0 < ε) : ∃ D : Diagram, D.Layout 0 ∧
    D.stage 0 = p.initialStage n ε ∧ Nonempty (p.Fans n D.history) :=
  ⟨_,p.initialLayout n ε,rfl,⟨p.initialFans n he rfl⟩⟩

theorem initial_signed (he : 0 < ε) :
    (roster (p.initialStage n ε fast)).sum = (p.sampled n).acoustic.μw univ ∧
    (roster (p.initialStage n ε slow)).sum = (p.sampled n).acoustic.μz univ ∧
    (roster (p.initialStage n ε contact)).sum = (p.sampled n).μc univ := by
  simp only [initialStage_roster]
  exact ⟨signed_sum (p.signed n).w _ (p.pieces_sum n he fast),
    signed_sum (p.signed n).z _ (p.pieces_sum n he slow),
    signed_sum (p.signed n).k _ (p.pieces_sum n he contact)⟩

theorem initial_mass (he : 0 < ε) :
    UnitInteractions.mass (roster (p.initialStage n ε fast)) +
      UnitInteractions.mass (roster (p.initialStage n ε slow)) = (packet (p.sampled n)).sound ∧
    UnitInteractions.mass (roster (p.initialStage n ε contact)) =
      (packet (p.sampled n)).contacts := by
  simp only [initialStage_roster]
  have fam (a : Family) := fun q (_ : q ∈ (p.grid n).mesh.nodes) => p.pieces_output n he a q
  exact ⟨congrArg₂ (· + ·) (PrefixLink.mass_packets (p.signed n).w (fam fast))
    (PrefixLink.mass_packets (p.signed n).z (fam slow)),
    PrefixLink.mass_packets (p.signed n).k (fam contact)⟩

private theorem roster_card (s : List Crossings.Front) : (roster s).card = s.length := by
  simp [roster]

/-- Each contact costs at most one label regardless of its magnitude. -/
theorem contacts_count (ε : ℝ) :
    (p.initialStage n ε contact).length ≤ (p.grid n).grid.n := by
  rw [← roster_card]
  rw [initialStage_roster, Multiset.card_sum, ← (p.grid n).card]
  calc
    _ ≤ ∑ _q ∈ (p.grid n).mesh.nodes, 1 := by
      apply Finset.sum_le_sum
      intro q _
      simp only [pieces, Multiset.coe_card, single]
      split <;> simp
    _ = _ := by simp

private theorem sounds_count (he : 0 < ε) (a : Family) (ha : a ≠ contact) :
    ((p.initialStage n ε a).length : ℝ) ≤ (p.grid n).grid.n +
      UnitInteractions.mass (roster (p.initialStage n ε a)) / ε := by
  let addMass : Multiset ℝ →+ ℝ :=
    ⟨⟨UnitInteractions.mass, by simp [UnitInteractions.mass]⟩, mass_add⟩
  rw [← roster_card]
  change ((roster (p.initialStage n ε a)).card : ℝ) ≤
    (p.grid n).grid.n + addMass (roster (p.initialStage n ε a)) / ε
  rw [initialStage_roster, Multiset.card_sum, Nat.cast_sum, map_sum, ← (p.grid n).card]
  calc
    _ ≤ ∑ q ∈ (p.grid n).mesh.nodes, (1 + addMass ↑(p.pieces n ε a q) / ε) := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [show addMass ↑(p.pieces n ε a q) = _ from (p.pieces_output n he a q).total]
      cases a with
      | fast | slow => exact split_count he _
      | contact => exact (ha rfl).elim
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_div]; simp

/-- Enumerate every copy, including equal pieces of a single rarefaction. -/
def initialFronts (ε : ℝ) :=
  p.initialStage n ε fast ++ p.initialStage n ε slow ++ p.initialStage n ε contact

def initialRoster (ε : ℝ) : Finiteness.Roster :=
  ↑((p.initialFronts n ε).zipIdx.map fun z => (z.2, |z.1.σ|))

theorem initial_values (ε : ℝ) : Finiteness.Roster.values (p.initialRoster n ε) =
    (((p.initialDiagram n ε).history.sounds 0 +
       (p.initialDiagram n ε).history.contacts 0).map abs) := by
  rw [Finiteness.Roster.values, initialRoster, Multiset.map_coe, List.map_map]
  change ((List.map (Crossings.Front.weight ∘ Prod.fst) (p.initialFronts n ε).zipIdx) :
    Multiset ℝ) = _
  rw [← List.map_map, List.zipIdx_map_fst]
  simp [initialFronts, initialDiagram, Diagram.history, roster, Multiset.coe_add,
    Function.comp_def]
  exact List.Perm.refl _

theorem initial_ids (ε : ℝ) :
    Finiteness.Roster.ids (p.initialRoster n ε) = Finset.range (p.initialFronts n ε).length := by
  rw [Finiteness.Roster.ids, initialRoster, Multiset.map_coe, List.map_map]
  change (↑((p.initialFronts n ε).zipIdx.map Prod.snd) : Multiset ℕ).toFinset = _
  rw [List.zipIdx_map_snd, ← List.range_eq_range']
  exact Multiset.toFinset_range _

/-- The finite label bound uses only acoustic mass in its second term. -/
theorem initial_count (he : 0 < ε) :
    ((Finiteness.Roster.ids (p.initialRoster n ε)).card : ℝ) ≤
      3 * (p.grid n).grid.n + (packet (p.sampled n)).sound / ε := by
  rw [initial_ids, Finset.card_range, initialFronts, List.length_append, List.length_append,
    Nat.cast_add, Nat.cast_add, ← (p.initial_mass n he).1, add_div]
  have hc : ((p.initialStage n ε contact).length : ℝ) ≤ (p.grid n).grid.n := by
    exact_mod_cast p.contacts_count n ε
  linarith only [hc, p.sounds_count n he fast (by intro h; cases h),
    p.sounds_count n he slow (by intro h; cases h)]

theorem initial_nodup (ε : ℝ) : ((p.initialRoster n ε).map Prod.fst).Nodup := by
  rw [initialRoster, Multiset.map_coe, List.map_map]
  exact List.nodup_zipIdx_map_snd _

theorem initial_member (he : 0 < ε) (a : Family) {f : Crossings.Front}
    (hf : f ∈ p.initialStage n ε a) :
    ∃ i ∈ (p.grid n).grid.I, f.x = (p.grid n).lift i ∧
      f.σ ∈ p.pieces n ε a ((p.grid n).node i) ∧ f.σ ≠ 0 ∧
      (a ≠ contact → 0 < f.σ → f.σ ≤ ε) := by
  obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  refine ⟨i,(p.grid n).grid.mem_I.mpr (List.mem_range.mp hi),rfl,hx,?_⟩
  change x ≠ 0 ∧ (a ≠ contact → 0 < x → x ≤ ε)
  cases a with
  | contact =>
    simp only [pieces, single] at hx
    split at hx
    · simp at hx
    · simp only [List.mem_singleton] at hx
      exact ⟨by rwa [hx],fun h => (h rfl).elim⟩
  | fast | slow =>
    simp only [pieces] at hx
    rcases mem_split he hx with ⟨h,rfl⟩ | ⟨_,_,h,hle⟩
    · exact ⟨h.ne,fun _ h' => (h.not_gt h').elim⟩
    · exact ⟨h.ne',fun _ _ => hle⟩

theorem initialRoster_positive (he : 0 < ε) {z : ℕ × ℝ} (hz : z ∈ p.initialRoster n ε) :
    0 < z.2 := by
  rw [initialRoster, Multiset.mem_coe] at hz
  obtain ⟨⟨f,i⟩,hf,rfl⟩ := List.mem_map.mp hz
  have mem : f ∈ p.initialFronts n ε := by
    rw [← List.zipIdx_map_fst 0 (p.initialFronts n ε)]
    exact List.mem_map.mpr ⟨(f,i),hf,rfl⟩
  apply abs_pos.mpr
  simp only [initialFronts,List.mem_append] at mem
  rcases mem with (h | h) | h <;>
    obtain ⟨_,_,_,_,ne,_⟩ := p.initial_member n he _ h <;> exact ne

/-- This is the quantity read by `Finiteness.Book.Accounts.total` at zero. -/
theorem initialRoster_mass (he : 0 < ε) :
    UnitInteractions.mass (Finiteness.Roster.values (p.initialRoster n ε)) =
      (F.measurements (p.sample n)).1.total + (F.measurements (p.sample n)).2 := by
  have eq (s : Multiset ℝ) : UnitInteractions.mass (s.map abs) = UnitInteractions.mass s := by
    simp [UnitInteractions.mass]
  rw [initial_values, eq, (p.sampled n).measurements_eq]
  simp only [initialDiagram, Diagram.history, mass_add, (p.initial_mass n he).1,
    (p.initial_mass n he).2]
  rfl

/-- The first-generation bound of Lemma 2.5, with constants independent
of the sample index. Here the two mesh tolerances are taken equal. -/
theorem eventual_initial_count (D : ℝ) (turns : ℕ) :
    ∀ᶠ j in atTop, (Finiteness.Roster.ids (p.initialRoster j (p.η j))).card ≤
      (Finiteness.Limits.mesh (3 * (5 + 4 * (combined p.exact).real univ))
        ((packet p.exact).sound + 1) D turns (p.η j)).start := by
  filter_upwards [p.vanish.eventually (gt_mem_nhds zero_lt_one),
    (PrefixLink.samplingError_tendsto p.W p.coeff p.vanish).eventually
      (gt_mem_nhds zero_lt_one)] with j hj he
  have hp := (p.grid j).grid.positive
  have cnt := (p.grid j).card_le hj.le le_rfl
  rw [(p.grid j).card] at cnt
  have hs : (packet (p.sampled j)).sound ≤ (packet p.exact).sound + 1 := by
    unfold PrefixLink.Measures.sound
    unfold PrefixLink.samplingError WaveMass.size at he
    linarith only [(p.signed j).w.period.variation, (p.signed j).z.period.variation, he]
  have bound := (p.initial_count j hp).trans (add_le_add
    (mul_le_mul_of_nonneg_left cnt (by norm_num : (0:ℝ) ≤ 3))
    (div_le_div_of_nonneg_right hs hp.le))
  rw [← mul_div_assoc] at bound
  unfold Finiteness.Limits.mesh
  exact_mod_cast bound.trans (Nat.le_ceil _)

/-- The left and right states at consecutive cuts determine all three
families. This includes the final pair of cuts across the period seam. -/
theorem node_atoms {i : ℕ} (hi : i ∈ (p.grid n).grid.I) :
    let m := p.grid n
    let l := u (m.grid.cut i)
    let r := u (m.grid.cut (i+1))
    p.atom n slow (m.node i) = F.α l r ∧
    p.atom n contact (m.node i) = F.k l r ∧
    p.atom n fast (m.node i) = F.β l r := by
  obtain ⟨hl,hr⟩ := (p.grid n).sampleProfile_periodLift p.exact.bv.1 hi
  simp only [atom, (p.sampled n).μz_singleton, (p.sampled n).μc_singleton,
    (p.sampled n).μw_singleton]
  simp only [RiemannSolver.jump, sample, hl, hr, and_self]

theorem seam : u ((p.grid n).grid.cut (p.grid n).grid.n) = u ((p.grid n).grid.cut 0) := by
  rw [(p.grid n).grid.period,p.exact.bv.1]

end Sampling.Plan

namespace InitialFans
open PrefixLink.CrossingGeometry Family PhysicalTimes EntropyProduction Metric

variable {G : Gas} {b x y z : State} {Ω : Set State} {ε σ : ℝ}

/-- A single physical jump. The rarefaction condition uses the pressure
integral along the isentrope, in the direction of increasing position. -/
inductive Edge (G : Gas) (b : State) (ε : ℝ) : State → Family × ℝ → State → Prop where
  | shock {l r : State} {a : Family} {d s : ℝ}
      (drop : d < 0) (strength : velocity r - velocity l = d)
      (speed : (a = slow ∧ s < 0 ∧ entropy l < entropy r) ∨
        (a = fast ∧ 0 < s ∧ entropy r < entropy l))
      (jump : RankineHugoniot G l r s) : Edge G b ε l (a,d) r
  | rare {l r : State} {a : Family} {d : ℝ}
      (rise : 0 < d) (size : d ≤ ε) (strength : velocity r - velocity l = d)
      (isentropic : entropy r = entropy l)
      (law : let I := ∫ p in pressure l..pressure r,
          (G.soundSpeed (velocity b,p,entropy l))⁻¹
        (a = slow ∧ pressure r < pressure l ∧ I = -d) ∨
        (a = fast ∧ pressure l < pressure r ∧ I = d)) : Edge G b ε l (a,d) r
  | stationary {l r : State} {k : ℝ} (nz : k ≠ 0) (vel : velocity l = velocity r)
      (press : pressure l = pressure r) (strength : entropy r - entropy l = k) :
      Edge G b ε l (contact,k) r

/-- The intermediate state is shared by successive fronts. An empty
list forces its endpoints to coincide, including at a missing contact. -/
inductive Chain (G : Gas) (b : State) (Ω : Set State) (ε : ℝ) :
    State → List (Family × ℝ) → State → Prop where
  | nil {l : State} (inside : l ∈ Ω) : Chain G b Ω ε l [] l
  | cons {l m r : State} {v : Family × ℝ} {s : List (Family × ℝ)}
      (inside : l ∈ Ω) (edge : Edge G b ε l v m) (tail : Chain G b Ω ε m s r) :
      Chain G b Ω ε l (v :: s) r

theorem Chain.append {s t : List (Family × ℝ)}
    (hs : Chain G b Ω ε x s y) (ht : Chain G b Ω ε y t z) :
    Chain G b Ω ε x (s ++ t) z := by
  induction hs with
  | nil => exact ht
  | cons h e _ ih => exact .cons h e (ih ht)

/-- Pressure along either branch is measured from the common anchor
of that branch, which is on the right for a w-wave. -/
private structure Point (G : Gas) (b : State) (Ω : Set State) (x y : State) (t : ℝ) : Prop where
  inside : y ∈ Ω
  entropy_eq : entropy y = entropy x
  zero : t = 0 → y = x
  integral : (∫ p in pressure x..pressure y, (G.soundSpeed (velocity b,p,entropy x))⁻¹) = -t

private theorem Point.integrable {t : ℝ} (h : Point G b Ω x y t) :
    IntervalIntegrable (fun p => (G.soundSpeed (velocity b,p,entropy x))⁻¹)
      volume (pressure x) (pressure y) := by
  by_cases ht : t = 0
  · rw [h.zero ht]
  · exact intervalIntegral.intervalIntegrable_of_integral_ne_zero
      (h.integral.trans_ne (neg_ne_zero.mpr ht))

private theorem Point.between {t d : ℝ} (h : Point G b Ω x y t)
    (k : Point G b Ω x z (t+d)) (hd : 0 < d) :
    pressure z < pressure y ∧
      (∫ p in pressure y..pressure z, (G.soundSpeed (velocity b,p,entropy x))⁻¹) = -d := by
  have eq := (intervalIntegral.integral_interval_sub_left k.integrable h.integrable).symm
  rw [k.integral,h.integral,show -(t+d) - -t = -d by ring] at eq
  refine ⟨?_,eq⟩
  by_contra! hp
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) hp
    (fun p => inv_nonneg.mpr (show 0 ≤ G.soundSpeed (velocity b,p,entropy x) from
      Real.sqrt_nonneg _))
  exact (neg_lt_zero.mpr hd).not_ge (hn.trans_eq eq)

/-- Advance the z-chain on its right and extend the w-chain on its
left. This gives left-to-right order for both lists of equal pieces. -/
private theorem rare_chains (he : 0 < ε) (hs : 0 < σ)
    (Z W : ℝ → State) (hz : Z 0 = x) (hw : W 0 = x) (hx : x ∈ Ω)
    (pts : ∀ t ∈ Icc 0 σ, Point G b Ω x (Z t) t ∧ Point G b Ω x (W t) t)
    (vz : ∀ t, velocity (Z t) = velocity x + t)
    (vw : ∀ t, velocity (W t) = velocity x - t) :
    Chain G b Ω ε x ((split ε σ).map (Prod.mk slow)) (Z σ) ∧
    Chain G b Ω ε (W σ) ((split ε σ).map (Prod.mk fast)) x := by
  let N := ⌈σ / ε⌉₊
  let d := σ / N
  obtain ⟨hsplit,hn,hd,hsize⟩ := split_rare he hs
  have full : (N : ℝ) * d = σ := mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  have hd' : 0 < d := hd
  have build (k : ℕ) (hk : k ≤ N) :
      Chain G b Ω ε x (List.replicate k (slow,d)) (Z (k*d)) ∧
      Chain G b Ω ε (W (k*d)) (List.replicate k (fast,d)) x := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, hz, hw, List.replicate_zero]
      exact ⟨.nil hx,.nil hx⟩
    | succ k ih =>
      obtain ⟨iz,iw⟩ := ih (Nat.le_of_succ_le hk)
      have high : (k:ℝ) * d + d ≤ σ := by
        simpa only [Nat.cast_succ, add_mul, one_mul] using
          (mul_le_mul_of_nonneg_right (show (k+1:ℕ) ≤ (N:ℝ) by exact_mod_cast hk) hd'.le).trans_eq full
      have lo : 0 ≤ (k:ℝ) * d := by positivity
      obtain ⟨z₁,w₁⟩ := pts (k*d) ⟨lo,(le_add_of_nonneg_right hd'.le).trans high⟩
      obtain ⟨z₂,w₂⟩ := pts (k*d+d) ⟨add_nonneg lo hd'.le,high⟩
      obtain ⟨pz,ez⟩ := z₁.between z₂ hd'
      obtain ⟨pw,ew⟩ := w₁.between w₂ hd'
      rw [Nat.cast_succ,add_mul,one_mul]
      constructor
      · rw [List.replicate_succ']
        refine iz.append (.cons z₁.inside (.rare hd' hsize ?_
          (z₂.entropy_eq.trans z₁.entropy_eq.symm) ?_) (.nil z₂.inside))
        · rw [vz,vz]; ring
        · exact .inl ⟨rfl,pz,by rw [z₁.entropy_eq]; exact ez⟩
      · refine .cons w₂.inside (.rare hd' hsize ?_
          (w₁.entropy_eq.trans w₂.entropy_eq.symm) ?_) iw
        · rw [vw,vw]; ring
        · exact .inr ⟨rfl,pw,by rw [w₂.entropy_eq,intervalIntegral.integral_symm,ew,neg_neg]⟩
  have both := build N le_rfl
  rw [full] at both
  rw [hsplit, List.map_replicate, List.map_replicate]
  exact both

/-- Shrink once before cutting a wave. Every intermediate parameter
then stays in the same neighbourhood, independently of ε. -/
private theorem along {P : ℝ × State → Prop} (h : ∀ᶠ q in 𝓝 ((0:ℝ),b), P q) :
    ∀ᶠ q in 𝓝 ((0:ℝ),b), ∀ t ∈ Icc 0 q.1, P (t,q.2) := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp h
  filter_upwards [closedBall_mem_nhds ((0:ℝ),b) hr] with q hq
  intro t ht
  apply sub
  simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,sub_zero] at hq ⊢
  refine (max_le_max ?_ le_rfl).trans hq
  rw [abs_of_nonneg ht.1,abs_of_nonneg (ht.1.trans ht.2)]
  exact ht.2

private theorem nearby_ends (a : LocalProfile.Curves G b) (hΩ : Ω ∈ 𝓝 b) :
    ∀ᶠ q in 𝓝 ((0:ℝ),b), zEnd a q ∈ Ω ∧ wStart a q ∈ Ω := by
  have ds {m : ℝ} (c : LocalProfile.Curve b m) :
      ContinuousAt (fun q : ℝ × State => c.ds q.1 q.2) (0,b) := by
    have hc : ContinuousAt (fun q : ℝ × State => Interaction.shock q.1) (0,b) := by
      unfold Interaction.shock
      fun_prop
    exact (hc.pow 3).mul c.cont
  have hv := (continuousAt_snd (p := ((0:ℝ),b))).fst
  have hp := (continuousAt_snd (p := ((0:ℝ),b))).snd.fst
  have hs := (continuousAt_snd (p := ((0:ℝ),b))).snd.snd
  have hz : ContinuousAt (zEnd a) (0,b) := (hv.add continuousAt_fst).prodMk
    ((hp.add a.z.smooth.continuousAt).prodMk (hs.add (ds a.z)))
  have hw : ContinuousAt (wStart a) (0,b) := (hv.sub continuousAt_fst).prodMk
    ((hp.sub a.w.smooth.continuousAt).prodMk (hs.sub (ds a.w)))
  have ez : zEnd a (0,b) = b := by
    simp [zEnd, a.z.zero.self_of_nhds, velocity, pressure, entropy]
  have ew : wStart a (0,b) = b := by
    simp [wStart, a.w.zero.self_of_nhds, velocity, pressure, entropy]
  exact (hz.tendsto.eventually (eventually_mem_set.mpr (ez.symm ▸ hΩ))).and
    (hw.tendsto.eventually (eventually_mem_set.mpr (ew.symm ▸ hΩ)))

private theorem branches (m : GasSolver G b) (hΩ : Ω ∈ 𝓝 b) :
    ∀ᶠ q : ℝ × State in 𝓝 (0,b), ∀ ε > 0,
      Chain G b Ω ε q.2 ((split ε q.1).map (Prod.mk slow)) (zEnd m.curves q) ∧
      Chain G b Ω ε (wStart m.curves q) ((split ε q.1).map (Prod.mk fast)) q.2 := by
  obtain ⟨_,_,_,_,_,_,_,_,hfac,_,signs⟩ := m.smooth
  have hs := (continuousAt_snd (p := ((0:ℝ),b))).tendsto
  have ends := nearby_ends m.curves hΩ
  filter_upwards [hs.eventually (eventually_mem_set.mpr hΩ), hs.eventually m.curves.z.zero,
    hs.eventually m.curves.w.zero, m.hugoniot.z, m.hugoniot.w, ends, signs,
    along (ends.and m.rare)] with q hx hz hw rz rwave hends hsign whole
  intro ε he
  let Z := fun t : ℝ => zEnd m.curves (t,q.2)
  let W := fun t : ℝ => wStart m.curves (t,q.2)
  have ez : Z 0 = q.2 := by simp [Z,zEnd,hz,velocity,pressure,entropy]
  have ew : W 0 = q.2 := by simp [W,wStart,hw,velocity,pressure,entropy]
  change Chain G b Ω ε _ _ (Z q.1) ∧ Chain G b Ω ε (W q.1) _ _
  rcases lt_trichotomy q.1 0 with h | h | h
  · obtain ⟨s,hs,rhz⟩ := rz h
    obtain ⟨v,hv,rhw⟩ := rwave h
    have hp : 0 < m.curves.z.ds q.1 q.2 := by
      rw [LocalProfile.Curve.ds,Interaction.shock,max_eq_left (neg_nonneg.mpr h.le)]
      exact mul_pos (pow_pos (neg_pos.mpr h) _) hsign.2.1
    have hn : m.curves.w.ds q.1 q.2 < 0 := by
      rw [LocalProfile.Curve.ds,hfac,Pi.neg_apply,mul_neg]
      exact neg_lt_zero.mpr hp
    rw [split_shock ε h]
    exact ⟨.cons hx (.shock h (add_sub_cancel_left _ _)
        (.inl ⟨rfl,hs,lt_add_of_pos_right _ hp⟩) rhz) (.nil hends.1),
      .cons hends.2 (.shock h (sub_sub_cancel _ _)
        (.inr ⟨rfl,hv,lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ hn)⟩) rhw) (.nil hx)⟩
  · rw [h,ez,ew,split_zero]
    exact ⟨.nil hx,.nil hx⟩
  · refine rare_chains he h Z W ez ew hx ?_ (fun _ => rfl) (fun _ => rfl)
    intro t ht
    obtain ⟨⟨iz,iw⟩,laws⟩ := whole t ht
    obtain ⟨jz,jw⟩ := laws ht.1
    refine ⟨⟨iz,?_,fun ht => ht.symm ▸ ez,jz⟩,⟨iw,?_,fun ht => ht.symm ▸ ew,?_⟩⟩
    · simp [Z,zEnd,entropy,m.curves.z.ds_rare ht.1]
    · simp [W,wStart,entropy,m.curves.w.ds_rare ht.1]
    · rw [intervalIntegral.integral_symm]
      exact congrArg Neg.neg jw

theorem Chain.left {s : List (Family × ℝ)} (h : Chain G b Ω ε x s y) : x ∈ Ω := by
  cases h <;> assumption

theorem Chain.right {s : List (Family × ℝ)} (h : Chain G b Ω ε x s y) : y ∈ Ω := by
  induction h <;> assumption

private theorem middle (hx : x ∈ Ω) (hy : y ∈ Ω) (hv : velocity x = velocity y)
    (hp : pressure x = pressure y) (hk : entropy y - entropy x = σ) :
    Chain G b Ω ε x ((single σ).map (Prod.mk contact)) y := by
  by_cases hs : σ = 0
  · have eq : x = y := Prod.ext hv (Prod.ext hp (sub_eq_zero.mp (hk.trans hs)).symm)
    rw [single,ite_eq_left hs,eq]
    exact .nil hy
  · rw [single,ite_eq_right hs]
    exact .cons hx (.stationary hs hv hp hk) (.nil hy)

/-- Strengths in spatial order. The middle list is empty at a zero
contact even if either sound wave changes entropy. -/
def ordered (ε α k β : ℝ) : List (Family × ℝ) :=
  (split ε α).map (Prod.mk slow) ++ (single k).map (Prod.mk contact) ++
    (split ε β).map (Prod.mk fast)

/-- The pressures on the two sides of the contact agree by the
pressure root equation of the chosen solver. -/
theorem local_chain (m : GasSolver G b) (hΩ : Ω ∈ 𝓝 b) :
    ∀ᶠ q : State × State in 𝓝 (b,b), ∀ ε > 0, Chain G b Ω ε q.1
      (ordered ε (m.F.α q.1 q.2) (m.F.k q.1 q.2) (m.F.β q.1 q.2)) q.2 := by
  have hl := (continuousAt_fst (p := (b,b))).tendsto
  have hr := (continuousAt_snd (p := (b,b))).tendsto
  have ha : Tendsto (Function.uncurry m.F.α) (𝓝 (b,b)) (𝓝 0) := by
    have hu : ContinuousAt velocity b := continuousAt_fst
    simpa [Function.uncurry,RiemannSolver.α,RiemannSolver.β] using!
      ((hu.tendsto.comp hr).sub m.solves.small).sub (hu.tendsto.comp hl)
  have hz := (ha.prodMk_nhds hl).eventually (branches m hΩ)
  have hw := (m.solves.small.prodMk_nhds hr).eventually (branches m hΩ)
  filter_upwards [hz,hw,m.solves.pressure_jump,m.solves.z_jump,m.solves.w_jump]
    with q z w hp hs ht
  intro ε he
  have L := (z ε he).1
  have R := (w ε he).2
  refine (L.append (middle L.right R.left ?_ ?_ ?_)).append R
  · change velocity q.1 + m.F.α q.1 q.2 = velocity q.2 - m.F.β q.1 q.2
    unfold RiemannSolver.α RiemannSolver.β
    ring
  · change pressure q.1 + m.curves.z.dp (m.F.α q.1 q.2,q.1) =
      pressure q.2 - m.curves.w.dp (m.F.β q.1 q.2,q.2)
    linarith only [hp]
  · change entropy q.2 - m.curves.w.ds (m.F.β q.1 q.2) q.2 -
      (entropy q.1 + m.curves.z.ds (m.F.α q.1 q.2) q.1) = m.F.k q.1 q.2
    rw [← hs, ← ht]
    unfold RiemannSolver.k RiemannSolver.sz RiemannSolver.sw
    ring

theorem chain_radius (m : GasSolver G b) (hΩ : Ω ∈ 𝓝 b) :
    ∃ r > 0, ∀ l ∈ closedBall b r, ∀ v ∈ closedBall b r, ∀ ε > 0,
      Chain G b Ω ε l (ordered ε (m.F.α l v) (m.F.k l v) (m.F.β l v)) v := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (local_chain m hΩ)
  refine ⟨r,hr,fun l hl v hv => sub (show (l,v) ∈ closedBall (b,b) r from ?_)⟩
  rw [mem_closedBall,Prod.dist_eq]
  exact max_le hl hv

end InitialFans

namespace Sampling.Plan

open PrefixLink.CrossingGeometry Family Metric

variable {G : Gas} {b : State} {F : RiemannSolver} {u : Profile}

/-- One node in order of travel from left to right. -/
def nodeFronts (p : Plan F u) (n : ℕ) (ε : ℝ) (q : Circle) : List (Family × ℝ) :=
  (p.pieces n ε slow q).map (Prod.mk slow) ++ (p.pieces n ε contact q).map (Prod.mk contact) ++
    (p.pieces n ε fast q).map (Prod.mk fast)

def periodFronts (p : Plan F u) (n : ℕ) (ε : ℝ) :=
  (List.range (p.grid n).grid.n).flatMap fun i => p.nodeFronts n ε ((p.grid n).node i)

/-- The ordered chain and the stage lists contain exactly the same
family-labelled, signed entries, with multiplicity. -/
theorem period_roster (p : Plan F u) (n : ℕ) (ε : ℝ) :
    (p.periodFronts n ε : Multiset (Family × ℝ)) =
      (roster (p.initialStage n ε slow)).map (Prod.mk slow) +
      (roster (p.initialStage n ε contact)).map (Prod.mk contact) +
      (roster (p.initialStage n ε fast)).map (Prod.mk fast) := by
  have tag (a : Family) : (roster (p.initialStage n ε a)).map (Prod.mk a) =
      ∑ q ∈ (p.grid n).mesh.nodes, (((p.pieces n ε a q).map (Prod.mk a)) :
        Multiset (Family × ℝ)) := by
    let T : Multiset ℝ →+ Multiset (Family × ℝ) :=
      ⟨⟨Multiset.map (Prod.mk a), rfl⟩,Multiset.map_add _⟩
    rw [initialStage_roster]
    exact map_sum T _ _
  rw [tag, tag, tag, periodFronts, InitialFans.flatten_nodes (p.grid n) (p.nodeFronts n ε)]
  simp only [nodeFronts, ← Multiset.coe_add, Finset.sum_add_distrib]

theorem period_values (p : Plan F u) (n : ℕ) (ε : ℝ) :
    ((p.periodFronts n ε : Multiset (Family × ℝ)).map Prod.snd) =
      (p.initialDiagram n ε).history.sounds 0 + (p.initialDiagram n ε).history.contacts 0 := by
  rw [period_roster]
  simp only [initialDiagram, Diagram.history, Multiset.map_add, Multiset.map_map,
    Function.comp_def, Multiset.map_id']
  ac_rfl

/-- The label bound counts the edges of the spatial chain exactly. -/
theorem period_card (p : Plan F u) (n : ℕ) (ε : ℝ) :
    (p.periodFronts n ε).length = (Finiteness.Roster.ids (p.initialRoster n ε)).card := by
  rw [initial_ids, Finset.card_range]
  simpa only [initialDiagram, Diagram.history, roster_card, initialFronts,
    Multiset.card_map, Multiset.coe_card, Multiset.card_add, List.length_append] using
    congrArg Multiset.card (p.period_values n ε)

/-- Uniformly in the mesh and splitting tolerance, physical edges
join the actual sampled states, returning to the first cut. -/
theorem adjacent_states (m : GasSolver G b) {Ω : Set State} (hΩ : Ω ∈ 𝓝 b) :
    ∃ r > 0, ∀ {v : Profile}, (∀ x, v x ∈ closedBall b r) → ∀ (p : Plan m.F v) (n : ℕ)
      (ε : ℝ), 0 < ε →
      (∀ i ∈ (p.grid n).grid.I, InitialFans.Chain G b Ω ε (v ((p.grid n).grid.cut i))
        (p.nodeFronts n ε ((p.grid n).node i)) (v ((p.grid n).grid.cut (i+1)))) ∧
      InitialFans.Chain G b Ω ε (v ((p.grid n).grid.cut 0)) (p.periodFronts n ε)
        (v ((p.grid n).grid.cut 0)) := by
  obtain ⟨r,hr,solve⟩ := InitialFans.chain_radius m hΩ
  refine ⟨r,hr,?_⟩
  intro v inside p n ε he
  let cut := fun i => v ((p.grid n).grid.cut i)
  let fs := fun i => p.nodeFronts n ε ((p.grid n).node i)
  have localStep (i : ℕ) (hi : i ∈ (p.grid n).grid.I) :
      InitialFans.Chain G b Ω ε (cut i) (fs i) (cut (i+1)) := by
    obtain ⟨hz,hk,hw⟩ := p.node_atoms n hi
    simp only [fs,nodeFronts,pieces,hz,hk,hw]
    exact solve _ (inside _) _ (inside _) ε he
  have build (k : ℕ) (hk : k ≤ (p.grid n).grid.n) :
      InitialFans.Chain G b Ω ε (cut 0) ((List.range k).flatMap fs) (cut k) := by
    induction k with
    | zero => exact .nil (solve _ (inside _) _ (inside 0) ε he).left
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact (ih (Nat.le_of_succ_le hk)).append (localStep k ((p.grid n).grid.mem_I.mpr hk))
  have full := build _ le_rfl
  rw [show cut (p.grid n).grid.n = cut 0 from p.seam n] at full
  exact ⟨localStep,full⟩

end Sampling.Plan
end PeriodicEuler
end
end
