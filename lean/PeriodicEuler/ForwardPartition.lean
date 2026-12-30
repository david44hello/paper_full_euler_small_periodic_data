-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.LongWindow

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology
namespace PeriodicEuler
namespace ForwardPartition

open LongWindow (Window Family Evolution)
open CompressionLink (Constants)
open Composite (Runs)
open FiniteStrips (Model Short Ends Apart Layout Lift mapEnds Selection)
open MeshLink (proj Division)
open Decay (Piece)
open Sampling (Part)

set_option autoImplicit false

/-! The compression argument of Theorem 4.1. Test all possible terminal
blocks before choosing the short meshes. Only afterwards do we know
which blocks intervene between the two ends of each moved arc.
The two layouts can overlap each other and share all the run data. -/

variable {w : Window} {p : Compression.Scale} {b : MeshLink.Parameters p}
  {c : Constants} {μ ω : SignedMeasure Circle} {bad avoid : Set Circle}
  {J : Finset Arc} {V δ η : ℝ} {X : Model} {M i : ℕ}
  {α : Type} {L : Finset α} {P Q : Piece}

def carrier (P : Piece) := proj '' Ico P.1 P.2

theorem project_add (x : ℝ) (z : ℤ) : proj (x + z) = proj x := by
  symm
  apply QuotientAddGroup.eq.mpr
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z, by simp⟩

theorem carrier_add (a d : ℝ) (k : ℤ) :
    carrier (a + k, d + k) = carrier (a,d) := by
  ext q
  constructor
  · rintro ⟨x, ⟨h₁,h₂⟩, rfl⟩
    exact ⟨x-k, ⟨le_sub_iff_add_le.mpr h₁, sub_lt_iff_lt_add.mpr h₂⟩,
      by simpa using (project_add (x-k) k).symm⟩
  · rintro ⟨x, ⟨h₁,h₂⟩, rfl⟩
    exact ⟨x+k, ⟨add_le_add h₁ le_rfl, add_lt_add_left h₂ _⟩, project_add _ _⟩

/-- Switch between the right-continuous trace and the partition
convention. This also covers an empty interval and a complete turn. -/
theorem arc_eq_carrier (hs : Short P)
    (hz : Ends (fun x => μ.totalVariation {proj x} = 0) P) :
    μ (Acoustic.arc P.1 P.2) = μ (carrier P) := by
  have hm : MeasurableSet (carrier P) :=
    MeshLink.proj_meas measurableSet_Ico (Ico_subset_Ico le_rfl hs.2)
  have he : MeasurableSet (Acoustic.arc P.1 P.2) :=
    Acoustic.measurable_arc (by linarith only [hs.2])
  have sub : (Acoustic.arc P.1 P.2 \ carrier P) ∪ (carrier P \ Acoustic.arc P.1 P.2) ⊆
      {proj P.1} ∪ {proj P.2} := by
    rintro _ (⟨⟨x,hx,rfl⟩,hn⟩|⟨⟨x,hx,rfl⟩,hn⟩)
    · rcases hx.2.eq_or_lt with eq|lt
      · exact .inr (congrArg proj eq)
      exact (hn ⟨x,⟨hx.1.le,lt⟩,rfl⟩).elim
    · rcases hx.1.eq_or_lt with eq|lt
      · exact .inl (congrArg proj eq.symm)
      exact (hn ⟨x,⟨lt,hx.2.le⟩,rfl⟩).elim
  have h := (Sampling.change_set μ he hm).1
  rw [measureReal_def,measure_mono_null sub (measure_union_null hz.1 hz.2),
    ENNReal.toReal_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h

/-- Compression and the cutoff involve only the exact masses at the moved ends. -/
def keep (p : Compression.Scale) (μ : SignedMeasure Circle) (J : Finset Arc)
    (v : Arc → Arc) :=
  (J.filter fun j => ¬ μ.totalVariation.real (v j).carrier / 4 ≤
    μ.toJordanDecomposition.posPart.real (v j).carrier).filter fun j =>
      Real.sqrt p.ζ ≤ -μ (v j).carrier

theorem retained_eq {n : ℕ} (d : MeshLink.Data n) :
    Compression.retained p J (d.initial μ) = keep p μ J d.moved := by
  ext j
  simp only [Compression.retained, Compression.compressing, keep, Finset.mem_filter, d.net]
  rfl

theorem keep_sub {v : Arc → Arc} : keep p μ J v ⊆ J :=
  fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

section Partition

variable (m : ShockMesh.Mesh ω.totalVariation bad p.ζ)

/-- Two sheets suffice even if an interval crosses the seam. -/
def points : Finset ℝ :=
  let s := (Finset.range (m.n+1)).image m.cut
  s ∪ s.image (· + 1)

def blocks := ((points m) ×ˢ (points m)).filter Short

theorem mem_points {x : ℝ} : x ∈ points m ↔
    ∃ i ≤ m.n, x = m.cut i ∨ x = m.cut i + 1 := by
  simp only [points, Finset.mem_union, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro (⟨i,hi,rfl⟩ | ⟨_,⟨i,hi,rfl⟩,rfl⟩)
    · exact ⟨i,hi,Or.inl rfl⟩
    · exact ⟨i,hi,Or.inr rfl⟩
  · rintro ⟨i,hi,rfl|rfl⟩
    · exact Or.inl ⟨i,hi,rfl⟩
    · exact Or.inr ⟨_,⟨i,hi,rfl⟩,rfl⟩

theorem points_good {x : ℝ} (hx : x ∈ points m) : proj x ∉ bad := by
  obtain ⟨i,hi,rfl|rfl⟩ := (mem_points m).mp hx
  · exact m.good _ hi
  · rw [show proj (m.cut i + 1) = proj (m.cut i) by simpa using project_add (m.cut i) 1]
    exact m.good _ hi

def cell (i : ℕ) : Piece := (m.cut i, m.cut (i+1))

theorem cut_bounds {i : ℕ} (hi : i ≤ m.n) :
    m.cut 0 ≤ m.cut i ∧ m.cut i ≤ m.cut 0 + 1 := by
  let d : Division m.n := ⟨m.cut,m.period,fun i h => (m.ordered i h).le⟩
  exact ⟨d.mono (Nat.zero_le _) hi,(d.mono hi le_rfl).trans_eq d.period⟩

theorem cell_mem (hi : i ∈ m.I) : cell m i ∈ blocks m := by
  have h := m.mem_I.mp hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨(mem_points m).mpr ⟨i,h.le,.inl rfl⟩,(mem_points m).mpr ⟨i+1,h,.inl rfl⟩⟩,
    (m.ordered i h).le,?_⟩
  exact (cut_bounds m h).2.trans (add_le_add (cut_bounds m h.le).1 le_rfl)

theorem cells_layout : Layout (fun i : m.I => cell m i.val) := by
  refine ⟨fun i => (Finset.mem_filter.mp (cell_mem m i.property)).2, ?_⟩
  intro i j hij z
  have hd := m.disjoint i.property j.property (fun he => hij (Subtype.ext he))
  by_contra! h
  let x := max (m.cut i) (m.cut j + z)
  have hl : m.cut i ≤ x := le_max_left _ _
  have hr : m.cut j + z ≤ x := le_max_right _ _
  have hu : x < m.cut (i.val+1) := max_lt (m.ordered _ (m.mem_I.mp i.property)) h.1
  have hv : x < m.cut (j.val+1) + z :=
    max_lt h.2 (add_lt_add_left (m.ordered _ (m.mem_I.mp j.property)) _)
  exact Set.disjoint_left.mp hd ⟨x,⟨hl,hu⟩,rfl⟩
    ⟨x-z,⟨le_sub_iff_add_le.mpr hr,sub_lt_iff_lt_add.mpr hv⟩,
      by simp⟩

variable {m} {f : ℝ → ℝ}

/-- Mapped terminal cuts form the adjusted division, with all labels kept. -/
def adjusted (m : ShockMesh.Mesh ω.totalVariation bad p.ζ) (hf : Lift f) : Division m.n where
  cut i := f (m.cut i)
  period := by rw [m.period]; simpa using hf.translate (m.cut 0) 1
  ordered i hi := hf.mono (m.ordered i hi).le

theorem cell_read (hf : Lift f) (hi : i ∈ m.I) :
    let P := mapEnds f (cell m i)
    ((adjusted m hf).cell i).length = P.2 - P.1 ∧
    ((adjusted m hf).cell i).carrier = carrier P := by
  intro P
  rw [Arc.length, Arc.carrier, (adjusted m hf).lift_eq (m.mem_I.mp hi)]
  exact ⟨Real.volume_real_Ico_of_le ((adjusted m hf).ordered _ (m.mem_I.mp hi)), rfl⟩

theorem collapsed_cell (hf : Lift f) (hi : i ∈ m.I)
    (he : f (m.cut i) = f (m.cut (i+1))) :
    ((adjusted m hf).cell i).length = 0 ∧ ((adjusted m hf).cell i).carrier = ∅ := by
  rw [(cell_read hf hi).1, (cell_read hf hi).2]
  simp [cell, carrier, mapEnds, he]

variable (v : MoveEndpoints.Movement (Part.variation.mass μ) J avoid p.B p.ζ)

private theorem narrow {j : Arc} (hj : j ∈ J) {a d : ℝ}
    (ha : a ∈ (v.moved j).lift) (hd : d ∈ (v.moved j).lift) : d < a+1 := by
  rcases (show 0 ≤ WaveMass.amount (Part.variation.mass μ) j from
    measureReal_nonneg).eq_or_lt with hz|hp
  · rw [v.removed j hj hz.symm] at ha
    exact ha.elim
  rw [v.lift j hj hp] at ha hd
  exact hd.2.trans_le ((v.width _ hj hp).2.trans (add_le_add ha.1 le_rfl))

/-- The original terminal cuts of a nonempty intervening block. Inverting
the two coordinates separately could drop some collapsed cell labels. -/
theorem lift_middle (hf : Lift f) {j : Arc} (hj : j ∈ J)
    (e : (adjusted m hf).Ends (v.moved j))
    (h : (adjusted m hf).hi e.first < (adjusted m hf).lo e.last) :
    ∃ P ∈ blocks m, (mapEnds f P).2 - (mapEnds f P).1 = e.length ∧
      carrier (mapEnds f P) = e.middle ∧
      proj '' Icc (f P.1) (f P.2) ⊆ (v.moved j).carrier := by
  let a := m.cut (e.first.idx+1)
  let d := m.cut e.last.idx
  let z := e.last.shift - e.first.shift
  have eq : f (d + z) + e.first.shift = (adjusted m hf).lo e.last := by
    rw [hf.translate]
    simp [z,d,Division.lo,adjusted,add_assoc]
  have eq' : f a + e.first.shift = (adjusted m hf).hi e.first := rfl
  have lt := narrow v hj (e.inside (left_mem_Icc.mpr h.le)) (e.inside (right_mem_Icc.mpr h.le))
  have hl : a < d + z := lt_of_not_ge fun hn =>
    h.not_ge (eq.symm.trans_le ((add_le_add (hf.mono hn) le_rfl).trans_eq eq'))
  have hr : d + z < a + 1 := by
    have ht : f (a+1) = f a + 1 := by simpa using hf.translate a 1
    by_contra! hn
    linarith only [hf.mono hn,ht,lt,eq,eq']
  have ha : m.cut 0 ≤ a ∧ a ≤ m.cut 0 + 1 := cut_bounds m e.first.valid
  have hd : m.cut 0 ≤ d ∧ d ≤ m.cut 0 + 1 := cut_bounds m e.last.valid.le
  have hz : z = 0 ∨ z = 1 := by
    have hm : (-1 : ℤ) < z := by exact_mod_cast (by linarith : (-1 : ℝ) < z)
    have hp : z < (2 : ℤ) := by exact_mod_cast (by linarith : (z : ℝ) < 2)
    omega
  refine ⟨(a,d+z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨(mem_points m).mpr ⟨_,e.first.valid,Or.inl rfl⟩,
      (mem_points m).mpr ⟨_,e.last.valid.le,?_⟩⟩,hl.le,hr.le⟩,?_,?_,?_⟩
  · rcases hz with he|he <;> simp [he,d]
  · change f (d+z) - f a = _
    rw [Division.Ends.length, Real.volume_real_Ico_of_le h.le, ← eq, ← eq']
    ring
  · rw [Division.Ends.middle, ← eq, ← eq']
    exact (carrier_add _ _ _).symm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨x + e.first.shift,e.inside ?_,project_add _ _⟩
    rw [← eq, ← eq']
    exact ⟨add_le_add hx.1 le_rfl, add_le_add hx.2 le_rfl⟩


private theorem apart_of_images (hf : Lift f)
    (h : Disjoint (proj '' Icc (f P.1) (f P.2)) (proj '' Icc (f Q.1) (f Q.2)))
    (hp : Short P) (hq : Short Q) : Apart P Q := by
  intro z
  by_contra! hn
  let x := max P.1 (Q.1 + z)
  have hx : x ≤ P.2 := max_le hp.1 hn.1.le
  have hy : x ≤ Q.2 + z := max_le hn.2.le (add_le_add hq.1 le_rfl)
  refine Set.disjoint_left.mp h ⟨f x,⟨hf.mono (le_max_left _ _),hf.mono hx⟩,rfl⟩
    ⟨f (x-z), ⟨hf.mono (le_sub_iff_add_le.mpr (le_max_right _ _)),
      hf.mono (sub_le_iff_le_add.mpr hy)⟩,?_⟩
  rw [← project_add _ z, ← hf.translate, sub_add_cancel]

private theorem apart_flip (h : Apart P Q) : Apart Q P := by
  intro z
  have g := h (-z)
  rw [Int.cast_neg] at g
  rcases g with g|g
  · right
    linarith only [g]
  · left
    linarith only [g]

/-- Empty gaps take a degenerate target at a common boundary, never in
the interior of another strip. This works also if every gap is empty. -/
theorem middles (m : ShockMesh.Mesh ω.totalVariation bad p.ζ) (hf : Lift f)
    {K : Finset Arc} (sub : K ⊆ J) :
    ∃ Y : Arc → Piece, Layout (fun j : K => Y j.val) ∧ ∀ j ∈ K,
      let e := (adjusted m hf).ends (v.moved j)
      Y j ∈ blocks m ∧ (mapEnds f (Y j)).2 - (mapEnds f (Y j)).1 = e.length ∧
        carrier (mapEnds f (Y j)) = e.middle := by
  let d := adjusted m hf
  let E (j : Arc) := d.ends (v.moved j)
  let live (j : Arc) := j ∈ K ∧ d.hi (E j).first < d.lo (E j).last
  choose! Y mem len setEq inside using fun j (h : live j) =>
    lift_middle v hf (sub h.1) (E j) h.2
  have short (j) (h : live j) := (Finset.mem_filter.mp (mem j h)).2
  have sep {j k} (hj : live j) (hk : live k) (ne : j ≠ k) : Apart (Y j) (Y k) :=
    apart_of_images hf ((v.moved_disjoint (sub hj.1) (sub hk.1) ne).mono
      (inside j hj) (inside k hk)) (short _ hj) (short _ hk)
  have anchor : ∃ x ∈ points m, ∀ j, live j → Apart (Y j) (x,x) := by
    by_cases h : ∃ k, live k
    · obtain ⟨k,hk⟩ := h
      refine ⟨(Y k).1,(Finset.mem_product.mp (Finset.mem_filter.mp (mem _ hk)).1).1,?_⟩
      intro j hj z
      by_cases eq : j = k
      · subst j
        rcases lt_or_ge 0 z with hz|hz
        · have h1 : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
          exact .inl ((short _ hk).2.trans (add_le_add le_rfl h1))
        exact .inr (add_le_of_nonpos_right (by exact_mod_cast hz))
      exact (sep hj hk eq z).imp_right (fun h' =>
        (add_le_add (short k hk).1 le_rfl).trans h')
    exact ⟨m.cut 0,(mem_points m).mpr ⟨0,Nat.zero_le _,.inl rfl⟩,
      fun j hj => (h ⟨j,hj⟩).elim⟩
  obtain ⟨x,hx,apart⟩ := anchor
  have zero : (x,x) ∈ blocks m := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hx,hx⟩,le_rfl,le_add_of_nonneg_right zero_le_one⟩
  refine ⟨fun j => if live j then Y j else (x,x), ⟨?_,?_⟩,?_⟩
  · intro j
    dsimp only
    split
    · exact short j.val (by assumption)
    · exact (Finset.mem_filter.mp zero).2
  · intro j k ne
    dsimp only
    split <;> split
    · exact sep (j := j.val) (k := k.val) (by assumption) (by assumption) (fun h => ne (Subtype.ext h))
    · exact apart j.val (by assumption)
    · exact apart_flip (apart k.val (by assumption))
    · exact fun _ => le_total _ _
  · intro j hj
    dsimp only
    by_cases h : live j
    · rw [ite_eq_left h]
      exact ⟨mem j h,len j h,setEq j h⟩
    have hem : Ico (d.hi (E j).first) (d.lo (E j).last) = ∅ :=
      Ico_eq_empty_of_le (le_of_not_gt fun lt => h ⟨hj,lt⟩)
    rw [ite_eq_right h]
    refine ⟨zero,?_,?_⟩
    · change f x - f x = volume.real (Ico (d.hi (E j).first) (d.lo (E j).last))
      simp [hem]
    · change proj '' Ico (f x) (f x) = proj '' Ico (d.hi (E j).first) (d.lo (E j).last)
      simp [hem]

end Partition

/-! A simultaneous finite selection allowing overlapping test intervals.
Use Proposition 3.5 separately on each interval with the very same mesh
and translation. The estimates on each interval then use Selection. -/

open BackEvolution (Cut)

def one (q : Cut) (P : Piece) : FiniteStrips.Choice Unit :=
  ⟨q.mesh,q.shift,fun _ => mapEnds q.f P⟩

variable {F : Finset Piece}

structure Joint (X : Model) (F : Finset Piece) (M : ℕ) (η : ℝ) where
  cut : ℕ → Cut
  input : ∀ i < M, FiniteStrips.Inputs X i
  order : ∀ i ≤ M, Lift (cut i).f
  cert : ∀ P ∈ F, Selection X M η (fun _ : Unit => P) (fun i => one (cut i) P)

private def Ready (X : Model) (F : Finset Piece) (i : ℕ) (q : Cut) :=
  Lift q.f ∧ ∀ P ∈ F, FiniteStrips.Ready X i (one q P)

private theorem next_cut (h : FiniteStrips.Inputs X i) (hη : 0 < η)
    (r : Cut) (hr : Ready X F (i+1) r) :
    ∃ q, Ready X F i q ∧ ∀ P ∈ F, FiniteStrips.Step X η i (one q P) (one r P) := by
  have tests (j : F) : ∀ᶠ e in 𝓝[X.mesh i] 0,
      FiniteStrips.Fine X η i (one r j.val).cut e := by
    obtain ⟨e,he,fine⟩ := h.refine hη (hr.2 _ j.property)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_le_nhds (h.pos e he)).filter_mono nhdsWithin_le_nhds] with t ht hte
    exact fine t ht hte
  obtain ⟨e,he,test⟩ := FiniteStrips.simultaneous_refinement h.pos h.small h.localRun tests
  let u := X.run i e
  have loc : FiniteStrips.Local X i e u := (test e he le_rfl).1
  let y (j : F) := u.slice (mapEnds r.f j.val) (X.T i)
  have hw : 0 < 4 * X.W := mul_pos (by norm_num) X.W_pos
  obtain ⟨s,⟨hs,hs'⟩,good⟩ := FiniteStrips.simultaneous_shift y
    (lt_min hη (div_pos hη hw)) h.good loc.countable loc.gap
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs'
  let q : Cut := ⟨e,s,fun a => u.curve (X.T i) (r.f a) + s⟩
  refine ⟨q, ⟨(FiniteStrips.shift_lift s).comp ((loc.order (X.T i)).comp hr.1), ?_⟩, ?_⟩
  · intro P hP
    have g := good ⟨P,hP⟩
    exact ⟨(((hr.2 P hP).layout.map (loc.order (X.T i))).map (FiniteStrips.shift_lift s)),
      fun _ => ⟨g.2.1.1,g.2.2.1⟩⟩
  · intro P hP
    have g := good ⟨P,hP⟩
    refine ⟨he,fun t ht hte => (test t ht hte).2 ⟨P,hP⟩,⟨hs,hs₁⟩,?_,
      fun _ => rfl,fun _ => g.1,fun _ => ⟨g.2.1.2,g.2.2.2⟩⟩
    change 2 * X.W * s ≤ η / 2
    linarith only [(lt_div_iff₀ hw).mp hs₂]

theorem joint (inputs : ∀ i < M, FiniteStrips.Inputs X i) (hη : 0 < η)
    (ok : ∀ P ∈ F, Short P ∧ Ends (X.good M) P) : Nonempty (Joint X F M η) := by
  let r : Cut := ⟨0,0,id⟩
  have last : Ready X F M r := by
    refine ⟨⟨monotone_id, fun _ _ => rfl⟩,fun P hP => ⟨⟨fun _ => (ok P hP).1,?_⟩,
      fun _ => (ok P hP).2⟩⟩
    exact fun _ _ ne => (ne (Subsingleton.elim _ _)).elim
  obtain ⟨t,ht,ready,step⟩ := FiniteStrips.backwards (M := M) (P := Ready X F)
    (L := fun i q r => ∀ P ∈ F, FiniteStrips.Step X η i (one q P) (one r P))
    (fun i hi => next_cut (inputs i hi) hη) (fun _ => r) last
  refine ⟨⟨t,inputs,fun i hi => (ready i hi).1,fun P hP =>
    ⟨inputs,hη,?_,fun i hi => (ready i hi).2 P hP,fun i hi => step i hi P hP⟩⟩⟩
  rw [ht _ le_rfl]
  rfl


/-- The part of a short run which varies with the layout. All entries
refer to this run's own initial and terminal traces. -/
structure Columns {ι : Type} (u : Dense.Run ι) (s : LongBudget.Sample u.ε)
    (R : FiniteStrips.Run) (a d : ℝ) (L : Finset α) (q : α → Piece) where
  labels : LongBudget.Labels u L
  first : ∀ f, LongBudget.Initial (s.packets f) L (fun j => R.slice (q j) a)
  final : Bool → LongBudget.Terminal u L q
  peak : ∀ j ∈ L, labels.width j = sSup (R.D (q j) '' Icc a d)
  source : ∀ j ∈ L, R.source (q j) = labels.src j
  initial : ∀ j ∈ L, (R.waves (q j) a).V = ∑ f, (first f).strength j
  terminal : ∀ j ∈ L, (R.waves (q j) d).V = ∑ f, (final f).strength j

/-- No physical label is tested in an empty layout. A value for the
ambient tag function suffices and the common time chain stays intact. -/
def Columns.empty {ι : Type} {u : Dense.Run ι} {s : LongBudget.Sample u.ε}
    {R : FiniteStrips.Run} {a d : ℝ} {q : α → Piece} (tag : ι) :
    Columns u s R a d ∅ q where
  labels := ⟨fun _ => tag,by simpa using u.empty,by simp⟩
  first f := ⟨fun _ _ => 0,fun x _ => ⟨(s.packets f).fan x,by simp⟩,by simp⟩
  final _ := {
    fronts := []
    clear := by simp
    tag := fun _ => tag
    separate := by
      intro t ht
      rw [Finset.subset_empty.mp ht, Finset.image_empty]
      exact u.empty
    ends := fun _ => LongBudget.interiorArc (0,0)
    same := by simp
    size := by simp
    trace := by simp }
  peak := by simp
  source := by simp
  initial := by simp
  terminal := by simp

/-- A single short trajectory read before deciding which disjoint
subfamilies to use. There is just one sample and one dense budget. -/
structure Reading (w : Window) (c : Constants) (X : Model) (i : ℕ) (ε : ℝ) where
  ι : Type
  ℓ : Type
  u : Dense.Run ι
  windows : LongBudget.Windows ℓ u
  sample : LongBudget.Sample u.ε
  sections : ∀ I, u.Eligible I → Nonempty (LongBudget.Sections u sample (u.initial I))
  scale : LongBudget.Scale u c w.κ
  threshold : u.B = w.B
  same : sample.exact.waves = w.W (X.T i)
  mesh : u.ε ≤ ε
  weight₀ : ∀ x, 1 ≤ (X.run i ε).weight (X.T i) x
  weight₁ : ∀ x, 1 ≤ (X.run i ε).weight (X.T (i+1)) x
  regular : ∀ I, Sound.eligible X i I →
    Sound.RegularStrip (X.run i ε) I (X.T i) (X.T (i+1))
  read : ∀ {β : Type} (K : Finset β), K.Nonempty → ∀ q : β → Piece,
    Layout (fun j : K => q j.val) → (∀ j ∈ K, Sound.eligible X i (q j)) →
    Nonempty (Columns u sample (X.run i ε) (X.T i) (X.T (i+1)) K q)

namespace Reading

variable {ε : ℝ} (r : Reading w c X i ε)

def loss := (r.sample.coeff * r.sample.control.size + 4) * r.u.ε

/-- Only the starting row needs the signed identification. Its component
is selected explicitly since equality of variations would lose the sign. -/
structure Initial (r : Reading w c X i ε) (μ : SignedMeasure Circle) where
  side : Bool
  exact : LongBudget.wave r.sample.exact side = μ
  data : ∀ P, Short P → Ends (· ∉ (X.run i ε).sample) P →
    ((X.run i ε).data P).net = LongBudget.wave r.sample.sampled side (carrier P)

variable {r}

/-- For a right-continuous reading, avoidance of sampling nodes is
enough. The sampled measure's support comes from the local comparison. -/
def Initial.of_arc (side : Bool) (eq : LongBudget.wave r.sample.exact side = μ)
    (nodes : ∀ x, proj x ∈ r.sample.mesh.nodes → x ∈ (X.run i ε).sample)
    (net : ∀ P, Short P → Ends (· ∉ (X.run i ε).sample) P →
      ((X.run i ε).data P).net =
        LongBudget.wave r.sample.sampled side (Acoustic.arc P.1 P.2)) : r.Initial μ where
  side := side
  exact := eq
  data P hP hp := by
    have zero (x : ℝ) (hx : x ∉ (X.run i ε).sample) :
        (LongBudget.wave r.sample.sampled side).totalVariation {proj x} = 0 :=
      measure_mono_null (singleton_subset_iff.mpr (fun hn => hx (nodes x hn)))
        (r.sample.comparison side).supported
    exact (net P hP hp).trans (arc_eq_carrier hP ⟨zero _ hp.1,zero _ hp.2⟩)

def Initial.signed (h : r.Initial μ) := LongBudget.wave r.sample.sampled h.side

def Initial.sample (h : r.Initial μ) {n : ℕ} {d : MeshLink.Data n}
    (eq : d.sample = h.signed) (fine : r.loss ≤ min b.e p.ζ)
    (size : μ.totalVariation.real univ + r.loss ≤ V) : MeshLink.Sample d μ b V where
  grid := r.sample.mesh
  W := r.sample.control
  C := r.sample.coeff
  ε := r.u.ε
  bound := by rw [← h.exact, eq]; exact r.sample.comparison h.side
  coeff := r.sample.positive
  nonneg := r.u.he.le
  cap := by
    refine le_trans (add_le_add le_rfl ?_) size
    unfold loss
    linarith only [r.u.he]
  fine := fine

end Reading

/-- Common clock, numerical conditions and the input for the single-run
selection. The rate allows for the different scales of H1 and Lemma 4.5. -/
structure Control (w : Window) (b : MeshLink.Parameters p) (c : Constants)
    (X : Model) (M : ℕ) where
  first : X.T 0 = w.t
  duration : X.T M - X.T 0 = b.a
  domain : Icc (X.T 0) (X.T M) ⊆ w.domain
  ordinary : ∀ i < M, LongBudget.Ordinary w.W w.B w.domain (X.T i)
  count : 5 * (M : ℝ) ≤ c.M
  simple : X.simple₀
  sound : X.A = w.A
  bound : w.A ^ 2 ≤ 1
  lower : 0 < X.c
  rate : ℝ
  nonneg : 0 ≤ rate
  crossing : X.ρ * X.κ ≤ rate * w.κ
  small : M * w.κ ≤ Runs.threshold rate X.c X.C
  width : 2 * (1 + X.C)^2 ≤ b.H
  decay : (4 / X.c + 3) * (1 + X.C) ≤ b.H
  weight : X.W ≤ b.H

theorem runScale_le (w : Window) (hk : 0 ≤ w.k) (hr : 0 ≤ X.ρ)
    (eq : X.κ = Sound.runScale w.a w.k) : X.ρ * X.κ ≤ 5 * X.ρ * w.κ := by
  rw [eq,mul_comm (5:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hr
  unfold Sound.runScale Window.κ
  linarith only [hk]

namespace Joint

variable {n : ℕ} (d : Joint X F (n+1) η)

def run (i : ℕ) := X.run i (d.cut i).mesh
def target (i : ℕ) (P : Piece) := mapEnds (d.cut (i+1)).f P
def start (P : Piece) := mapEnds (d.cut 0).f P

def runs (P : Piece) : Runs where
  M := n+1
  pos := Nat.succ_pos _
  T := X.T
  step i hi := (d.input i hi).time
  D i := (d.run i).D (d.target i P)
  n i t := ((d.run i).waves (d.target i P) t).net
  θ i := (d.run i).theta (d.target i P)
  Vw i t := ((d.run i).waves (d.target i P) t).mass .w
  V₀ i := ((d.run i).waves (d.target i P) (X.T i)).V
  V₁ i := ((d.run i).waves (d.target i P) (X.T (i+1))).V
  S i := (d.run i).source (d.target i P)

theorem eligible (hP : P ∈ F) (hi : i < n+1) : Sound.eligible X i (d.target i P) :=
  ⟨((d.cert P hP).ready _ hi).layout.short (),((d.cert P hP).ready _ hi).good ()⟩

theorem terminal (hP : P ∈ F) : d.target n P = P :=
  congrFun (d.cert P hP).last ()

abbrev Rows (w : Window) (c : Constants) :=
  ∀ i : Fin (n+1), Reading w c X i (d.cut i).mesh

variable (h : Control w b c X (n+1)) (r : d.Rows w c)
  (fine : b.H * (((n+1 : ℕ) : ℝ) * η) ≤ b.e)

include r in
theorem regular (hP : P ∈ F) (hi : i < n+1) :
    Sound.RegularStrip (d.run i) (d.target i P) (X.T i) (X.T (i+1)) :=
  (r ⟨i,hi⟩).regular _ (d.eligible hP hi)

include r in
theorem peak_nonneg (hP : P ∈ F) (hi : i < n+1) : 0 ≤ (d.runs P).peak i := by
  have g := d.regular r hP hi
  exact (g.width _ ((d.runs P).start hi)).trans (le_csSup
    (isCompact_Icc.image_of_continuousOn g.continuous).bddAbove
    (mem_image_of_mem _ ((d.runs P).start hi)))

include h r in
theorem estimates (hP : P ∈ F) :
    (d.runs P).Estimates w.A w.κ h.rate η X.c X.C := by
  have cert := d.cert P hP
  refine ⟨h.bound, ?_, h.nonneg, cert.tolerance.le, h.lower, ?_,
    fun i hi => (cert.bounds hi ()).charges, fun i hi => (d.regular r hP hi).width,
    fun i hi => (d.regular r hP hi).continuous, fun i hi => (cert.bounds hi ()).theta,
    fun i hi => (d.regular r hP hi).flux, fun i hi => (d.regular r hP hi).variation,
    ?_, ?_⟩
  · rw [← (r 0).scale.kappa]
    exact (r 0).u.hk
  · intro i hi
    have g := (cert.step i hi).fine.run
    have ok := d.eligible hP hi
    obtain ⟨_,a,z⟩ := g.cost _ ok.1 ok.2
    exact ⟨a,z,le_add_of_nonneg_right (d.regular r hP hi).opposite⟩
  · intro i hi x y hx hxy hy
    rw [← h.sound]
    exact ((cert.bounds hi ()).change x y hx hxy hy).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right h.crossing (d.peak_nonneg r hP hi)) le_rfl)
        le_rfl) X.C_nonneg)
  · intro i hi
    rw [← h.sound]
    have g := cert.restart hi ()
    exact ⟨g.2.1,g.1⟩

def evolution (hP : P ∈ F) : Evolution w b (d.runs P) where
  rate := h.rate
  η := η
  lo := X.c
  C := X.C
  estimate := d.estimates h r hP
  compat := ⟨h.duration,h.small,h.width,h.decay,fine⟩


private theorem length_le {I : Piece} {g : ℝ → ℝ} (ho : I.1 ≤ I.2)
    (hi : IntervalIntegrable g volume I.1 I.2) (hg : ∀ x, 1 ≤ g x) :
    I.2 - I.1 ≤ FiniteStrips.width g I := by
  calc
    _ = ∫ _ in I.1..I.2, (1:ℝ) := by simp
    _ ≤ _ := intervalIntegral.integral_mono_on ho intervalIntegrable_const hi (fun x _ => hg x)

private theorem width_le {I : Piece} {g : ℝ → ℝ} {H : ℝ} (ho : I.1 ≤ I.2)
    (hi : IntervalIntegrable g volume I.1 I.2) (hg : ∀ x, g x ≤ H) :
    FiniteStrips.width g I ≤ H * (I.2 - I.1) := by
  calc
    _ ≤ ∫ _ in I.1..I.2, H :=
      intervalIntegral.integral_mono_on ho hi intervalIntegrable_const (fun x _ => hg x)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

include h r in
/-- XP with no additive width error. The initial adjustment is one
translation on all endpoints, including coincident ones. -/
theorem xp (hP : P ∈ F) :
    let D := (d.runs P).D 0 (X.T 0)
    let l := (d.start P).2 - (d.start P).1
    l ≤ D ∧ D ≤ b.H * l := by
  have step := (d.cert P hP).step 0 (Nat.succ_pos _)
  have loc := step.fine.run
  have ho := ((d.cert P hP).slices (Nat.succ_pos _) (X.T 0)).short ()
  let y := (d.run 0).slice (d.target 0 P) (X.T 0)
  have eq : d.start P = FiniteStrips.shift (d.cut 0).shift y := step.cut ()
  have len : (d.start P).2 - (d.start P).1 = y.2 - y.1 := by
    rw [eq]
    simp [FiniteStrips.shift,mapEnds]
  dsimp only
  rw [len]
  exact ⟨length_le ho.1 (loc.integrable _ _) (r 0).weight₀,
    width_le ho.1 (loc.integrable _ _) (fun x =>
      (le_abs_self _).trans ((loc.bounded x).trans h.weight))⟩

include h fine in
/-- The two possible boundary defects at the adjusted start. The local
sample is already on the adjusted side of the cut. -/
theorem initial_net (init : (r 0).Initial μ) (hP : P ∈ F) :
    |(d.runs P).n 0 (X.T 0) - init.signed (carrier (d.start P))| ≤ b.e := by
  have cert := d.cert P hP
  have step := cert.step 0 (Nat.succ_pos _)
  have loc := step.fine.run
  have reg : X.regular 0 := Or.inr h.simple
  have defect (x) : (d.run 0).defect x ≤ X.C * (d.cut 0).mesh := by
    have hd := loc.positive reg x
    rw [(d.input 0 (Nat.succ_pos _)).atomless reg,zero_add] at hd
    exact hd
  have ready := cert.ready _ (Nat.succ_pos _)
  have bd := loc.boundary reg _ (ready.layout.short ()) (ready.good ()) _ step.small.1
    (step.clear ())
  rw [← step.cut ()] at bd
  have hx := bd.net
  change |(d.runs P).n 0 (X.T 0) - ((d.run 0).data (d.start P)).net| ≤ _ at hx
  have eq : ((d.run 0).data (d.start P)).net = init.signed (carrier (d.start P)) :=
    init.data _ ((cert.ready 0 (Nat.zero_le _)).layout.short ()) (step.avoid ())
  rw [eq] at hx
  let ev := d.evolution h r fine hP
  have he : η ≤ b.e := (ev.compat.mesh ev.estimate).1.trans (ev.compat.mesh ev.estimate).2
  refine hx.trans ((add_le_add (defect _) (defect _)).trans ?_)
  have g : 3 * (X.C * (d.cut 0).mesh) ≤ η/2 := step.fine.error
  linarith only [g,he,cert.tolerance]

theorem left (init : (r 0).Initial μ) (hP : P ∈ F) :
    (d.evolution h r fine hP).Start ((d.start P).2 - (d.start P).1)
      (init.signed (carrier (d.start P))) :=
  ⟨(d.xp h r hP).2.trans (le_add_of_nonneg_right b.nonneg),d.initial_net h r fine init hP⟩

theorem right (init : (r 0).Initial μ) (hP : P ∈ F) :
    (d.evolution h r fine hP).Ends ((d.start P).2 - (d.start P).1)
      (init.signed (carrier (d.start P))) (P.2 - P.1) (X.exact (n+1) P).net := by
  have cert := d.cert P hP
  have step := cert.step n (Nat.lt_succ_self _)
  have ht := d.terminal hP
  refine ⟨?_,d.initial_net h r fine init hP,?_,?_⟩
  · have hd := (d.regular r hP (Nat.succ_pos _)).width _ ((d.runs P).start (Nat.succ_pos _))
    exact (d.xp h r hP).1.trans ((le_mul_of_one_le_left hd b.one).trans
      (le_add_of_nonneg_right b.nonneg))
  · change |((d.run n).waves (d.target n P) (X.T (n+1))).net - _| ≤
      X.C * w.A^2 * ((d.run n).waves (d.target n P) (X.T (n+1))).V + η
    rw [ht, ← h.sound]
    exact cert.terminal (i := n) rfl ()
  · have hf : (d.run n).slice (d.target n P) (X.T (n+1)) = P :=
      (cert.finish (Nat.lt_succ_self _) ()).trans ht
    change FiniteStrips.width ((d.run n).weight (X.T (n+1)))
      ((d.run n).slice (d.target n P) (X.T (n+1))) ≤ _
    rw [hf,← ht]
    exact (width_le (d.eligible hP (Nat.lt_succ_self _)).1.1 (step.fine.finish ()).approx
      (fun x => (step.fine.run.bounded_end x).trans h.weight)).trans
        (le_add_of_nonneg_right b.nonneg)


variable {q : α → Piece} (ok : ∀ j ∈ L, q j ∈ F)
  (layout : Layout (fun j : L => q j.val))

abbrev Column (L : Finset α) (q : α → Piece) (i : Fin (n+1)) :=
  Columns (r i).u (r i).sample (d.run i) (X.T i) (X.T (i.val+1)) L
    (fun j => d.target i (q j))

include layout ok in
theorem columns (ne : F.Nonempty) (i : Fin (n+1)) : Nonempty (d.Column r L q i) := by
  by_cases hl : L.Nonempty
  · exact (r i).read L hl _ (layout.map (d.order _ i.isLt))
      (fun j hj => d.eligible (ok j hj) i.isLt)
  · obtain ⟨P,hP⟩ := ne
    have g := d.eligible hP i.isLt
    obtain ⟨a⟩ := (r i).read ({()} : Finset Unit) (Finset.singleton_nonempty _)
      (fun _ => d.target i P)
      ⟨fun _ => g.1,fun _ _ hne => (hne (Subsingleton.elim _ _)).elim⟩ (fun _ _ => g)
    rw [Finset.not_nonempty_iff_eq_empty.mp hl]
    exact ⟨Columns.empty (a.labels.tag ())⟩

include ok in
theorem width (i : Fin (n+1)) (a : d.Column r L q i) {j : α} (hj : j ∈ L)
    (t : ℝ) (ht : t ∈ (d.runs (q j)).cell i) :
    (d.run i).D (d.target i (q j)) t ≤ a.labels.width j := by
  rw [a.peak j hj]
  exact le_csSup (isCompact_Icc.image_of_continuousOn
    (d.regular r (ok j hj) i.isLt).continuous).bddAbove (mem_image_of_mem _ ht)

def shortRun (ok : ∀ j ∈ L, q j ∈ F) (layout : Layout (fun j : L => q j.val))
    (i : Fin (n+1)) (a : d.Column r L q i) : LongBudget.Run.{0,0,0} L where
  ι := (r i).ι
  ℓ := (r i).ℓ
  u := (r i).u
  windows := (r i).windows
  sample := (r i).sample
  sections := (r i).sections
  labels := a.labels
  start j := (d.run i).slice (d.target i (q j)) (X.T i)
  finish j := d.target i (q j)
  apart₀ := by
    intro j hj k hk ne
    have loc := ((d.cert _ (ok j hj)).step _ i.isLt).fine.run
    exact ((layout.map (d.order _ i.isLt)).map (loc.order (X.T i))).apart
      (show (⟨j,hj⟩ : L) ≠ ⟨k,hk⟩ from fun e => ne (congrArg Subtype.val e))
  apart₁ := by
    intro j hj k hk ne
    exact (layout.map (d.order _ i.isLt)).apart
      (show (⟨j,hj⟩ : L) ≠ ⟨k,hk⟩ from fun e => ne (congrArg Subtype.val e))
  width₀ := by
    intro j hj
    have cert := d.cert _ (ok j hj)
    have hs : Short ((d.run i).slice (d.target i (q j)) (X.T i)) :=
      (cert.slices i.isLt (X.T i)).short ()
    have loc := (cert.step _ i.isLt).fine.run
    rw [LongBudget.arc_length, LongBudget.right_eq hs]
    exact (length_le hs.1 (loc.integrable _ _) (r i).weight₀).trans
      (d.width r ok i a hj _ ((d.runs (q j)).start i.isLt))
  width₁ := by
    intro j hj
    have cert := d.cert _ (ok j hj)
    have hs := (d.eligible (ok j hj) i.isLt).1
    have hw := d.width r ok i a hj (X.T (i.val+1)) ((d.runs (q j)).finish i.isLt)
    have he : (d.run i).slice (d.target i (q j)) (X.T (i.val+1)) = d.target i (q j) :=
      cert.finish i.isLt ()
    rw [FiniteStrips.Run.D,he] at hw
    rw [LongBudget.arc_length, LongBudget.right_eq hs]
    exact (length_le hs.1 ((cert.step _ i.isLt).fine.finish ()).approx (r i).weight₁).trans hw
  first := a.first
  final := a.final

def chain (ok : ∀ j ∈ L, q j ∈ F) (layout : Layout (fun j : L => q j.val))
    (a : ∀ i, d.Column r L q i) :
    LongBudget.Chain.{0,0,0} L (fun j => d.runs (q j)) (n+1) where
  run i := d.shortRun r ok layout i (a i)
  length _ _ := rfl
  continuous j hj _ hi := (d.regular r (ok j hj) hi).continuous
  read i := ⟨fun j hj => ((a i).peak j hj).le, (a i).source, (a i).initial, (a i).terminal⟩

include h d in
theorem times (i : Fin (n+1)) : X.T i ∈ w.domain ∩ Ioo (w.t-1) (w.t+1) := by
  let R := d.runs (0,0)
  have lo : X.T 0 ≤ X.T i := R.mono (Nat.zero_le _) i.isLt.le
  have hi : X.T i < X.T (n+1) :=
    ((d.input _ i.isLt).time).trans_le (R.mono i.isLt le_rfl)
  exact ⟨h.domain ⟨lo,hi.le⟩,by linarith only [lo,h.first],
    by linarith only [hi,h.first,h.duration,b.short]⟩

/-- The layout-specific data are chosen only here. Both calls use the
same clock, short trajectories, sampling meshes and restart costs. -/
def family (h : Control w b c X (n+1)) (ne : F.Nonempty)
    (ok : ∀ j ∈ L, q j ∈ F) (layout : Layout (fun j : L => q j.val))
    (acc : LongBudget.Accuracy c L w.κ p.ζ)
    (mesh : ∀ i, Real.sqrt (r i).u.ε ≤ acc.cut) (cost : ∀ i, (r i).sample.cost ≤ acc.e) :
    Family w c L p.ζ where
  R j := d.runs (q j)
  N := n+1
  chain := d.chain r ok layout (fun i => (d.columns r ok layout ne i).some)
  count := h.count
  scale i := (r i).scale
  acc := acc
  mesh := mesh
  cost := cost
  start i := X.T i
  times := d.times h
  matchTime _ _ _ := rfl
  ordinary i := h.ordinary _ i.isLt
  same i := (r i).same
  threshold i := (r i).threshold

end Joint

variable {n : ℕ} {m : ShockMesh.Mesh ω.totalVariation bad p.ζ}

theorem blocks_nonempty (m : ShockMesh.Mesh ω.totalVariation bad p.ζ) : (blocks m).Nonempty := by
  have h : 0 < m.n := by
    by_contra! hn
    have e := m.period
    rw [Nat.eq_zero_of_le_zero hn] at e
    linarith only [e]
  exact ⟨_,cell_mem m (m.mem_I.mpr h)⟩

/-- Both arrays are computed from trajectories. No trace, source, width
or signed net is chosen independently of the selected meshes. -/
def data (v : MoveEndpoints.Movement (Part.variation.mass μ) J avoid p.B p.ζ)
    (d : Joint X (blocks m) (n+1) η) (w : Window) (ν : SignedMeasure Circle)
    (Y : Arc → Piece) : MeshLink.Data m.n where
  moved := v.moved
  div := adjusted m (d.order 0 (Nat.zero_le _))
  sample := ν
  Y j := MeshLink.Trace.ofRuns (d.runs (Y j)) w.A
  X i := MeshLink.Trace.ofRuns (d.runs (cell m i)) w.A

/-- A fixed selection suffices. The two accuracies can be chosen before
pulling back even the first cut. The only terminal readings are on cells. -/
theorem of_rows (v : MoveEndpoints.Movement (Part.variation.mass μ) J avoid p.B p.ζ)
    (m : ShockMesh.Mesh ω.totalVariation bad p.ζ) (d : Joint X (blocks m) (n+1) η)
    (h : Control w b c X (n+1)) (r : d.Rows w c) (init : (r 0).Initial μ)
    (terminal : ∀ i ∈ m.I, (X.exact (n+1) (cell m i)).net = ω (m.cell i))
    (fine : b.H * (((n+1 : ℕ) : ℝ) * η) ≤ b.e)
    (size : μ.totalVariation.real univ + (r 0).loss ≤ V)
    (loss : (r 0).loss ≤ min b.e p.ζ)
    (mid : LongBudget.Accuracy c (keep p μ J v.moved) w.κ p.ζ)
    (cells : LongBudget.Accuracy c m.I w.κ p.ζ)
    (mesh : ∀ i, Real.sqrt (r i).u.ε ≤ min mid.cut cells.cut)
    (cost : ∀ i, (r i).sample.cost ≤ min mid.e cells.e) :
    ∃ z : MeshLink.Data m.n, z.moved = v.moved ∧ Nonempty (MeshLink.Sample z μ b V) ∧
      Nonempty (LongWindow.Forward w m z μ J b c) := by
  have hf := d.order 0 (Nat.zero_le _)
  obtain ⟨Y,hy,ends⟩ := middles v m hf (K := keep p μ J v.moved) keep_sub
  let z := data v d w init.signed Y
  let K := Compression.retained p J (z.initial μ)
  have eq : K = keep p μ J v.moved := retained_eq z
  have ok (j : Arc) (hj : j ∈ K) := ends j (eq ▸ hj)
  have lay : Layout (fun j : K => Y j.val) := by rw [eq]; exact hy
  let a : LongBudget.Accuracy c K w.κ p.ζ :=
    ⟨mid.cut,mid.e,mid.mesh,mid.restart,by rw [eq]; exact mid.fine⟩
  let y := d.family r h (blocks_nonempty m) (fun j hj => (ok j hj).1) lay a
    (fun i => (le_min_iff.mp (mesh i)).1) (fun i => (le_min_iff.mp (cost i)).1)
  let x := d.family r h (blocks_nonempty m) (fun _ hi => cell_mem m hi) (cells_layout m)
    cells (fun i => (le_min_iff.mp (mesh i)).2) (fun i => (le_min_iff.mp (cost i)).2)
  refine ⟨z,rfl,⟨init.sample rfl loss size⟩,
    ⟨y,x,fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩⟩
  · intro j hj
    obtain ⟨mem,len,car⟩ := ok j hj
    refine ⟨d.evolution h r fine mem,?_⟩
    have hl : (d.start (Y j)).2 - (d.start (Y j)).1 = (z.ends j).length := len
    have hc : carrier (d.start (Y j)) = (z.ends j).middle := car
    rw [← hl,← hc]
    exact d.left h r fine init mem
  · intro i hi
    have mem := cell_mem m hi
    refine ⟨d.evolution h r fine mem,?_⟩
    have hl : (z.div.cell i).length = (d.start (cell m i)).2 - (d.start (cell m i)).1 :=
      (cell_read hf hi).1
    have hc : (z.div.cell i).carrier = carrier (d.start (cell m i)) := (cell_read hf hi).2
    rw [hl,hc,m.length_eq hi,← terminal i hi]
    exact d.right h r fine init mem


/-- Arbitrarily fine local readings along the given short-run meshes.
Only row zero is compared with the signed measure in the question. -/
def Readable (w : Window) (c : Constants) (X : Model) (μ : SignedMeasure Circle)
    (i : ℕ) : Prop :=
  ∀ δ > (0:ℝ), ∀ᶠ e in 𝓝[X.mesh i] 0, FiniteStrips.Local X i e (X.run i e) →
    ∃ r : Reading w c X i e, r.sample.cost ≤ δ ∧
      (i = 0 → Nonempty (r.Initial μ) ∧ r.loss ≤ δ)

/-- A bound on one sampling coefficient at a fixed start gives both
error tests. The coefficient may vary between starts. -/
theorem Readable.of_bound {K : ℝ} (hk : 0 ≤ K)
    (read : ∀ᶠ e in 𝓝[X.mesh i] 0, FiniteStrips.Local X i e (X.run i e) →
      ∃ r : Reading w c X i e, r.sample.coeff * r.sample.control.size ≤ K ∧
        (i = 0 → Nonempty (r.Initial μ))) :
    Readable w c X μ i := by
  let f (a : WaveMass) := 3 * (K + 4) * (a.size + K)^2
  let W := w.W (X.T i)
  let D := max (K + 4) (f W.w + f W.z)
  have hd : 0 < D := lt_of_lt_of_le (by positivity : 0 < K + 4) (le_max_left _ _)
  intro δ hδ
  filter_upwards [read,(eventually_le_nhds (div_pos hδ hd)).filter_mono
    nhdsWithin_le_nhds] with e get he
  intro loc
  obtain ⟨r,hK,ini⟩ := get loc
  have small {x : ℝ} (hx : x ≤ D) : x * r.u.ε ≤ δ :=
    (mul_le_mul_of_nonneg_right hx r.u.he.le).trans
      ((le_div_iff₀' hd).mp (r.mesh.trans he))
  have cmp (a : WaveMass) :
      ShortLink.restartCoeff r.sample.control r.sample.coeff a ≤ f a := by
    have hw : 0 ≤ a.size := measureReal_nonneg
    have ht : 0 ≤ r.sample.control.size := measureReal_nonneg
    have hc := r.sample.positive
    unfold ShortLink.restartCoeff f
    gcongr
  refine ⟨r,small ?_,fun hi => ⟨ini hi,small
    ((add_le_add hK le_rfl).trans (le_max_left _ _))⟩⟩
  rw [ShortLink.Sounds.restartCoeff,r.same]
  exact (add_le_add (cmp W.w) (cmp W.z)).trans (le_max_right _ _)

/-- Uniform upper cutoff on a given sequence. This lets us pass local
tests even though each mesh is chosen after all the later cuts. -/
private theorem below {s : Set ℝ} {P : ℝ → Prop} (h : ∀ᶠ e in 𝓝[s] 0, P e) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ e ∈ s, e ∈ Ioc 0 a → P e := by
  obtain ⟨a,ha,mem⟩ := Metric.mem_nhdsWithin_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT ha] with b hb
  intro e he he'
  apply mem
  refine ⟨?_,he⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he'.1]
  exact he'.2.trans_lt hb.2

/-- Projection of the exceptional real endpoints costs one circle null
set, with no periodicity assumption on the predicate of good points. -/
theorem null_projection {g : ℝ → Prop} (h : ∀ᵐ x : ℝ, g x) :
    volume (proj '' {x | ¬ g x}) = 0 := by
  have each (k : ℤ) : ∀ᵐ z : Circle, g (AddCircle.equivIoc 1 (k : ℝ) z) := by
    have eq := (measurePreserving_subtypeVal measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc 1 (a := (k : ℝ)))
    exact eq.quasiMeasurePreserving.ae (ae_restrict_of_ae h)
  let B := proj '' {x | ¬ g x}
  change volume B = 0
  suffices ∀ᵐ z : Circle, z ∉ B by simpa [ae_iff] using this
  filter_upwards [ae_all_iff.mpr each] with z hz
  rintro ⟨x,hx,rfl⟩
  have hm : x ∈ Ioc ((⌈x⌉ - 1 : ℤ) : ℝ) (((⌈x⌉ - 1 : ℤ) : ℝ) + 1) := by
    push_cast
    exact ⟨sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one x), by simpa using Int.le_ceil x⟩
  have hc := hz (⌈x⌉ - 1)
  unfold proj at hc
  rw [AddCircle.equivIoc_coe_of_mem hm] at hc
  exact hx hc

/-- The choices at a fixed pair of times are independent of the moved
test intervals. In particular the adjusted division need not be supplied.
No endpoint avoidance at the initial test arcs is needed for Sample. -/
theorem available (h : Control w b c X (n+1)) (he : 0 < b.e)
    (hv : μ.totalVariation.real univ < V)
    (inputs : ∀ i < n+1, FiniteStrips.Inputs X i)
    (good : ∀ᵐ x : ℝ, X.good (n+1) x)
    (terminal : ∀ I : Piece, I.1 < I.2 → Short I → Ends (X.good (n+1)) I →
      Ends (fun x => ω.totalVariation {proj x} = 0) I →
      (X.exact (n+1) I).net = ω (carrier I))
    (read : ∀ i < n+1, Readable w c X μ i) :
    LongWindow.Available w μ ω J b c V := by
  let bad := proj '' {x | ¬ X.good (n+1) x}
  refine ⟨∅,bad,countable_empty, null_projection good,?_⟩
  intro v m
  have hg {x : ℝ} (hx : x ∈ points m) : X.good (n+1) x :=
    not_not.mp fun hn => points_good m hx ⟨x,hn,rfl⟩
  have ready (P) (hp : P ∈ blocks m) : Short P ∧ Ends (X.good (n+1)) P := by
    obtain ⟨mem,hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp mem
    exact ⟨hs,hg hl,hg hr⟩
  have last (i) (hi : i ∈ m.I) : (X.exact (n+1) (cell m i)).net = ω (m.cell i) :=
    terminal _ (m.ordered _ (m.mem_I.mp hi)) (ready _ (cell_mem m hi)).1 (ready _ (cell_mem m hi)).2
      ⟨m.diffuse _ (m.mem_I.mp hi).le,m.diffuse _ (m.mem_I.mp hi)⟩
  obtain ⟨a,ha,ha'⟩ := LongBudget.Accuracy.exists_pos c (keep p μ J v.moved) w.κ m.positive
  obtain ⟨z,hz,hz'⟩ := LongBudget.Accuracy.exists_pos c m.I w.κ m.positive
  let δ := min (min a.e z.e) (min (V - μ.totalVariation.real univ) (min b.e p.ζ))
  have hδ : 0 < δ :=
    lt_min (lt_min ha' hz') (lt_min (sub_pos.mpr hv) (lt_min he m.positive))
  have cut : 0 < min a.cut z.cut := lt_min ha hz
  have tiny : ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo 0 ((min a.cut z.cut)^2) :=
    Ioo_mem_nhdsGT (pow_pos cut _)
  have fine : ∀ᶠ η in 𝓝[>] (0:ℝ), b.H * (((n+1 : ℕ) : ℝ) * η) ≤ b.e := by
    have lim : Tendsto (fun x : ℝ => b.H * (((n+1 : ℕ) : ℝ) * x)) (𝓝[>] 0) (𝓝 0) := by
      have h₀ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (h₀.const_mul ((n+1 : ℕ) : ℝ)).const_mul b.H
    exact lim.eventually (eventually_le_nhds he)
  obtain ⟨η,⟨hp,hs⟩,hf,test⟩ := (tiny.and (fine.and (eventually_all.mpr
    fun i : Fin (n+1) => below (read i i.isLt δ hδ)))).exists
  obtain ⟨d⟩ := joint inputs hp ready
  obtain ⟨P,hP⟩ := blocks_nonempty m
  have cert := d.cert P hP
  have get (i : Fin (n+1)) : ∃ r : Reading w c X i (d.cut i).mesh,
      r.sample.cost ≤ δ ∧ (i.val = 0 → Nonempty (r.Initial μ) ∧ r.loss ≤ δ) :=
    test i _ (cert.step _ i.isLt).mem (cert.mesh i.isLt) (cert.step _ i.isLt).fine.run
  choose r cost start using get
  obtain ⟨⟨init⟩,loss⟩ := start 0 rfl
  obtain ⟨size,small⟩ := le_min_iff.mp (loss.trans (min_le_right _ _))
  refine of_rows v m d h r init last hf (by linarith only [size]) small a z ?_
    (fun i => (cost i).trans (min_le_left _ _))
  intro i
  exact Real.sqrt_le_iff.mpr ⟨cut.le,
    (r i).mesh.trans ((cert.mesh i.isLt).2.trans hs.le)⟩

/-- Refining the spatial tolerance leaves the clock and all the
composite constants unchanged. -/
def Control.accuracy (h : Control w b c X M) (hδ : δ ∈ Ioc 0 (p.τ ^ 2)) :
    Control w (MeshLink.accuracy b δ hδ) c X M where
  first := h.first
  duration := h.duration
  domain := h.domain
  ordinary := h.ordinary
  count := h.count
  simple := h.simple
  sound := h.sound
  bound := h.bound
  lower := h.lower
  rate := h.rate
  nonneg := h.nonneg
  crossing := h.crossing
  small := h.small
  width := h.width
  decay := h.decay
  weight := h.weight

/-- Directly supplies the forward field of LongWindow.Direction. The
same local data suffice at every refinement and for every test family.
Here the endpoint identification uses the physical right-continuous arc. -/
theorem forward (h : Control w b c X (n+1))
    (hv : μ.totalVariation.real univ < V)
    (inputs : ∀ i < n+1, FiniteStrips.Inputs X i)
    (good : ∀ᵐ x : ℝ, X.good (n+1) x)
    (net : ∀ I : Piece, I.1 < I.2 → Short I → Ends (X.good (n+1)) I →
      (X.exact (n+1) I).net = ω (Acoustic.arc I.1 I.2))
    (read : ∀ i < n+1, Readable w c X μ i) (J : Finset Arc) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ hδ : δ ∈ Ioc 0 (p.τ ^ 2),
      LongWindow.Available w μ ω J (MeshLink.accuracy b δ hδ) c V :=
  Eventually.of_forall fun _ hδ => available (h.accuracy hδ) (MeshLink.accuracy_pos b _ hδ)
    hv inputs good (fun I lt hs hg hz => (net I lt hs hg).trans (arc_eq_carrier hs hz)) read

end ForwardPartition
end PeriodicEuler
end
end
