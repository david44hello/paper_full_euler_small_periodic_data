-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.BackEvolution
public import PeriodicEuler.LongBudget

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace BackJoin

open BackEvolution (Joint)
open CompressionLink (Constants GoodEnds)
open Decay (Piece)
open FiniteStrips (Model Layout)
open Sampling (Part)

set_option autoImplicit false

/-! Lemmas 4.5 and 4.6. Only the disjoint parents enter the long budget.
The approximation used to read them is the joint choice for the parents
and all the pieces used in the signed measure comparison. -/

variable {J L : Finset Arc} {η B a k T t E : ℝ}
  {W : ℝ → Waves} {c : Constants} {μ : SignedMeasure Circle} {g : Set ℝ}

/-- The actual initial section, before the shift to new good points. -/
def start (X : Model) (i : ℕ) (ε : ℝ) (p : Arc → Piece) (j : Arc) :=
  (X.run i ε).slice (p j) (X.T i)

/-- Read a short approximation on a disjoint layout of terminal intervals.
The labels use the closed-cell maximum. The two rosters see the outgoing
and incoming traces of this run, even at a restart. -/
structure Row (W : ℝ → Waves) (B κ : ℝ) (c : Constants) (J : Finset Arc)
    (X : Model) (i : ℕ) (ε : ℝ) (p : Arc → Piece) where
  ι : Type
  ℓ : Type
  u : Dense.Run ι
  windows : LongBudget.Windows ℓ u
  sample : LongBudget.Sample u.ε
  sections : ∀ I, u.Eligible I → Nonempty (LongBudget.Sections u sample (u.initial I))
  labels : LongBudget.Labels u J
  first : ∀ f, LongBudget.Initial (sample.packets f) J (start X i ε p)
  final : Bool → LongBudget.Terminal u J p
  weight₀ : ∀ x, 1 ≤ (X.run i ε).weight (X.T i) x
  weight₁ : ∀ x, 1 ≤ (X.run i ε).weight (X.T (i+1)) x
  peak : ∀ j ∈ J, labels.width j =
    sSup ((X.run i ε).D (p j) '' Icc (X.T i) (X.T (i+1)))
  source : ∀ j ∈ J, (X.run i ε).source (p j) = labels.src j
  initial : ∀ j ∈ J, ((X.run i ε).waves (p j) (X.T i)).V = ∑ f, (first f).strength j
  terminal : ∀ j ∈ J, ((X.run i ε).waves (p j) (X.T (i+1))).V = ∑ f, (final f).strength j
  scale : LongBudget.Scale u c κ
  same : sample.exact.waves = W (X.T i)
  threshold : u.B = B
  mesh : u.ε ≤ ε

/-- At each start the sampling error can be made arbitrarily small along
the model's own meshes. The terminal layout is allowed to depend on all
later choices. -/
def Available (W : ℝ → Waves) (B κ : ℝ) (c : Constants) (J : Finset Arc)
    (X : Model) (i : ℕ) : Prop :=
  ∀ e > (0 : ℝ), ∀ᶠ ε in 𝓝[X.mesh i] 0,
    FiniteStrips.Local X i ε (X.run i ε) →
    ∀ p : Arc → Piece, Layout (fun j : J => p j.val) →
    (∀ j ∈ J, Sound.eligible X i (p j)) →
    ∃ r : Row W B κ c J X i ε p, r.sample.cost ≤ e

/-- A uniform restart coefficient at a fixed start suffices. In particular
the resolution of the sampled fans may depend on the terminal layout. -/
theorem Available.of_bound {κ K : ℝ} {X : Model} {i : ℕ}
    (read : ∀ᶠ ε in 𝓝[X.mesh i] 0,
      FiniteStrips.Local X i ε (X.run i ε) →
      ∀ p : Arc → Piece, Layout (fun j : J => p j.val) →
      (∀ j ∈ J, Sound.eligible X i (p j)) →
      ∃ r : Row W B κ c J X i ε p,
        r.sample.exact.restartCoeff r.sample.control r.sample.coeff ≤ K) :
    Available W B κ c J X i := by
  intro e he
  have hK : 0 < max K 1 := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [read, (eventually_le_nhds (div_pos he hK)).filter_mono
    nhdsWithin_le_nhds] with ε get fine
  intro loc p layout eligible
  obtain ⟨r, hr⟩ := get loc p layout eligible
  exact ⟨r, (mul_le_mul_of_nonneg_right (hr.trans (le_max_left K 1)) r.u.he.le).trans
    ((le_div_iff₀' hK).mp (r.mesh.trans fine))⟩

/-- Data for the backward part of one window. The short dense budget
uses k + a², while the evolution estimates retain Sound.runScale a k.
The same amplitude 2a enters the composite source in both arguments. -/
structure Back (W : ℝ → Waves) (B a k T t : ℝ) (c : Constants)
    (μ : SignedMeasure Circle) (g : Set ℝ) (J : Finset Arc) where
  X : Model
  m : ℕ
  data : BackEvolution.Data c μ g X m
  sound : data.b = a
  contact : data.k = k
  atomless : NoAtoms (Part.positive.mass μ : Measure Circle)
  last : X.T (m+1) = t
  time : 1 / 2 ≤ t - X.T 0
  count : 5 * ((m+1 : ℕ) : ℝ) ≤ c.M
  times : ∀ i : Fin (m+1), X.T i ∈ Icc 0 T ∩ Ioo (t-1) (t+1)
  ordinary : ∀ i : Fin (m+1), LongBudget.Ordinary W B (Icc 0 T) (X.T i)
  read : ∀ i : Fin (m+1), Available W B (k + a^2) c J X i

private theorem length_le {p : Piece} {f : ℝ → ℝ} (hp : FiniteStrips.Short p)
    (hf : IntervalIntegrable f volume p.1 p.2) (hw : ∀ x, 1 ≤ f x) :
    (LongBudget.interiorArc p).length ≤ FiniteStrips.width f p := by
  rw [LongBudget.arc_length, LongBudget.right_eq hp]
  calc
    _ = ∫ _ in p.1..p.2, (1 : ℝ) := by simp
    _ ≤ _ := intervalIntegral.integral_mono_on hp.1 intervalIntegrable_const hf (fun x _ => hw x)

namespace Back

variable (h : Back W B a k T t c μ g J)
  (d : Joint h.X L (h.m+1) η) (sub : J ⊆ L)
  (hd : (J : Set Arc).PairwiseDisjoint Arc.carrier) (hj : ∀ j ∈ J, GoodEnds g j)

/-- The time index and mesh here are projections of the joint selection. -/
abbrev Selected (i : Fin (h.m+1)) :=
  Row W B (k + a^2) c J h.X i (d.cut i).mesh (d.target i)

include sub in
theorem continuous (j : Arc) (hj : j ∈ J) (i : ℕ) (hi : i < (d.runs j).M) :
    ContinuousOn ((d.runs j).D i) ((d.runs j).cell i) :=
  (Sound.Strip.regular (d.member j (sub hj)) h.data.geometry i hi).continuous

include sub in
private theorem section_le (i : Fin (h.m+1)) (r : h.Selected d i)
    (j : Arc) (hmem : j ∈ J) (s : ℝ) (hs : s ∈ (d.runs j).cell i) :
    (d.runs j).D i s ≤ r.labels.width j := by
  rw [r.peak j hmem]
  exact le_csSup (isCompact_Icc.image_of_continuousOn
    (h.continuous d sub j hmem i i.isLt)).bddAbove (mem_image_of_mem _ hs)

include sub hd hj in
/-- Recover both length bounds from the spatial integrals. At the right
cut the selected curves finish at their prescribed targets. -/
def run (i : Fin (h.m+1)) (r : h.Selected d i) : LongBudget.Run.{0,0,0} J where
  ι := r.ι
  ℓ := r.ℓ
  u := r.u
  windows := r.windows
  sample := r.sample
  sections := r.sections
  labels := r.labels
  start := start h.X i (d.cut i).mesh (d.target i)
  finish := d.target i
  apart₀ := by
    intro j hj' l hl ne
    have loc := (d.mesh i.isLt (sub hj')).2.2
    exact ((d.layout hj hd i.isLt).map (loc.order (h.X.T i))).apart
      (show (⟨j,hj'⟩ : J) ≠ ⟨l,hl⟩ from fun e => ne (congrArg Subtype.val e))
  apart₁ := by
    intro j hj' l hl ne
    exact (d.layout hj hd i.isLt).apart
      (show (⟨j,hj'⟩ : J) ≠ ⟨l,hl⟩ from fun e => ne (congrArg Subtype.val e))
  width₀ := by
    intro j hm
    have loc := (d.mesh i.isLt (sub hm)).2.2
    have hs := ((d.layout hj hd i.isLt).map (loc.order (h.X.T i))).short ⟨j,hm⟩
    exact (length_le hs (loc.integrable _ _) r.weight₀).trans
      (h.section_le d sub i r j hm _ ((d.runs j).start i.isLt))
  width₁ := by
    intro j hm
    let P := d.member j (sub hm)
    have hf : (d.run i).slice (d.target i j) (h.X.T (i.val+1)) = d.target i j :=
      P.cert.finish i.isLt P.j
    have peak := h.section_le d sub i r j hm _ ((d.runs j).finish i.isLt)
    change FiniteStrips.width ((d.run i).weight (h.X.T (i.val+1)))
      ((d.run i).slice (d.target i j) (h.X.T (i.val+1))) ≤ _ at peak
    rw [hf] at peak
    exact (length_le (d.eligible i.isLt (sub hm)).1
      ((P.cert.step i i.isLt).fine.finish P.j).approx r.weight₁).trans peak
  first := r.first
  final := r.final

include sub hd hj in
/-- Only the parents are indexed by the chain. Its run count, times,
widths and all five charges are read from the same approximation. -/
def chain (r : ∀ i, h.Selected d i) : LongBudget.Chain.{0,0,0} J d.runs (h.m+1) where
  run i := h.run d sub hd hj i (r i)
  length _ _ := rfl
  continuous := h.continuous d sub
  read i := ⟨fun j hm => ((r i).peak j hm).le, (r i).source, (r i).initial, (r i).terminal⟩

private theorem below {s : Set ℝ} {P : ℝ → Prop} (hP : ∀ᶠ ε in 𝓝[s] 0, P ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ε ∈ s, ε ∈ Ioc 0 δ → P ε := by
  obtain ⟨b, hb, test⟩ := Metric.mem_nhdsWithin_iff.mp hP
  filter_upwards [Ioo_mem_nhdsGT hb] with δ hδ
  intro ε hε he
  apply test
  refine ⟨?_, hε⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he.1]
  exact he.2.trans_lt hδ.2

include hd hj in
/-- Choose the accuracy before the joint family is drawn. Finiteness of
the time chain gives one threshold for every row and every refinement. -/
theorem rows (acc : LongBudget.Accuracy c J (k + a^2) E)
    (hc : 0 < acc.cut) (he : 0 < acc.e) :
    ∃ δ > (0 : ℝ), J.Nonempty → ∀ L : Finset Arc, J ⊆ L →
      ∀ η ∈ Ioc 0 δ, ∀ d : Joint h.X L (h.m+1) η,
        ∃ r : ∀ i, h.Selected d i, (∀ i, Real.sqrt (r i).u.ε ≤ acc.cut) ∧
          ∀ i, (r i).sample.cost ≤ acc.e := by
  have fine : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (acc.cut^2) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨δ, hδ, test⟩ :=
    (fine.and (eventually_all.mpr fun i => below (h.read i acc.e he))).exists
  refine ⟨δ, hδ.1, ?_⟩
  rintro ⟨j, hm⟩ L sub η hη d
  have mesh (i : Fin (h.m+1)) := d.mesh i.isLt (sub hm)
  have get (i : Fin (h.m+1)) : ∃ r : h.Selected d i, r.sample.cost ≤ acc.e := by
    obtain ⟨mem, ⟨pos, le⟩, loc⟩ := mesh i
    exact test i _ mem ⟨pos, le.trans hη.2⟩ loc (d.target i) (d.layout hj hd i.isLt)
      (fun _ hl => d.eligible i.isLt (sub hl))
  choose r cost using get
  exact ⟨r, fun i => Real.sqrt_le_iff.mpr ⟨hc.le,
    (r i).mesh.trans ((mesh i).2.1.2.trans (hη.2.trans hδ.2.le))⟩, cost⟩

include h hd hj in
/-- Substitute this for the backward clause on the neighbouring window.
The starts are X.T i for every parent and the end is t. No independent
choice of runs or clock is made for the long budget. -/
theorem backward (hg : Dense g) (hE : 0 < E)
    (cap : ∀ᵐ s : ℝ, s ∈ Icc 0 T → (W s).total ≤ a) :
    Nonempty (CompressionLink.Backward c (Part.variation.mass μ) (Part.positive.mass μ)
      J (k + a^2) (peak (clusterSize W B) (window (Icc 0 T) (t-1) (t+1))) E) := by
  obtain ⟨acc, hc, he⟩ := LongBudget.Accuracy.exists_pos c J (k + a^2) hE
  obtain ⟨δ, hδ, get⟩ := h.rows hd hj acc hc he
  have ha : 0 ≤ a := h.sound ▸ h.data.sound.le
  have hk : 0 ≤ k := h.contact ▸ h.data.contact
  have small : h.X.A ^ 2 ≤ 4 * (k + a^2) := by
    rw [h.data.geometry.sound, h.sound]
    linarith only [hk]
  refine h.data.backward h.atomless hg hj hE hδ (by rw [h.last]; exact h.time) ?_
  intro L sub _ η hη d
  by_cases ne : J.Nonempty
  · obtain ⟨r, mesh, cost⟩ := get ne L sub η hη d
    exact ⟨(h.chain d sub hd hj r).atPeak (A := h.X.A) acc h.count
      (fun _ _ => le_rfl) (fun _ _ => rfl) (fun i => (r i).scale) small mesh cost
      ha cap (fun i => h.X.T i) h.times h.ordinary (fun i => (r i).same)
      (fun i => (r i).threshold)⟩
  · -- For an empty family the selection gives no certificates for the meshes.
    let z : LongBudget.Chain.{0,0,0} J d.runs 0 :=
      ⟨Fin.elim0, fun j hm => (ne ⟨j,hm⟩).elim, h.continuous d sub, fun i => i.elim0⟩
    exact ⟨z.atPeak (A := h.X.A) acc (by simpa using c.count)
      (fun _ _ => le_rfl) (fun _ _ => rfl) (fun i => i.elim0) small
      (fun i => i.elim0) (fun i => i.elim0) ha cap Fin.elim0
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)⟩

end Back

/-- Input for one orientation of a window. The same model and its mesh
sequences work for every positive error requested for a fixed family. -/
def Families (W : ℝ → Waves) (B a k T t : ℝ) (c : Constants)
    (μ : SignedMeasure Circle) (g : Set ℝ) : Prop :=
  ∀ J : Finset Arc, J.Nonempty → (J : Set Arc).PairwiseDisjoint Arc.carrier →
    (∀ j ∈ J, GoodEnds g j ∧ 0 < WaveMass.amount (Part.positive.mass μ) j) →
    Nonempty (Back W B a k T t c μ g J)

/-- Applied to the dense good set and the slab cap, this has exactly the
backward field type of ArcRuns on the window. -/
theorem Families.atPeak (h : Families W B a k T t c μ g) (hg : Dense g)
    (cap : ∀ᵐ s : ℝ, s ∈ Icc 0 T → (W s).total ≤ a)
    (J : Finset Arc) (hd : (J : Set Arc).PairwiseDisjoint Arc.carrier)
    (hj : ∀ j ∈ J, GoodEnds g j ∧ 0 < WaveMass.amount (Part.positive.mass μ) j)
    (E : ℝ) (hE : 0 < E) :
    Nonempty (CompressionLink.Backward c (Part.variation.mass μ) (Part.positive.mass μ)
      J (k + a^2) (peak (clusterSize W B) (window (Icc 0 T) (t-1) (t+1))) E) := by
  by_cases ne : J.Nonempty
  · obtain ⟨b⟩ := h J ne hd hj
    exact b.backward hd (fun j hm => (hj j hm).1) hg hE cap
  have empty := Finset.not_nonempty_iff_eq_empty.mp ne
  subst J
  refine ⟨⟨1/2,le_rfl,fun _ => 0,fun _ => 0,?_,
    fun j hj => (Finset.notMem_empty j hj).elim,fun j hj => (Finset.notMem_empty j hj).elim⟩⟩
  exact ⟨0,Fin.elim0,0,0,by simpa using c.count,by simp,by simp,le_rfl,le_rfl,
    by simpa [CompressionLink.Constants.loss,LongSources.error] using hE.le,fun i => i.elim0⟩

end BackJoin
end PeriodicEuler
end
end
