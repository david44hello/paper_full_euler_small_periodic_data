-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.MirrorPeak
public import PeriodicEuler.MirrorArc
public import PeriodicEuler.RunPull

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open MeasureTheory

/-- Coordinates on the physical circle for left-going strips. -/
def WaveMass.mirror (μ : WaveMass) : WaveMass :=
  ⟨(μ : Measure Circle).map (fun y => -y),inferInstance⟩

namespace WaveMass

variable (μ : WaveMass)

theorem mirror_size : μ.mirror.size = μ.size := by
  change ((μ : Measure Circle).map (fun x => -x)).real univ = _
  rw [map_measureReal_apply measurable_neg MeasurableSet.univ,preimage_univ]
  rfl

private theorem transport :
    ∃ e : Arc ≃ Arc, (∀ j, (e j).length = j.length) ∧
      (∀ j, amount μ j = amount μ.mirror (e j)) ∧
      ∀ i j : Arc, Disjoint i.carrier j.carrier ↔ Disjoint (e i).carrier (e j).carrier := by
  obtain ⟨e,car,len,_⟩ := Arc.reflection
  refine ⟨e,len,?_,?_⟩
  · intro j
    change (μ : Measure Circle).real j.carrier =
      ((μ : Measure Circle).map (fun x => -x)).real (e j).carrier
    have meas : MeasurableSet (e j).carrier := (e j).measurable
    rw [map_measureReal_apply measurable_neg meas,car]
    congr 1
    ext y
    simp
  intro i j
  rw [car,car,Set.disjoint_left,Set.disjoint_left]
  constructor
  · exact fun h _ hi hj => h hi hj
  intro h y hi hj
  exact h (a := -y) (by simpa using hi) (by simpa using hj)

theorem mirror_concentration (B : ℝ) : concentration μ.mirror B = concentration μ B := by
  obtain ⟨e,len,weights,apart⟩ := μ.transport
  exact (concentration_equiv B e len weights apart).symm

/-- Pull each finite run back, keeping all its coefficients and
accounting for endpoint conventions by reflecting the lift as a set. -/
theorem physical {B K A σ R V L : ℝ} (r : HasRuns μ.mirror B K A σ R V L) :
    HasRuns μ B K A σ R V L := by
  obtain ⟨e,len,weights,apart⟩ := μ.transport
  intro J hd dense
  have h : (↑(J.map e.toEmbedding) : Set Arc).PairwiseDisjoint Arc.carrier := by
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    exact (apart _ _).mp (hd hi hj fun eq => ne (congrArg e eq))
  have d : ∀ a ∈ J.map e.toEmbedding, B * a.length ≤ amount μ.mirror a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    change B * (e i).length ≤ amount μ.mirror (e i)
    rw [len,← weights]
    exact dense i hi
  filter_upwards [r _ h d] with δ run
  exact Compression.Run.reindex e weights run.some

end WaveMass

def Waves.orient (W : Waves) (z : Bool) := if z then
    (⟨W.w.mirror,W.z.mirror⟩ : Waves) else W

theorem Waves.total_orient (W : Waves) (z : Bool) : (W.orient z).total = W.total := by
  cases z <;> simp [orient,total,WaveMass.mirror_size]

theorem Waves.clusters_orient (W : Waves) (z : Bool) (B : ℝ) :
    (W.orient z).clusters B = W.clusters B := by
  cases z <;> simp [orient,clusters,WaveMass.mirror_concentration]

def Acoustic.mirror (μ : SignedMeasure Circle) : SignedMeasure Circle :=
  μ.map (fun z : Circle => -z)

theorem Acoustic.mirror_atom (μ : SignedMeasure Circle) (x : Circle) :
    mirror μ {x} = μ {-x} := by
  have eq : (fun z : Circle => -z) ⁻¹' ({x} : Set Circle) = {-x} := by
    ext z; simp
  rw [mirror,VectorMeasure.map_apply _ measurable_neg (measurableSet_singleton _),eq]

end PeriodicEuler
end
end
