-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.MirrorSample
public import PeriodicEuler.Mirror
public import PeriodicEuler.Physical

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
open Sampling (Part)

def familyAt (z : Bool) {u : Profile} (a : Acoustic.Slice u) : SignedMeasure Circle :=
  if z then a.μz else a.μw

/-- The Boolean here identifies the z family. Its physical label is
reflected in the strip chart, without changing the signed strength. -/
def stripMeasure (z : Bool) {u : Profile} (a : Acoustic.Slice u) : SignedMeasure Circle :=
  if z then Acoustic.mirror a.μz else a.μw

theorem Acoustic.mass_mirror (μ : SignedMeasure Circle) :
    mass (mirror μ) = (mass μ).mirror :=
  Sampling.Part.mass_map_neg .variation μ

/-- Signed measures at the target and comparison times. Both directions
of sound use the same velocity traces and the same terminal time. -/
structure ArcRuns (p : Parameters) (μ ω : SignedMeasure Circle) (κ P V : ℝ) where
  const : CompressionLink.Constants
  g : Set ℝ
  good : Dense g
  scale : const.Small p.B κ
  factor : const.coeff ≤ p.P
  backward : ∀ J : Finset Arc, (J : Set Arc).PairwiseDisjoint Arc.carrier →
    (∀ j ∈ J, CompressionLink.GoodEnds g j ∧ 0 < WaveMass.amount (Part.positive.mass μ) j) →
    ∀ E : ℝ, 0 < E → Nonempty (CompressionLink.Backward const
      (Part.variation.mass μ) (Part.positive.mass μ) J κ P E)
  mesh : Compression.Scale
  B : mesh.B = p.B
  K : mesh.K = p.X
  A : mesh.A = p.Y
  time : mesh.τ = p.τ
  coefficients : MeshLink.Parameters mesh
  width : const.threshold * κ ≤ mesh.ρ
  cell : 8 * const.H ≤ mesh.density / 2
  forward : ∀ J : Finset Arc, (J : Set Arc).PairwiseDisjoint Arc.carrier →
    (∀ j ∈ J, p.B * j.length ≤ WaveMass.amount (Part.variation.mass μ) j) →
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : δ ∈ Ioc 0 (mesh.τ ^ 2),
      MeshLink.Available μ ω J (MeshLink.accuracy coefficients δ hδ) const κ P V

variable {p : Parameters} {κ P V M r : ℝ} {U : Flow} {μ ω : SignedMeasure Circle}

theorem positive_mass_le (μ : SignedMeasure Circle) (j : Arc) :
    WaveMass.amount (Part.positive.mass μ) j ≤ WaveMass.amount (Part.variation.mass μ) j := by
  change μ.toJordanDecomposition.posPart.real j.carrier ≤ μ.totalVariation.real j.carrier
  rw [SignedMeasure.totalVariation, measureReal_add_apply]
  exact le_add_of_nonneg_right measureReal_nonneg

theorem ArcRuns.direction (h : ArcRuns p μ ω κ P V)
    (ha : NoAtoms (Part.positive.mass μ : Measure Circle)) (S : Acoustic.Slice (U r))
    (label : Circle ≃ Circle)
    (atom : ∀ q, ω {q} ≤ 0 ∧ Acoustic.du S.bv {label q} ≤ ω {q}) (hm : ω.totalVariation.real univ ≤ M)
    (speed : ScalarField) :
    Nonempty (Direction p (Acoustic.mass μ) κ P ((Budget.Shocks.ofFlow U speed).cubes r)
      V (5+4*M)) := by
  have test : h.const.Small h.mesh.B κ := h.B.symm ▸ h.scale
  have f := MeshLink.forward_family h.coefficients test h.width h.cell hm S.bv label
    atom speed (by rw [h.B]; exact h.forward)
  rw [h.B,h.K,h.A] at f
  exact ⟨⟨h.const,Part.positive.mass μ,h.g,h.good,ha,h.scale,h.factor,
    positive_mass_le μ,h.backward,f⟩⟩

structure PairRuns (p : Parameters) (U : Flow) (W : ℝ → Waves) (t r κ P V M : ℝ) where
  initial : Acoustic.Slice (U t)
  terminal : Acoustic.Slice (U r)
  matchW : W t = initial.waves
  signZ : ∀ q, terminal.α q ≤ 0
  signW : ∀ q, terminal.β q ≤ 0
  amount : terminal.waves.total ≤ M
  atomless : ∀ z, NoAtoms (Part.positive.mass (stripMeasure z initial) : Measure Circle)
  strips : ∀ z, ArcRuns p (stripMeasure z initial) (stripMeasure z terminal) κ P V

theorem PairRuns.both {W : ℝ → Waves} {t : ℝ}
    (d : PairRuns p U W t r κ P V M) (speed : ScalarField) :
    let σ := (Budget.Shocks.ofFlow U speed).cubes r
    Nonempty (Direction p (W t).w κ P σ V (5+4*M)) ∧
    Nonempty (Direction p (W t).z.mirror κ P σ V (5+4*M)) := by
  dsimp only
  have hw : d.terminal.μw.totalVariation.real univ ≤ M :=
    (le_add_of_nonneg_right (show 0 ≤ WaveMass.size d.terminal.waves.z from
      measureReal_nonneg)).trans d.amount
  have hz : d.terminal.μz.totalVariation.real univ ≤ M :=
    (le_add_of_nonneg_left (show 0 ≤ WaveMass.size d.terminal.waves.w from
      measureReal_nonneg)).trans d.amount
  have hw' := MeshLink.atom_bounds (ω := d.terminal.μw) d.terminal d.signW d.signZ (.inl rfl)
  have hz' := MeshLink.atom_bounds (ω := d.terminal.μz) d.terminal d.signW d.signZ (.inr rfl)
  let flip : Circle ≃ Circle := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  have hz'' : ∀ q, stripMeasure true d.terminal {q} ≤ 0 ∧
      Acoustic.du d.terminal.bv {flip q} ≤ stripMeasure true d.terminal {q} := by
    intro q
    change Acoustic.mirror d.terminal.μz {q} ≤ 0 ∧
      Acoustic.du d.terminal.bv {-q} ≤ Acoustic.mirror d.terminal.μz {q}
    rw [Acoustic.mirror_atom]
    exact hz' _
  have hmass : (stripMeasure true d.terminal).totalVariation.real univ ≤ M := by
    change WaveMass.size (Acoustic.mass (Acoustic.mirror d.terminal.μz)) ≤ M
    rw [Acoustic.mass_mirror,WaveMass.mirror_size]
    exact hz
  rw [d.matchW]
  refine ⟨(d.strips false).direction (d.atomless false) d.terminal (Equiv.refl _) hw' hw speed, ?_⟩
  have out := (d.strips true).direction (d.atomless true) d.terminal flip hz'' hmass speed
  change Nonempty (Direction p (Acoustic.mass (Acoustic.mirror d.initial.μz)) _ _ _ _ _) at out
  rw [Acoustic.mass_mirror] at out
  exact out

end PeriodicEuler
end
end
