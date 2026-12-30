-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlotRare
public import PeriodicEuler.SlotSelect

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize MeasureTheory
open FiniteStrips (Run Short Ends)
open PeriodicLift (Anchor Link Sites)
set_option autoImplicit false

namespace UnitRuns.Full.EndPoint

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    (p : h.EndPoint n e) (w : Bool) {R : Run}

open scoped Topology

theorem observed_at (x : ℝ) (j : Fin p.division.grid.size) {a c V v : ℝ}
    {r : ℝ} (hv : v ∈ Ioo a r) (cell : v-t ∈ p.division.grid.cell j)
    (line : EqOn (fun u => p.curve w u x) (fun u => c + V*u) (Icc a r))
    {W : ℝ} (der : HasDerivAt (fun u => p.division.curve w t u x) W v)
    (law : (p.division.lifts j w).slab.ForwardAt t (p.division.grid.cut (j.val+1))
      ⌊x⌋ (fun u => p.division.curve w t u x) v W) : p.Observed w v x V := by
  let q := p.division
  have agree : p.curve w = q.curve w t := by
    unfold curve Cycle.Driver.End.Division.curve
    rw [add_sub_cancel]
  have lines : (fun u => q.curve w t u x) =ᶠ[𝓝 v] (fun u => c + V*u) := by
    rw [← agree]
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu using line (Ioo_subset_Icc_self hu)
  have slope : W = V := (lines.hasDerivAt_iff.mp der).unique (by
    simpa only [mul_one] using ((hasDerivAt_id' v).const_mul V).const_add c)
  subst W
  let X := q.curve w t v x - ⌊x⌋
  have hX : X ∈ Icc (-m.J) (1+m.J) := by
    have step := q.grid.sub j.isLt (Ioo_subset_Icc_self cell)
    have norm := q.normalized_mem w t x step
    rw [add_sub_cancel] at norm
    unfold X
    rw [q.curve_eq_normalized w t v x,add_sub_cancel_right]
    exact norm
  have physical := q.row_end w j t fans (v-t) cell X V hX ⌊x⌋ (by
    rcases law with ⟨clear,speed⟩|⟨g,hg,rare,vel,ride⟩
    · exact Or.inl ⟨fun g hg => (clear g hg).symm,speed⟩
    exact Or.inr ⟨g,hg,rare,vel,(eq_sub_of_add_eq ride.eq_of_nhds.symm)⟩)
  rw [add_sub_cancel,show X + ⌊x⌋ = q.curve w t v x from sub_add_cancel _ _,← agree] at physical
  exact ⟨physical⟩

variable {p w} {E : Set ℝ} {I : Decay.Piece}

theorem Partition.placed (a : p.Partition w I.1 I.2 E) (short : Short I)
    (i : ℕ) (ok : a.Positive (I := I) i) (order : p.StripOrder w I.1 I.2 (a.grid.cell i)) :
    Nonempty (PlacedSlot (I := I) a i) := by
  obtain ⟨j,inside⟩ := a.forward_cell ok.1 ok.2
  obtain ⟨⟨c,V,left⟩,⟨d,W,right⟩⟩ := a.affine i ok.1 ok.2
  have regular := p.division.boundaries_regular w (h.anchor n) t I.1 I.2
  obtain ⟨v,hv,wet⟩ := ((Ioo_infinite ok.2).frequently_cofinite.and_eventually regular).exists
  have inCell := inside v hv
  obtain ⟨_,_,_,_,_,d₀,l₀⟩ := wet j inCell I.1 (by simp)
  obtain ⟨_,_,_,_,_,d₁,l₁⟩ := wet j inCell I.2 (by simp)
  have test₀ := p.observed_at w I.1 j hv inCell left d₀ l₀
  have test₁ := p.observed_at w I.2 j hv inCell right d₁ l₁
  exact ⟨v,hv,V,W,a.chooseSlot short ok.1 order hv left right test₀.test test₁.test,test₀,test₁,order⟩

/-- Both directions, every finite mesh, and all strip widths, including
the cases of coincidence and of one full period. -/
theorem actual_slots (p : h.EndPoint n e) (w : Bool) (I : Decay.Piece) (short : Short I) :
    Nonempty (p.Slots w I short) := by
  obtain ⟨E,fin,order⟩ := p.strip_breaks w I.1 I.2
  obtain ⟨a⟩ := p.partition w I.1 I.2 fin
  exact ⟨a.slots (I := I) (fun i hi => (a.placed short i hi (order a i hi.1 hi.2)).some) short⟩

def acoustic (p : h.EndPoint n e) (w : Bool) (good : ℝ → Prop) : Run :=
  p.measured w (good := good) fun I hi => (p.actual_slots w I hi.1).some

def acousticStrips (p : h.EndPoint n e) (w : Bool) (good : ℝ → Prop)
    (clear : ∀ x, good x → p.clear w x) : p.Strips w good (p.acoustic w good) :=
  p.measuredStrips w (fun I hi => (p.actual_slots w I hi.1).some) clear

end UnitRuns.Full.EndPoint

end PeriodicEuler
end
end
