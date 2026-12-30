-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CutData
public import PeriodicEuler.WallTrace
public import PeriodicEuler.PoolTipsWidth

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
open Localize JointChoice SelectedFrames
set_option autoImplicit false
namespace UnitRuns.Full
variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t b k B : ℝ} {n : ℕ}
    {h : Full s U t b k} {ready : (plan s).ShortReady B b k}

/-- One ordinary horizon in the short observation interval, together
with its supplied physical division. -/
structure Observation (h : Full s U t b k) (_ready : (plan s).ShortReady B b k) (n : ℕ) where
  e : ℝ
  p : h.EndPoint n e
  near : e ∈ Ioo t (t+(plan s).θ B)

namespace Observation
variable (o : h.Observation ready n) (w : Bool) {E : Compete.End}
local notation "F" => o.frame
local notation "Q" => o.p.division

theorem speed : m.J ≤ (plan s).speed :=
  le_trans (show m.J ≤ s.scale.C from
    (le_add_of_nonneg_left ((zero_le_one.trans m.one).trans s.scale.upper)).trans
      s.scale.relative) (le_max_left _ _)

def frame : (h.driver n).endState.PoolFrame (o.e-t) where
  q := o.p.division
  s := t
  hb := o.p.ordinary
  start := h.anchor n
  small := by
    have duration := o.p.duration true
    rw [← duration]
    exact (plan s).short ready.threshold speed
      (duration.le.trans (sub_le_iff_le_add'.mpr o.near.2.le))

theorem count : (F).n = ((h.run n).stage o.e).val := by
  change ((h.run n).stage (t+(o.e-t))).val = _
  rw [add_sub_cancel]

def moving (valid : (F).Valid w E) : h.CutPair n o.e :=
  ⟨o.p,(Q).level E.a,((F).node w _ valid.good.first).1⟩

theorem finish (valid : (F).Valid w E) :
    (o.moving w valid).finish = t + E.a :=
  congrArg (t + ·) ((F).node w _ valid.good.first).2.1

theorem moving_gap (valid : (F).Valid w E) (v : ℝ) (hv : v ≤ E.a) :
    let p := o.moving w valid
    let I := (F).tips w E
    p.curve w (t+v) I.2 - p.curve w (t+v) I.1 = (F).gap w E v := by
  dsimp only [CutPair.curve,CutPair.split,moving]
  rw [add_sub_cancel_left,Cycle.Driver.End.PoolFrame.gap,
    ((F).tips_eq w valid hv).1,((F).tips_eq w valid hv).2]
  rfl

theorem amount_le (valid : (F).Valid w E) (v : ℝ)
    (hv : v ∈ Ioo t (o.moving w valid).finish) (i : Fin (Q).grid.size)
    (cell : v-t ∈ (Q).grid.cell i) :
    (o.moving w valid).amount w ((F).tips w E) v ≤ (F).initial w E + (F).source w E := by
  have time : v-t < E.a := sub_lt_iff_lt_add'.mpr (hv.2.trans_eq (o.finish w valid))
  have before : ((h.run n).stage v).val ≤ (F).n := by
    rw [o.count]
    by_contra! gt
    have lt := gt.trans_le (Nat.le_of_lt_succ ((h.run n).stage v).isLt)
    exact lt_irrefl _ (((h.slabProjection n).time o.e _ lt).mpr
      ((((h.slabProjection n).time v _ lt).mp gt).trans
        (hv.2.le.trans (o.moving w valid).finish_le)))
  have earlier : ∀ j < ((h.run n).stage v).val, (h.scene n).time (j+1) < E.a := by
    intro j hj
    have lt := hj.trans_le (Nat.le_of_lt_succ ((h.run n).stage v).isLt)
    exact (le_sub_iff_add_le'.mpr (((h.slabProjection n).time v j lt).mp hj)).trans_lt time
  have bound := (F).mass_le w valid before earlier
  let keep := (F).keep w E
  change UnitInteractions.mass ((((Q).packetBook t o.p.ordinary w).live
    ((h.run n).stage v).val |>.filter keep).val.map ((Q).packetBook t o.p.ordinary w).σ) ≤ _ at bound
  rw [(Q).packet_live, (Q).packet_strength] at bound
  refine le_trans (le_of_eq ?_) bound
  symm
  refine (o.moving w valid).slotPrincipal w ((F).tips w E) keep i cell ?_
  dsimp only [moving]
  intro f hf
  have idx := ((Q).cellIndex_eq_iff w f i).mpr (((Q).mem_middleSegments w i).mp hf)
  have dates := (Q).occ_segment_dates w f
  rw [idx] at dates
  have inside : v-t ∈ Ioo ((Q).date f.foot.level) ((Q).date f.top.level) := by
    rw [dates.1,dates.2]; exact cell
  have test := (F).open_cell w valid f inside (time.trans_le valid.good.order)
  have pair := (F).tips_eq w valid time.le
  rw [pair.1,pair.2] at test
  rw [← dates.1]
  exact test

/-- Every point or passage competitor satisfies the short strip estimate,
using the very same mass and source as the event comparison. -/
theorem short (valid : (F).Valid w E) :
    (F).width w E ≤ (plan s).L * ((E.b-E.a) + (plan s).θ B *
      ((F).initial w E + (F).source w E + h.mesh.η n)) := by
  let p := o.moving w valid
  have tip : p.curve w p.finish ((F).tips w E).2 - p.curve w p.finish ((F).tips w E).1 ≤
      (plan s).speed * (E.b-E.a) := by
    rw [show p.finish = _ from o.finish w valid, o.moving_gap w valid E.a le_rfl]
    exact ((F).gap_end w valid).trans (mul_le_mul_of_nonneg_right speed
      (sub_nonneg.mpr valid.good.order))
  have pos : 0 ≤ (F).initial w E + (F).source w E :=
    add_nonneg (UnitInteractions.mass_nonneg _) ((F).strip w E |>.source_nonneg _)
  have test := p.width_le w ((F).tips_short w valid) ready (p.finish_le.trans o.near.2.le)
    pos (sub_nonneg.mpr valid.good.order) tip (o.amount_le w valid)
  apply (F).width_le w valid
  intro y hy
  rw [← o.moving_gap w valid y hy.2]
  exact test _ ⟨le_add_of_nonneg_right hy.1,
    (add_le_add_right hy.2 t).trans_eq (o.finish w valid).symm⟩

end Observation
end UnitRuns.Full

end PeriodicEuler
end
end
