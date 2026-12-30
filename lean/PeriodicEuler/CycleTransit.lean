-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleQueue
public import PeriodicEuler.LegJoin
public import PeriodicEuler.LegMoves
public import PeriodicEuler.CycleLinks

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Family Crossings

variable {G : Gas} {base : State} {m : GasSolver G base}
    {u : Profile} {plan : Sampling.Plan m.F u} {j : ℕ} {d : Driver m plan j}

namespace Driver.End
variable (z : d.End)

/-- Read the first encounter after a positive interval of motion, or
the last clear flight. Equal-time edits supply no leg. -/
def Lands (x : Memory) (F : Scene ℕ) (t : ℝ) : Prop :=
  (∃ e l, z.data.log = x.log ++ e :: l ∧ e.time = t ∧ e.before = F ∧ e.trace = x.entries) ∨
    (z.data = x ∧ t = 1 ∧ z.final = F)

/-- The incoming occurrence may have a new name after crossing a
residual front. Its initial lift, family, sign and speed are checked
on the actual row at each piece of the trajectory. -/
inductive Follows (z : d.End) (k : Family) (σ : ℝ) : ℝ → ℝ → List Leg → Prop
  | nil (t y) : Follows z k σ t y []
  | cons {t y : ℝ} {l : List Leg} {n : ℕ} {x : Memory} {F : Scene ℕ}
      {δ : ℝ} {v : Speed} {i : ℕ}
      (prefixRun : d.A.Chosen d.γ n t x F ∅)
      (tune : SafeAdjustment G d.A.c d.γ d.A.ε F x.entries v)
      (time : 0 < δ)
      (land : z.Lands x ((F.withSpeeds v).move δ) (t+δ))
      (member : i ∈ F.labels)
      (side : (x.entries i).kind = some (k,σ))
      (site : F.site i 0 = Int.fract y)
      (tail : Follows z k σ (t+δ) (y+v i*δ) l) :
      Follows z k σ t y (⟨δ,v i⟩::l)

def velocityLimits (d : Driver m plan j) : Family → ℝ × ℝ
  | fast => (d.γ,m.J)
  | slow => (-m.J,-d.γ)
  | contact => (0,0)

variable {z} {k : Family} {σ y t T C : ℝ} {l : List Leg} {f : Track} {i : ℕ}

theorem Follows.valid (p : z.Follows k σ t y l) :
    Leg.Valid (velocityLimits d k).1 (velocityLimits d k).2 l := by
  induction p with
  | nil => simp [Leg.Valid]
  | @cons t y l n x F δ v i run tune time _ hi kind _ _ ih =>
    have box := Clock.within (d.script.safe d.scale run.forget)
    have fits := tune.fits i hi
    have gap := tune.gap i hi
    rw [Entry.Fits,kind] at fits
    rw [Entry.SpeedGap,kind] at gap
    have band : LaunchSpeeds.Band m.J k (v i) :=
      fits.band d.A.D.bounds (box i hi).1 (box i hi).2
    intro a ha
    rcases List.mem_cons.mp ha with rfl|hm
    · refine ⟨time.le,?_⟩
      cases k with
      | fast => exact ⟨gap.2.le,band.2.le⟩
      | slow => exact ⟨band.1.le,gap.2.le⟩
      | contact => exact ⟨(show v i = 0 from band).ge,(show v i = 0 from band).le⟩
    exact ih a hm

def Piecewise (z : d.End) (k : Family) (t T : ℝ) (f : Track) : Prop :=
  ∃ l, z.Follows k f.σ t (f.x 0) l ∧ Leg.duration l = T ∧
    ∀ s ∈ Icc (0:ℝ) T, f.x s = f.x 0 + Leg.displacement l s

namespace Piecewise

theorem moves (p : z.Piecewise k t T f) :
    Diagram.Moves (velocityLimits d k).1 (velocityLimits d k).2 T f := by
  obtain ⟨l,h,rfl,eq⟩ := p
  have a := Leg.motion h.valid (f.x 0) f.σ
  refine ⟨a.continuous.congr eq,?_⟩
  intro s r hs sr hr
  rw [eq _ ⟨hs,sr.le.trans hr⟩,eq _ ⟨hs.trans sr.le,hr⟩]
  exact a.speed _ _ hs sr hr

theorem stationary (p : z.Piecewise contact t T f) (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
    f.x s = f.x 0 := by
  rcases hs.1.eq_or_lt with e|lt
  · rw [e]
  have step := p.moves.speed 0 s le_rfl lt hs.2
  simp only [velocityLimits,zero_mul] at step
  exact sub_eq_zero.mp (le_antisymm step.2 step.1)

theorem rigid (p : z.Piecewise k t T f) (large : d.A.c + m.J ≤ C) :
    Relative d.γ C T (fun s => f.x s - d.A.c*s) := by
  let g : Track := ⟨fun s => 0+d.A.c*s,0⟩
  have h : Diagram.Moves d.A.c d.A.c T g := Diagram.Moves.affine _ _ _ le_rfl le_rfl
  have upper := d.margin.speed
  have pos := d.margin.pos
  have one := m.one
  have rel := h.relative p.moves (v := d.γ) (C := C)
    (by cases k <;> simp only [velocityLimits] <;> linarith)
    (by cases k <;> simp only [velocityLimits] <;> linarith)
  rw [show (fun s => f.x s - d.A.c*s) = Crossings.gap g f by
    funext s; simp [Crossings.gap,g]]
  exact rel

end Piecewise

variable (z)

def reel := Clock.record z.history.forget

def stage := z.reel.stages (plan.initialStage j d.A.ε)

/-- Paths are required only for the actual physical stages. The final
stage also records the residual crossings that follow the last binary
collision. -/
structure Tracks where
  paths : ℕ → Family → List Track
  matchesRow : z.reel.Fits (plan.initialStage j d.A.ε) paths
  final : ∀ k, PrefixLink.CrossingGeometry.Cyclic (z.stage z.data.size k)
    ((paths z.data.size k).map (snapshot 0))
  follow : ∀ i ≤ z.data.size, ∀ k, ∀ f ∈ paths i k,
    let D := z.reel.d (plan.initialStage j d.A.ε) paths
    z.Piecewise k (D.time i) (PassageCap.span D z.data.size i) f

namespace Tracks
variable {z} (h : z.Tracks)

def diagram := z.reel.d (plan.initialStage j d.A.ε) h.paths

theorem layout : h.diagram.Layout z.data.size := h.matchesRow.layout
def log : BinaryChoice.Log d.A.D.p h.diagram z.data.size := h.matchesRow.log

theorem start : h.diagram.stage 0 = plan.initialStage j (plan.η j) := by
  change plan.initialStage j d.A.ε = _
  rw [d.mesh]

theorem clock (hi : i < z.data.size) :
    h.diagram.point i = (z.encounters.get ⟨i,hi⟩).point ∧
    h.diagram.event i = (z.pair ⟨i,hi⟩).choose d.A.θ ∧
    h.diagram.primaryFast i = (z.pair ⟨i,hi⟩).fast ∧
    ∀ k, h.diagram.output i k = ↑(Physical.family (z.data.atStep i hi).packet
      (z.data.atStep i hi).names k) :=
  ⟨z.reel.tape.point hi,z.reel.tape.event hi,z.reel.tape.primary hi,
    Reel.Fits.after hi⟩

theorem reads (hi : i < z.data.size) (hf : f ∈ h.diagram.paths i k) :
    z.Piecewise k (h.diagram.time i) (h.diagram.dt i) f := by
  have r : z.Piecewise k (h.diagram.time i) (PassageCap.span h.diagram z.data.size i) f :=
    h.follow i hi.le k f hf
  rwa [PassageCap.span,ite_eq_right hi.ne] at r

theorem stationary (hi : i < z.data.size) (hf : f ∈ h.diagram.paths i contact) :
    ∀ s ∈ Icc (0:ℝ) (h.diagram.dt i), f.x s = f.x 0 := (h.reads hi hf).stationary

theorem motion (large : d.A.c + m.J ≤ C) (hi : i < z.data.size) :
    h.diagram.Motion d.γ C i :=
  Diagram.Motion.of_velocities (u := m.J) (w := m.J) d.margin.pos.le
    (zero_le_one.trans m.one) (zero_le_one.trans m.one) ((add_le_add_left d.A.upper _).trans large)
    (fun _ hf => (h.reads hi hf).moves) (fun _ hf => h.stationary hi hf)
    (fun _ hf => (h.reads hi hf).moves)

theorem travel (large : d.A.c + m.J ≤ C) : PassageCap.Travel h.diagram z.data.size C := by
  have le : m.J ≤ C := le_trans (le_add_of_nonneg_left
    ((zero_le_one.trans m.one).trans d.A.upper)) large
  refine ⟨fun _ p _ => (h.final p).same,?_⟩
  intro i hi _
  refine ⟨d.γ,d.margin.pos,?_,?_⟩
  · intro f hf
    have hm := (h.follow i hi _ f hf).moves
    exact ⟨hm.continuous,fun s t hs st ht => ⟨(hm.speed s t hs st ht).1,
      (hm.speed s t hs st ht).2.trans (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr st.le))⟩⟩
  intro f hf
  have hm := (h.follow i hi _ f hf).moves
  exact ⟨hm.continuous,fun s t hs st ht => ⟨(mul_le_mul_of_nonneg_right
    (neg_le_neg le) (sub_nonneg.mpr st.le)).trans (hm.speed s t hs st ht).1,
    (hm.speed s t hs st ht).2⟩⟩

end Tracks
end Driver.End
end Cycle

end PeriodicEuler
end
end
