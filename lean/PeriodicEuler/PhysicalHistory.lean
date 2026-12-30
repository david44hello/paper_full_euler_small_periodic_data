-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StripLoad
public import PeriodicEuler.StripHistory
public import PeriodicEuler.Ordinary

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace PeriodicEuler
open ShortLink

/-- The signed measures used for sampling are obtained before taking
the total variations in the definition of W. -/
def RiemannSolver.sounds (F : RiemannSolver) (u : Profile) : Sounds := by
  classical
  exact if h : ∃ B D, F.OnProfile u B D then
    let p := h.choose_spec.choose_spec
    ⟨p.acoustic.μw,p.acoustic.μz⟩
  else ⟨0,0⟩

theorem RiemannSolver.OnProfile.sounds_eq {F : RiemannSolver} {u : Profile} {B D : ℝ}
    (h : F.OnProfile u B D) : F.sounds u = ⟨h.acoustic.μw,h.acoustic.μz⟩ := by
  rw [RiemannSolver.sounds, dite_eq_left (show ∃ b d, F.OnProfile u b d from ⟨B,D,h⟩)]
  rfl

namespace StripHistory
open AssignedStrips (Run Segment Item Event Joins)
open EntropyStep (Jump Factors)

variable {F : RiemannSolver} {Ω : Set State} {B J M C δ L ε : ℝ}
  {u v : Profile} {D E : Run} {k : Factors} {ι : Type} {r : Dense.Run ι}
  {σ : AssignedStrips.Segment D → ℝ} {τ : AssignedStrips.Segment E → ℝ}

/-- A wave recorded at a cut is read from the corresponding branch
of the physical solver. The Boolean is true for the w-family. -/
def branch (F : RiemannSolver) (w : Bool) (x y : State) : ℝ × ℝ :=
  if w then (F.β x y,F.sw x y) else (F.α x y,F.sz x y)

theorem branch_shock (h : SolverEstimates F Ω B J M k.jump)
    {w : Bool} {x y : State} {s d : ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (he : branch F w x y = (s,d)) (hs : s < 0) : Shock k.jump s d := by
  apply Shock.of_bound hs
  have hw : RiemannSolver.Increment k.jump s d := by
    cases w <;> simp only [branch, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at he
    · rw [← he.1, ← he.2]
      exact h.z _ hx _ hy
    · rw [← he.1, ← he.2]
      exact h.w _ hx _ hy
  exact hw.shock hs

structure First (F : RiemannSolver) (u : Profile) (w : Bool) where
  shocks : List (Jump × ℝ)
  distinct : (shocks.map fun e => (e.1.pos : Circle)).Nodup
  read : ∀ e ∈ shocks, e.2 < 0 ∧
    let x := periodLift (e.1.pos : Circle)
    branch F w (Function.leftLim u x) (u x) = (e.2,e.1.change)

def First.initial {w : Bool} (f : First F u w) (h : SolverEstimates F Ω B J M k.jump)
    (bv : PeriodBV u) (inBox : ∀ x, u x ∈ Ω) :
    Initial k.jump (if w then (F.sounds u).w else (F.sounds u).z) where
  shocks := f.shocks
  distinct := f.distinct
  atom e he := by
    have profile := h.onProfile k.jump_nonneg bv inBox
    rw [profile.sounds_eq]
    have val := congrArg Prod.fst (f.read e he).2
    cases w
    · exact (profile.μz_singleton _).trans val
    · exact (profile.μw_singleton _).trans val
  jump e he := branch_shock h (SolverEstimates.traces h.closed bv inBox _)
    (inBox _) (f.read e he).2 (f.read e he).1

/-- At the final cut the incident segments themselves specify the
last trace. No extra inclusion in a multiset of strengths is needed. -/
structure Last (F : RiemannSolver) (Ω : Set State) (σ : AssignedStrips.Segment D → ℝ) (w : Bool) where
  shocks : List (Jump × AssignedStrips.Segment D)
  distinct : (shocks.map fun e => e.2.top).Nodup
  read : ∀ e ∈ shocks, e.2.i.val = 0 ∧ σ e.2 < 0 ∧ ∃ x ∈ Ω, ∃ y ∈ Ω,
    branch F w x y = (σ e.2,e.1.change)

def Last.final {w : Bool} (f : Last F Ω σ w) {join : Joins D} {items : List (Item D)}
    (d : StripLoad.Family join σ items k r) (h : SolverEstimates F Ω B J M k.jump) :
    Final d.estimates where
  shocks := f.shocks
  distinct := f.distinct
  final e he := ⟨(f.read e he).1,(f.read e he).2.1.le⟩
  present _ _ _ he := d.present he
  jump e he := by
    obtain ⟨_,hs,x,hx,y,hy,hxy⟩ := f.read e he
    exact branch_shock h hx hy hxy hs

/-- The contact bookkeeping follows individual physical or simplified
replacements with arbitrary permutations of the bystanders. -/
inductive Replacements (Ω : Set State) (δ L : ℝ) (σ : AssignedStrips.Segment D → ℝ) (τ : AssignedStrips.Segment E → ℝ) :
    List Jump → List (Jump × Event D E) → List Jump → Prop
  | nil (c) : Replacements Ω δ L σ τ c [] c
  | step {c m r rest : List Jump} {items : List (Jump × Event D E)}
      {p : ℝ} {a : Event D E} {e : UnitInteractions.Event}
      (resolve : PrefixLink.Resolution Ω δ L e) (matchIn : Matches e (a.interaction σ τ))
      (before : c.Perm (live p e.k ++ rest)) (after : m.Perm (live p e.l ++ rest))
      (tail : Replacements Ω δ L σ τ m items r) :
      Replacements Ω δ L σ τ c ((⟨p,e.l-e.k⟩, a) :: items) r

theorem Replacements.contacts {c m : List Jump} {items : List (Jump × Event D E)}
    (h : Replacements Ω δ L σ τ c items m) (scale : Interaction.Scale L δ)
    (large : 44 * L ^ 2 ≤ J) : Contacts J σ τ c items m := by
  induction h with
  | nil => exact .nil _
  | step res hm hb ha _ ih => exact .step (res.solver scale large) hm hb ha ih

/-- Only front labels present at the observation time are sampled.
The budget uses the uniform threshold over all earlier events. -/
structure ExtraTraces (ε : ℝ) where
  book : Finiteness.Book
  limits : Finiteness.Limits
  C : ℝ
  Δ : ℝ
  θ : ℝ
  j : ℕ
  choice : Finiteness.Choice limits C ε θ j
  small : Finiteness.Smallness C Δ
  path : book.Paths C Δ θ ε
  accounts : book.Accounts C Δ
  count : book.Counting limits θ
  positive : ∀ i < book.n, 0 ≤ (book.error i).size 0
  labels : List (ℕ × Extra)
  distinct : (labels.map Prod.fst).Nodup
  traced : ∀ e ∈ labels, e.1 < book.n ∧
    ∃ i ≤ (book.error e.1).last, e.2.size ≤ (book.error e.1).size i

def ExtraTraces.active (d : ExtraTraces ε) (he : 0 ≤ ε) (hk : 1/2 ≤ k.defect) :
    Active (k.defect * ε) :=
  Active.of_book d.book d.labels d.distinct d.traced d.positive
    ((Finiteness.Book.nonphysical_budget d.path d.accounts d.count d.small d.choice).trans
      (by linarith only [mul_le_mul_of_nonneg_right hk he]))

/-- Project the same source labels, initial and terminal branches,
binary replacements, and active nonphysical fronts into both strips.
The identities at the two cuts involve the actual spatial profiles. -/
structure Observed (F : RiemannSolver) (k : Factors) (r : Dense.Run ι) (u v : Profile) where
  Ω : Set State
  B : ℝ
  J : ℝ
  M : ℝ
  solver : SolverEstimates F Ω B J M k.jump
  bv : PeriodBV u
  inside : ∀ x, u x ∈ Ω
  D : Run
  E : Run
  hw : Joins D
  hz : Joins E
  σ : AssignedStrips.Segment D → ℝ
  τ : AssignedStrips.Segment E → ℝ
  events : List (Jump × Event D E)
  w : StripLoad.Family hw σ (AssignedStrips.wItems τ events) k r
  z : StripLoad.Family hz τ (AssignedStrips.zItems σ events) k r
  iw : First F u true
  iz : First F u false
  fw : Last F Ω σ true
  fz : Last F Ω τ false
  first : List Jump
  last : List Jump
  δ : ℝ
  L : ℝ
  scale : Interaction.Scale L δ
  large : 44 * L ^ 2 ≤ k.jump
  replacements : Replacements Ω δ L σ τ first events last
  errors : ExtraTraces r.ε
  defect : 1/2 ≤ k.defect
  start : ∀ x ∈ Icc (0:ℝ) 1, entropy (u x) = entropy (u 0) +
    Jump.trace (iw.shocks.map Prod.fst ++ iz.shocks.map Prod.fst ++ first) x
  finish : ∀ x ∈ Icc (0:ℝ) 1, entropy (v x) = entropy (v 0) +
    Jump.trace (fw.shocks.map Prod.fst ++ fz.shocks.map Prod.fst ++ last ++
      (errors.active r.he.le defect).noise) x

def Observed.data (h : Observed F k r u v) :
    Data k r.ε r.W (F.sounds u) (entropy ∘ u) (entropy ∘ v) where
  D := h.D
  E := h.E
  wJoins := h.hw
  zJoins := h.hz
  σ := h.σ
  τ := h.τ
  events := h.events
  w := h.w.estimates
  z := h.z.estimates
  initialW := h.iw.initial h.solver h.bv h.inside
  initialZ := h.iz.initial h.solver h.bv h.inside
  finalW := h.fw.final h.w h.solver
  finalZ := h.fz.final h.z h.solver
  first := h.first
  last := h.last
  contacts := h.replacements.contacts h.scale h.large
  active := h.errors.active r.he.le h.defect
  start := h.start
  finish := h.finish

end StripHistory
end PeriodicEuler
end
end
