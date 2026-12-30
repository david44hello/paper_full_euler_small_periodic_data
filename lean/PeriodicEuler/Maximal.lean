-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PeriodicSolution

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
namespace Maximal

/-! Finite continuations of the local periodic flow in §2.3. A step may
stop anywhere in its unit interval. In particular, a new patch may start
strictly before the end of an earlier one. -/

variable {G : Gas} {base : State} {L : Localize.LineSolver G base}
  {u v w : Profile} {U V W : Flow} {s t r q δ : ℝ} {R : Set ℝ}

/-- The graph of all finite runs, recording both time and endpoint profile.
Smallness is tested at the start of each step, never at its endpoint. -/
inductive Reach (L : Localize.LineSolver G base) (u : Profile) : ℝ → Profile → Prop
  | start : Reach L u 0 u
  | step {s : ℝ} {v : Profile} {δ : ℝ} {V : Flow} {r : ℝ}
      (prev : Reach L u s v) (small : Small base v δ) (bound : δ ≤ L.smallRadius)
      (patch : L.Patched v V) (hr : r ∈ Icc (0 : ℝ) 1) : Reach L u (s+r) (V r)

namespace Reach

theorem nonneg (h : Reach L u s v) : 0 ≤ s := by
  induction h with
  | start => exact le_rfl
  | step _ _ _ _ hr ih => exact add_nonneg ih hr.1

theorem at_zero (h : Reach L u s v) (hs : s = 0) : v = u := by
  induction h with
  | start => rfl
  | @step s v δ V r prev _ _ patch hr ih =>
    have hz : r = 0 := by linarith [prev.nonneg, hr.1]
    rw [hz, patch.initial]
    exact ih (by linarith)

theorem earlier (h : Reach L u t w) (hs : s ∈ Icc 0 t) : ∃ v, Reach L u s v := by
  induction h with
  | start =>
    rw [show s = 0 from le_antisymm hs.2 hs.1]
    exact ⟨_,start⟩
  | @step a v δ V r prev small bound patch hr ih =>
    rcases le_total s a with h | h
    · exact ih ⟨hs.1,h⟩
    · have hd : s-a ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr h,by linarith [hs.2,hr.2]⟩
      exact ⟨V (s-a),by simpa only [add_sub_cancel] using prev.step small bound patch hd⟩

/-- Given agreement at the later start t, resume the patch from s there. -/
private theorem compare (resume : L.Resumable) (p : L.Patched v V) (p' : L.Patched w W)
    (hst : s ≤ t) (hr : r ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (e : s+r = t+q) (link : ∀ d ∈ Icc (0 : ℝ) 1, s+d = t → V d = w) :
    V r = W q := by
  have hd : t-s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hst,by linarith [hr.2,hq.1]⟩
  have hp : L.Patched (V (t-s)) W := by
    rw [link _ hd (by linarith)]
    exact p'
  have he := p.restart resume hd hp
    (show q ∈ Icc (0 : ℝ) (1-(t-s)) from ⟨hq.1,by linarith [hr.2]⟩)
  change W q = V (t-s+q) at he
  rwa [show t-s+q = r by linarith, eq_comm] at he

/-- Induct on the two histories. Whichever last step starts later, remove
it and shorten the other step to that start. This compares the restart
data without assuming a common partition or smallness between starts. -/
theorem unique (h : Reach L u s v) (resume : L.Resumable)
    (h' : Reach L u s w) : v = w := by
  suffices aux : ∀ {t w}, Reach L u t w → s = t → v = w from aux h' rfl
  clear h'
  induction h with
  | start =>
    intro t w hw e
    exact (hw.at_zero e.symm).symm
  | @step s v δ V r prev small bound patch hr ih =>
    intro t w hw
    induction hw generalizing r with
    | start => exact (prev.step small bound patch hr).at_zero
    | @step t w ε W q prev' small' bound' patch' hq ih' =>
      intro e
      rcases le_total s t with hst | hts
      · exact compare resume patch patch' hst hr hq e (fun _ hd => ih' hd)
      · exact (compare resume patch' patch hts hq hr e.symm fun _ hd he =>
          (ih (prev'.step small' bound' patch' hd) he.symm).symm).symm

end Reach

/-- The restriction of U to R has exactly the graph of finite continuations.
Thus R includes every time attainable by any choice of admissible restarts. -/
structure Trajectory (L : Localize.LineSolver G base) (u : Profile)
    (U : Flow) (R : Set ℝ) : Prop where
  graph : ∀ {t v}, Reach L u t v ↔ t ∈ R ∧ U t = v

/-- No condition on the values of the total function outside its domain is
needed to construct the trajectory. -/
theorem exists_trajectory (L : Localize.LineSolver G base) (resume : L.Resumable)
    (u : Profile) (outside : Flow) :
    ∃ U R, Trajectory L u U R ∧ EqOn U outside Rᶜ := by
  classical
  let R := {t | ∃ v, Reach L u t v}
  let U : Flow := fun t => if h : ∃ v, Reach L u t v then h.choose else outside t
  have run {t : ℝ} (ht : t ∈ R) : Reach L u t (U t) := by
    change ∃ v, Reach L u t v at ht
    rw [show U t = ht.choose from dite_eq_left ht]
    exact ht.choose_spec
  refine ⟨U,R,⟨?_⟩,fun _ ht => dite_eq_right ht⟩
  intro t v
  constructor
  · intro h
    exact ⟨⟨v,h⟩,(run ⟨v,h⟩).unique resume h⟩
  · rintro ⟨ht,rfl⟩
    exact run ht

namespace Trajectory

variable (h : Trajectory L u U R)
include h

theorem zero_mem : (0 : ℝ) ∈ R := (h.graph.mp Reach.start).1

theorem initial : U 0 = u := (h.graph.mp Reach.start).2

theorem reach (hs : s ∈ R) : Reach L u s (U s) := h.graph.mpr ⟨hs,rfl⟩

theorem nonneg (hs : s ∈ R) : 0 ≤ s := (h.reach hs).nonneg

theorem downward (ht : t ∈ R) : Icc 0 t ⊆ R := by
  intro s hs
  obtain ⟨v,hv⟩ := (h.reach ht).earlier hs
  exact (h.graph.mp hv).1

/-- Both domain and values on it are independent of all choices. -/
theorem unique {S : Set ℝ} (h' : Trajectory L u V S) : R = S ∧ EqOn U V R := by
  refine ⟨Set.ext fun t => ⟨fun ht => (h'.graph.mp (h.reach ht)).1,
    fun ht => (h.graph.mp (h'.reach ht)).1⟩,fun _ ht => ?_⟩
  exact (h'.graph.mp (h.reach ht)).2.symm

/-- Every patched run from eligible data is a restriction of this one flow,
including both endpoints of the new unit interval. -/
theorem agree (hs : s ∈ R) (small : Small base (U s) δ) (bound : δ ≤ L.smallRadius)
    (patch : L.Patched (U s) V) :
    Icc s (s+1) ⊆ R ∧ EqOn (fun r => U (s+r)) V (Icc 0 1) := by
  have step {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :=
    h.graph.mp ((h.reach hs).step small bound patch hr)
  refine ⟨?_,fun _ hr => (step hr).2⟩
  rintro t ⟨hl,hr⟩
  simpa only [add_sub_cancel] using
    (step (show t-s ∈ Icc (0 : ℝ) 1 from ⟨sub_nonneg.mpr hl,by linarith⟩)).1

theorem restart (hs : s ∈ R) (small : Small base (U s) δ) (bound : δ ≤ L.smallRadius) :
    Icc s (s+1) ⊆ R ∧ L.Patched (U s) (fun r => U (s+r)) := by
  obtain ⟨V,p⟩ := L.exists_patched small bound
  obtain ⟨sub,eq⟩ := h.agree hs small bound p
  refine ⟨sub,?_⟩
  intro r hr
  rw [eq hr]
  exact p r hr

/-- Induct on a finite history using the actual time translates of U. -/
theorem induction_on {P : ℝ → Prop} (start : P 0)
    (step : ∀ s ∈ R, P s → ∀ δ, Small base (U s) δ → δ ≤ L.smallRadius →
      L.Patched (U s) (fun r => U (s+r)) → ∀ r ∈ Icc (0 : ℝ) 1, P (s+r))
    (ht : t ∈ R) : P t := by
  suffices aux : ∀ {a v}, Reach L u a v → P a from aux (h.reach ht)
  intro a v ha
  induction ha with
  | start => exact start
  | @step s v δ V r prev small bound _ hr ih =>
    obtain ⟨hs,rfl⟩ := h.graph.mp prev
    exact step s hs ih δ small bound (h.restart hs small bound).2 r hr

theorem initial_interval (hu : Small base u δ) (hd : δ ≤ L.smallRadius) :
    Icc (0 : ℝ) 1 ⊆ R ∧ L.Patched u U := by
  have small : Small base (U 0) δ := by rwa [h.initial]
  simpa only [h.initial,zero_add] using h.restart h.zero_mem small hd

theorem periodBV (hu : PeriodBV u) (ht : t ∈ R) : PeriodBV (U t) := by
  refine h.induction_on (P := fun a => PeriodBV (U a)) ?_ ?_ ht
  · rwa [h.initial]
  · intro s _ _ δ small bound patch r hr
    exact patch.periodBV small bound hr

end Trajectory

/-- Choose a nonperiodic profile off the domain so that a periodic BV slice
(and in particular a RegularTime) always witnesses membership in R. This
choice affects no reached interval. For arbitrary exterior values use
`exists_trajectory`. The initial radius bound is only needed for the first
positive step, in `Trajectory.initial_interval`. -/
theorem exists_maximal (L : Localize.LineSolver G base) (resume : L.Resumable)
    (hu : Small base u δ) :
    ∃ U R, Trajectory L u U R ∧ U 0 = u ∧ ∀ t, PeriodBV (U t) ↔ t ∈ R := by
  obtain ⟨U,R,h,off⟩ := exists_trajectory L resume u (fun _ x => (x,0,0))
  refine ⟨U,R,h,h.initial,fun t => ⟨?_,h.periodBV hu.1⟩⟩
  intro bv
  by_contra ht
  rw [off ht] at bv
  have bad := congrArg Prod.fst (bv.1 0)
  norm_num at bad

/-- Regularity of a prefix depends only on values on the closed interval.
The comparison of integrals uses the same two-period agreement as localization. -/
theorem regular_of_eqOn (ht : 0 ≤ t) (eq : EqOn U V (Icc 0 t))
    (reg : ∀ a ∈ Icc 0 t, RegularTime G V a) : RegularTime G U t := by
  have left := left_mem_Icc.mpr ht
  have right := right_mem_Icc.mpr ht
  have h : WeakPeriod.Agreement U V t := by
    refine ⟨ht,fun a ha => ?_,fun _ ha _ _ => congrFun (eq ha) _⟩
    rw [eq ha]
    exact (reg a ha).1.1
  have law {f q : State → ℝ} (hv : Conserves (field V f) (field V q) t) :
      Conserves (field U f) (field U q) t := by
    intro φ hφ
    rw [h.pair f φ right, h.pair f φ left, h.weak f q φ]
    exact hv φ hφ
  obtain ⟨bv,chart,fields,mass,momentum,energy,ent⟩ := reg t right
  refine ⟨?_,?_,h.integrable fields,law mass,law momentum,law energy,?_⟩
  · rwa [eq right]
  · rwa [eq right]
  · intro φ hφ hn
    change weakIntegral (field U entropy) (field U (fun _ => 0)) φ t ≤ _
    rw [h.pair entropy φ right,h.pair entropy φ left,h.weak entropy (fun _ => 0) φ]
    exact ent φ hφ hn

namespace Trajectory

variable (h : Trajectory L u U R)
  (weak : ∀ V, L.line V → ∀ t ∈ Icc (0 : ℝ) 1, WeakPeriod.LocalLaws G V t)
include h weak

/-- Local periodic solution on the actual translate of U. Its weak
identities use time measured from s and hold for every shorter prefix. -/
theorem periodic_patch (hs : s ∈ R) (small : Small base (U s) δ)
    (bound : δ ≤ L.smallRadius) :
    Icc s (s+1) ⊆ R ∧ L.Patched (U s) (fun r => U (s+r)) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, RegularTime G (fun a => U (s+a)) r := by
  obtain ⟨V,p,_,reg⟩ := local_periodic L weak small bound
  obtain ⟨sub,patch⟩ := h.restart hs small bound
  refine ⟨sub,patch,fun r hr => ?_⟩
  have incl := Icc_subset_Icc (le_refl (0 : ℝ)) hr.2
  exact regular_of_eqOn hr.1 ((patch.unique p).mono incl) (fun a ha => reg a (incl ha))

/-- To obtain regularity from time zero it suffices to join adjacent
regular intervals. The induction never asks for a limiting gluing step. -/
theorem regular_of_join (hu : Small base u δ) (hd : δ ≤ L.smallRadius)
    (join : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → RegularTime G U s →
      RegularTime G (fun a => U (s+a)) r → RegularTime G U (s+r))
    (ht : t ∈ R) : RegularTime G U t := by
  refine h.induction_on (P := RegularTime G U) ?_ ?_ ht
  · have small : Small base (U 0) δ := by rwa [h.initial]
    simpa only [zero_add] using
      (h.periodic_patch weak h.zero_mem small hd).2.2 0 ⟨le_rfl,zero_le_one⟩
  · intro s hs ih ε small bound _ r hr
    exact join s r (h.nonneg hs) hr.1 ih ((h.periodic_patch weak hs small bound).2.2 r hr)

end Trajectory

end Maximal
end PeriodicEuler
end
end
