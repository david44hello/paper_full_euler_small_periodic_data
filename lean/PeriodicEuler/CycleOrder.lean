-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleSplice

@[expose] public section
noncomputable section
open Set Metric
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry

variable {G : Gas} {b : State} {c ε δ J t : ℝ} {F : Scene ℕ}
  {p : ℕ × ℕ} {g f : Data} {new : List ℕ} {s : Pending} {v : Speed}
  {Ω : Set State} {i : ℕ} {a : Family × ℝ}

/-- At an unresolved site, the order of the two nominal speeds
cannot be strictly increasing. Two rigid labels of the same speed
can never arrive together. This is stable under other local edits. -/
structure Waiting (G : Gas) (c : ℝ) (f : Data) (s : Pending) : Prop where
  order : ∀ p ∈ s, nominal G c f p.2 ≤ nominal G c f p.1
  rigid : ∀ p ∈ s, ∀ z, z = 0 ∨ z = c →
    nominal G c f p.1 = z → nominal G c f p.2 ≠ z

theorem Waiting.empty (G : Gas) (c : ℝ) (f : Data) : Waiting G c f ∅ :=
  ⟨by simp, by simp⟩

theorem Waiting.fly (adj : (F.withSpeeds (nominal G c f)).Adjustment
    ((F.withSpeeds (nominal G c f)).rigid c) δ v) (t : ℝ) :
    Waiting G c f ((F.withSpeeds v).arrivals t) := by
  constructor
  · intro p hp
    obtain ⟨hi,hj,hv,_⟩ := Scene.mem_arrivals.mp hp
    exact le_of_not_gt fun he => hv.asymm (adj.order p.1 hi p.2 hj he)
  intro p hp z hz first second
  obtain ⟨hi,hj,hv,_⟩ := Scene.mem_arrivals.mp hp
  have fix (i : ℕ) (hi : i ∈ F.labels) (h : nominal G c f i = z) : v i = z := by
    apply Eq.trans (adj.fixed i (Finset.mem_filter.mpr ⟨hi,?_⟩)) h
    change nominal G c f i = 0 ∨ nominal G c f i = c
    rwa [h]
  exact hv.ne ((fix _ hj second).trans (fix _ hi first).symm)

theorem Waiting.update (h : Waiting G c f s) (pending : F.Pending s)
    (packet : Packet G b c δ F f p g new) :
    Waiting G c (splice f g new) (s.erase p) := by
  have old (i : ℕ) (hi : i ∈ F.labels) :
      nominal G c (splice f g new) i = nominal G c f i := by
    rw [nominal,splice,ite_eq_right (packet.old hi)]; rfl
  constructor
  · intro q hq
    have hy := Finset.mem_of_mem_erase hq
    have hin := pending.incoming q hy
    rw [old _ hin.left,old _ hin.right]
    exact h.order q hy
  intro q hq
  have hy := Finset.mem_of_mem_erase hq
  have hin := pending.incoming q hy
  rw [old _ hin.left,old _ hin.right]
  exact h.rigid q hy

def asFront (e : Entry) (a : Family × ℝ) : LaunchSpeeds.Front :=
  ⟨0,e.left,e.right,a⟩

theorem StateRow.edge (row : StateRow G b c ε F s f)
    (hi : i ∈ F.labels) (kind : (f i).kind = some a) :
    InitialFans.Edge G b (2*ε) (f i).left a (f i).right := by
  simpa only [Entry.Legal,kind] using row.legal i hi

theorem StateRow.fits (row : StateRow G b c ε F s f) (inside : Inside Ω F f)
    (bounds : LaunchSpeeds.Bounds G Ω J)
    (hi : i ∈ F.labels) (kind : (f i).kind = some a) :
    (asFront (f i) a).Fits G (nominal G c f i) := by
  rw [nominal,Entry.nominal,kind]
  exact LaunchSpeeds.nominal_fits (f := asFront (f i) a) (row.edge hi kind)
    (bounds.strict _ (inside i hi).1 _ (inside i hi).2)

theorem StateRow.band (row : StateRow G b c ε F s f) (inside : Inside Ω F f)
    (bounds : LaunchSpeeds.Bounds G Ω J)
    (hi : i ∈ F.labels) (kind : (f i).kind = some a) :
    LaunchSpeeds.Band J a.1 (nominal G c f i) :=
  (row.fits inside bounds hi kind).band bounds (inside _ hi).1 (inside _ hi).2

/-- These are exactly the cases admitted by the physical and mixed
solvers. The rarefaction argument uses the shared state even when
the arriving pair straddles the spatial seam. -/
theorem Waiting.classify (h : Waiting G c f s) (pending : F.Pending s)
    (row : StateRow G b c ε F s f) (inside : Inside Ω F f)
    (bounds : LaunchSpeeds.Bounds G Ω J) (hj : 0 < J) (hc : J ≤ c)
    (hp : p ∈ s) :
    ((f p.1).kind = none ∧ ∃ y, (f p.2).kind = some y) ∨
    (∃ x y, (f p.1).kind = some x ∧ (f p.2).kind = some y ∧ MeetingRule.Allowed x y) := by
  have hi := (pending.incoming _ hp).left
  have hk := (pending.incoming _ hp).right
  have ord := h.order _ hp
  cases first : (f p.1).kind with
  | none =>
    left
    refine ⟨rfl,?_⟩
    cases second : (f p.2).kind with
    | none =>
      exfalso
      apply h.rigid p hp c (.inr rfl) <;> simp [nominal,Entry.nominal,first,second]
    | some y => exact ⟨y,rfl⟩
  | some x =>
    have fx := row.band inside bounds hi first
    cases second : (f p.2).kind with
    | none =>
      have slow := (fx.upper hj).trans_le hc
      have eq : nominal G c f p.2 = c := by rw [nominal,Entry.nominal,second]
      exact (slow.not_ge (eq.ge.trans ord)).elim
    | some y =>
      right
      refine ⟨x,y,rfl,rfl,?_⟩
      have fy := row.band inside bounds hk second
      rcases lt_trichotomy (LaunchSpeeds.rank y.1) (LaunchSpeeds.rank x.1) with lt|eq|lt
      · exact .inl lt
      · have same := LaunchSpeeds.rank_injective eq.symm
        have sound : x.1 ≠ .contact := fun hx =>
          h.rigid p hp 0 (.inl rfl) (fx.zero_iff.mpr hx) (fy.zero_iff.mpr (same.symm.trans hx))
        refine .inr ⟨same,sound,?_⟩
        by_contra! high
        have hx := high.1.lt_of_ne (LaunchSpeeds.strength_ne (row.edge hi first)).symm
        have hy := high.2.lt_of_ne (LaunchSpeeds.strength_ne (row.edge hk second)).symm
        exact ord.not_gt ((row.fits inside bounds hi first).next
          (row.fits inside bounds hk second) (row.cyclic.middle pending hp) same sound hx hy)
      exact (ord.not_gt (fx.lt fy lt)).elim

end Cycle
end PeriodicEuler
end
end
