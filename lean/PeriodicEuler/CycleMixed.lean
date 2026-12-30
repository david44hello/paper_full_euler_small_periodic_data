-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Cycle

@[expose] public section
noncomputable section
open Metric Set
open scoped Classical
namespace PeriodicEuler
namespace Cycle
namespace Mixed

open FreeFlight PrefixLink.CrossingGeometry Family
open InitialFans (Edge)
set_option autoImplicit false

/-! A residual U → P overtakes the physical edge P → R. Transmit its
signed label to U → T, then retain T → R precisely when it is nonzero. -/

variable {G : Gas} {b U P R T : State} {m : GasSolver G b}
  {D : FirstStep.Box m} {a : Family × ℝ} {δ ε c : ℝ}

theorem physical_iff :
    MixedFront.Physical m a.1 a.2 U T ↔ MeetingRule.Curve m U a T := by
  obtain ⟨k,s⟩ := a
  cases k <;> exact Iff.rfl

/-- A positive signed strength has a mesh bound only in the sound families. -/
theorem rare_size (h : Edge G b δ P a R) (sound : a.1 ≠ contact) (rise : 0 < a.2) :
    a.2 ≤ δ := by
  cases h with
  | shock drop => exact (rise.asymm drop).elim
  | rare _ size => exact size
  | stationary => exact (sound rfl).elim

/-- Reconstruct the single edge from the curve at its new base point.
Cut first with a mesh large enough for one piece. For a rarefaction,
the original edge supplies the sharper bound at the given mesh. -/
theorem edge_of_physical (D : FirstStep.Box m)
    (hU : U ∈ closedBall b D.p.radius) (hT : T ∈ closedBall b D.p.radius)
    (hin : Edge G b δ P a R) (hout : MixedFront.Physical m a.1 a.2 U T) :
    Edge G b δ U a T ∧ U ∈ closedBall b D.d ∧ T ∈ closedBall b D.d := by
  have recov := D.p.recovers U (D.p.toBox.subset hU) T (D.p.toBox.subset hT)
  have signed := (physical_iff.mp hout).signed recov
  have nz := LaunchSpeeds.strength_ne hin
  let η := FirstStep.limit 1 1 a.2
  have pos : 0 < η := zero_lt_one.trans_le (FirstStep.limit_ge _ _ _)
  have split : InitialFans.split η a.2 = [a.2] := by
    rw [← FirstStep.pieces_eq zero_lt_one]
    simp [FirstStep.pieces,InitialFans.single,nz]
  have path := D.cut U hU T hT η pos
  have one : InitialFans.ordered η (m.F.α U T) (m.F.k U T) (m.F.β U T) = [a] := by
    have z := signed slow
    have k := signed contact
    have w := signed fast
    simp only [MeetingRule.strength] at z k w
    rw [InitialFans.ordered,z,k,w]
    obtain ⟨f,s⟩ := a
    cases f <;> simp [InitialFans.single,nz,split]
  rw [one] at path
  refine ⟨?_,path.left,path.right⟩
  cases path with
  | cons _ edge tail =>
    cases tail
    cases edge with
    | shock d s sign law => exact .shock d s sign law
    | stationary n v p e => exact .stationary n v p e
    | rare rise _ s e law =>
      refine .rare rise (rare_size hin ?_ rise) s e law
      rcases law with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp

/-- Both charts can be chosen independently. -/
def radius (D : FirstStep.Box m) (B : MixedFront.Box D.u) := min D.radius B.radius

theorem radius_pos (D : FirstStep.Box m) (B : MixedFront.Box D.u) :
    0 < radius D B := lt_min D.pos B.positive

def point (D : FirstStep.Box m) (U : State) (a : Family × ℝ) :=
  MixedFront.endpoint D.u U a.1 a.2

/-- The two actual waves can in particular be used to extend a mixed track. -/
structure Transmission (D : FirstStep.Box m) (B : MixedFront.Box D.u) (δ : ℝ)
    (U P R : State) (a : Family × ℝ) (T : State) : Prop where
  incoming : MixedFront.Physical m a.1 a.2 P R
  outgoing : MixedFront.Physical m a.1 a.2 U T
  inside : T ∈ closedBall b B.d
  left : U ∈ closedBall b D.d
  right : T ∈ closedBall b D.d
  edge : Edge G b δ U a T
  eq_iff : T = R ↔ U = P
  growth : dist T R ≤ (1 + B.K * |a.2|) * dist U P
  twice : dist T R ≤ 2 * dist U P

theorem resolve (D : FirstStep.Box m) (B : MixedFront.Box D.u)
    (hU : U ∈ closedBall b (radius D B)) (hP : P ∈ closedBall b (radius D B))
    (hR : R ∈ closedBall b (radius D B)) (hin : Edge G b δ P a R) :
    Transmission D B δ U P R a (point D U a) := by
  have small := closedBall_subset_closedBall (x := b) (min_le_right D.radius B.radius)
  have meet : closedBall b (radius D B) ⊆ closedBall b D.q.radius :=
    closedBall_subset_closedBall ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have wave := physical_iff.mpr (D.q.curve (meet hP) (meet hR) hin)
  obtain ⟨out,hT⟩ := B.outgoing (small hU) (wave.size (small hP) (small hR)) a.1
  have sub := small.trans B.subset
  have large := B.simple.trans D.u.physical
  obtain ⟨edge,l,r⟩ := edge_of_physical D (large (sub hU)) (large hT) hin out
  exact ⟨wave,out,hT,l,r,edge,
    B.eq_iff (sub hU) (sub hP) (sub hR) hT wave out,
    B.growth (sub hU) (sub hP) (sub hR) hT wave out,
    B.twice (sub hU) (sub hP) (sub hR) hT wave out⟩

variable {B : MixedFront.Box D.u} {F : Scene ℕ} {f : Data} {p : ℕ × ℕ}

/-- Allocate the first name strictly above the old scene, also for an empty scene. -/
def first (F : Scene ℕ) : ℕ := F.labels.sup id + 1

theorem lt_first {i : ℕ} (hi : i ∈ F.labels) : i < first F :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)

def labels (F : Scene ℕ) (T R : State) :=
  if T = R then [first F] else [first F, first F + 1]

/-- Only the entries at the new names are read by the splice. -/
def data (F : Scene ℕ) (U T R : State) (a : Family × ℝ) : Data :=
  fun i => if i = first F then ⟨U,T,some a⟩ else ⟨T,R,none⟩

@[simp] theorem physical (F : Scene ℕ) (U T R : State) (a : Family × ℝ) :
    data F U T R a (first F) = ⟨U,T,some a⟩ := ite_eq_left rfl

@[simp] theorem residual (F : Scene ℕ) (U T R : State) (a : Family × ℝ) :
    data F U T R a (first F + 1) = ⟨T,R,none⟩ := ite_eq_right (Nat.succ_ne_self _)

theorem fresh (F : Scene ℕ) (T R : State) : ∀ i ∈ labels F T R, i ∉ F.labels := by
  intro i hi old
  have lt := lt_first old
  unfold labels at hi
  split at hi <;> simp at hi <;> omega

private theorem single (g : Data) (i : ℕ) : Chain g (g i).left [i] (g i).right :=
  .cons (.nil _)

theorem chain (F : Scene ℕ) (U T R : State) (a : Family × ℝ) :
    Chain (data F U T R a) U (labels F T R) R := by
  have one : Chain (data F U T R a) U [first F] T := by
    simpa only [physical] using single (data F U T R a) (first F)
  unfold labels
  split
  · subst R
    exact one
  · have two : Chain (data F U T R a) T [first F + 1] R := by
      simpa only [residual] using single (data F U T R a) (first F + 1)
    exact one.append two

namespace Transmission

theorem faster (h : Transmission D B δ U P R a T) (hc : m.J ≤ c) :
    LaunchSpeeds.Front.nominal G ⟨0,U,T,a⟩ < c := by
  have fits := LaunchSpeeds.nominal_fits (f := ⟨0,U,T,a⟩) h.edge
    (D.bounds.strict _ h.left _ h.right)
  exact ((fits.band D.bounds h.left h.right).upper (zero_lt_one.trans_le m.one)).trans_le hc

theorem fits (h : Transmission D B δ U P R a T) (F : Scene ℕ) (c : ℝ) :
    ∀ i ∈ labels F T R, (data F U T R a i).Fits G c (nominal G c (data F U T R a) i) := by
  have fit := LaunchSpeeds.nominal_fits (f := ⟨0,U,T,a⟩) h.edge
    (D.bounds.strict _ h.left _ h.right)
  unfold labels
  split <;> simp [nominal,Entry.nominal,Entry.Fits,fit]

/-- The optional form also covers a zero input jump. -/
theorem packet (F : Scene ℕ) (f : Data) (p : ℕ × ℕ)
    (h : Transmission D B (2*ε) (f p.1).left P (f p.2).right a T) (hc : m.J ≤ c) :
    Packet G b c ε F f p (data F (f p.1).left T (f p.2).right a)
      (labels F T (f p.2).right) := by
  refine ⟨fresh _ _ _,?_,chain _ _ _ _ _,?_,?_⟩
  · unfold labels
    split <;> simp
  · unfold labels
    split <;> simp [Entry.Legal,h.edge]
    assumption
  · unfold labels
    split <;> simp [nominal,Entry.nominal,h.faster hc]

end Transmission

/-- A legal residual always survives, so the row interface uses both names. -/
def names (F : Scene ℕ) := [first F, first F + 1]

def output (D : FirstStep.Box m) (F : Scene ℕ) (f : Data) (p : ℕ × ℕ) (a : Family × ℝ) :=
  data F (f p.1).left (point D (f p.1).left a) (f p.2).right a

structure Replacement (D : FirstStep.Box m) (B : MixedFront.Box D.u) (c ε : ℝ)
    (F : Scene ℕ) (f : Data) (p : ℕ × ℕ) (a : Family × ℝ) : Prop where
  transmission : Transmission D B (2*ε) (f p.1).left (f p.2).left (f p.2).right a
    (point D (f p.1).left a)
  persists : point D (f p.1).left a ≠ (f p.2).right
  packet : Packet G b c ε F f p (output D F f p a) (names F)
  fits : ∀ i ∈ names F, (output D F f p a i).Fits G c (nominal G c (output D F f p a) i)
  inside : ∀ i ∈ names F, (output D F f p a i).left ∈ closedBall b D.d ∧
    (output D F f p a i).right ∈ closedBall b D.d
  signed : (output D F f p a (first F)).strength = F.σ p.2
  growth : (output D F f p a (first F + 1)).strength ≤ (1 + B.K * |F.σ p.2|) * F.σ p.1

/-- Read a mixed pair in spatial order. Only membership and the shared
middle trace are needed from the geometry of the meeting. -/
theorem of_row (D : FirstStep.Box m) (B : MixedFront.Box D.u) {s : Pending}
    (row : StateRow G b c ε F s f) (small : Inside (closedBall b (radius D B)) F f)
    (hc : m.J ≤ c) (p : ℕ × ℕ) (hi : p.1 ∈ F.labels) (hj : p.2 ∈ F.labels)
    (link : (f p.1).right = (f p.2).left)
    (one : (f p.1).kind = none) (two : (f p.2).kind = some a) :
    Replacement D B c ε F f p a := by
  have jump : (f p.1).left ≠ (f p.2).left := by
    simpa only [Entry.Legal,one,link] using row.legal _ hi
  have edge : Edge G b (2*ε) (f p.2).left a (f p.2).right := by
    simpa only [Entry.Legal,two] using row.legal _ hj
  obtain ⟨hP,hR⟩ := small _ hj
  have h := resolve D B (small _ hi).1 hP hR edge
  have live := mt h.eq_iff.mp jump
  have eq : labels F (point D (f p.1).left a) (f p.2).right = names F := ite_eq_right live
  refine ⟨h,live,?_,?_,?_,?_,?_⟩
  · rw [← eq]
    exact h.packet F f p hc
  · rw [← eq]
    exact h.fits F c
  · have right : (f p.2).right ∈ closedBall b D.d :=
      closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _)) hR
    simp [names,output]
    exact ⟨⟨h.left,h.right⟩,h.right,right⟩
  · rw [row.strength _ hj]
    simp [output,Entry.strength,two]
  · rw [row.strength _ hi,row.strength _ hj]
    simpa only [output,residual,Entry.strength,one,two,link] using h.growth

/-- The signed strength and residual estimate at the two new scene labels. -/
theorem Replacement.result_spec (h : Replacement D B c ε F f p a) :
    let H := result G c F p (output D F f p a) (names F)
    let i := first F
    i ∈ H.labels ∧ i + 1 ∈ H.labels ∧
    H.σ i = F.σ p.2 ∧ 0 < H.σ (i + 1) ∧
    H.σ (i + 1) ≤ (1 + B.K * |F.σ p.2|) * F.σ p.1 ∧
    H.speed i < H.speed (i + 1) ∧ H.speed (i + 1) = c := by
  have hi : first F ∈ names F := List.mem_cons_self
  have hj : first F + 1 ∈ names F := List.mem_cons_of_mem _ List.mem_cons_self
  simp only [result,replace,hi,hj,ite_true]
  refine ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hi),
    Finset.mem_union_right _ (List.mem_toFinset.mpr hj),h.signed,?_,h.growth,?_,?_⟩
  · simpa only [output,residual,Entry.strength] using dist_pos.mpr h.persists
  · simpa [names] using h.packet.ordered
  · simp [nominal,output,Entry.nominal]

end Mixed
end Cycle
end PeriodicEuler
end
end
