-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PhysicalCubic
public import PeriodicEuler.SingleSolver
public import PeriodicEuler.Sampling
public import PeriodicEuler.Interaction

@[expose] public section
noncomputable section
open Set Metric
namespace PeriodicEuler
namespace ContactInteraction
open Interaction PhysicalCubic PhysicalTimes UnitInteractions SingleSolver

set_option autoImplicit false

/-! # Lemma 2.1(i) for the physical solver

The incoming middle state separates the two jumps in the sampling
estimate. Only the reflected component uses that estimate. The entropy
calculation uses the same left-state cubic for the incident and transmitted waves. -/

variable {B L δ C x k u v l : ℝ} {Ω : Set State} {U V W : State}

/-- Use the measured reflection bound directly. The transmitted strength
is already in the chart, so the two incident sizes may be bounded separately.
B controls the cubics and L also covers the reflection coefficient. -/
theorem estimate (s t : Cubic Ω δ B) (h : Scale L δ) (hB : B ≤ L)
    (hU : U ∈ Ω) (hV : V ∈ Ω) (hW : W ∈ Ω)
    (hx : |x| ≤ δ) (hk : |k| ≤ δ) (huδ : |u| ≤ δ)
    (hv : |v| ≤ L * |k * x|) (vel : x = u + v)
    (ent : k + s.jump x U = l + s.jump u V + t.jump v W)
    (shift : dist U V ≤ L * (|k| + |v| + |l|)) :
    |u - x| + |v| ≤ 2 * L * |k * x| ∧ |l - k| ≤ 40 * L ^ 2 * |k| * |x| ^ 3 := by
  have hL := h.pos
  have hb : 0 ≤ B := (abs_nonneg _).trans (s.bound (0,U) ⟨⟨le_rfl,h.nonneg⟩,hU⟩)
  have hu : |u - x| = |v| := by rw [vel, sub_add_cancel_left, abs_neg]
  refine ⟨by linarith only [hu, hv], ?_⟩
  rw [abs_mul] at hv
  have hvx : |v| ≤ |x| := by
    linarith only [hv, mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hk hL).trans h.scaled) (abs_nonneg x)]
  have hvk : |v| ≤ |k| := by
    linarith only [hv, mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hx hL).trans h.scaled) (abs_nonneg k)]
  have hu' : |u| ≤ |x| + |v| := by
    rw [show u = x - v by linarith only [vel]]
    exact abs_sub _ _
  have hd : dist U V ≤ L * (3 * |k| + |l - k|) := by
    refine shift.trans (mul_le_mul_of_nonneg_left ?_ hL)
    linarith only [hvk, abs_sub_abs_le_abs_sub l k]
  have hs : |s.jump x U - s.jump x V| ≤ L * |x| ^ 3 * (L * (3 * |k| + |l - k|)) :=
    (s.state hx hU hV).trans (mul_le_mul (mul_le_mul_of_nonneg_right hB (by positivity))
      hd dist_nonneg (by positivity))
  have ht : |s.jump x V - s.jump u V| ≤
      4 * L * (2 * |x|) ^ 2 * (L * (|k| * |x|)) := by
    have hr : 2 * |x| ≤ 1 := by linarith only [hx, h.radius]
    refine (s.strength hb hr (by linarith only [abs_nonneg x])
      (by linarith only [hu', hvx]) hx huδ hV).trans ?_
    rw [abs_sub_comm x u, hu]
    exact mul_le_mul (by gcongr) hv (abs_nonneg _) (by positivity)
  have hw : |t.jump v W| ≤ L * (|x| ^ 2 * (L * (|k| * |x|))) := by
    refine (t.size (hvx.trans hx) hW).trans (mul_le_mul hB ?_ (by positivity) hL)
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg v) hvx 2) hv (abs_nonneg _) (sq_nonneg _)
  have he : |l - k| ≤ |s.jump x U - s.jump x V| +
      |s.jump x V - s.jump u V| + |t.jump v W| := by
    rw [show l - k = s.jump x U - s.jump u V - t.jump v W by linarith only [ent]]
    exact (abs_sub _ _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
  have hδ := mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg x) hx 3).trans h.cube)
    (by positivity : 0 ≤ L ^ 2 * |l - k|)
  have htotal : |l - k| ≤ 20 * L ^ 2 * |k| * |x| ^ 3 + 21 * L ^ 2 * δ * |l - k| := by
    linarith only [he, hs, ht, hw, hδ, mul_nonneg (mul_nonneg (sq_nonneg L) h.nonneg)
      (abs_nonneg (l - k))]
  linarith only [h.absorb (abs_nonneg _) htotal]

variable {G : Gas} {base a b c : State} {m : GasSolver G base} {d : ℝ}

/-- Left-to-right contact with signed entropy jump k. -/
structure Jump (a b : State) (k : ℝ) : Prop where
  vel : velocity a = velocity b
  press : pressure a = pressure b
  ent : entropy b - entropy a = k

theorem Jump.dist_eq (h : Jump a b k) : dist a b = |k| := by
  rw [dist_comm, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  change max |velocity b - velocity a| (max |pressure b - pressure a| |entropy b - entropy a|) = _
  simp [h.vel, h.press, h.ent]

theorem Jump.small (h : Jump a b k) (ha : a ∈ closedBall base d) (hb : b ∈ closedBall base d) :
    |k| ≤ 2 * d := by
  rw [← h.dist_eq, two_mul]
  exact (dist_triangle_right a b base).trans (add_le_add ha hb)

/-- In both orders u is transmitted and v is reflected. -/
def wEvent (F : RiemannSolver) (a c : State) (x k : ℝ) : Event :=
  ⟨x, 0, 0, k, F.β a c, F.α a c, F.k a c⟩

def zEvent (F : RiemannSolver) (a c : State) (x k : ℝ) : Event :=
  ⟨x, 0, 0, k, F.α a c, F.β a c, F.k a c⟩

private theorem solver_of_bounds (h : Scale L δ) (hC : 40 * L ^ 2 ≤ C)
    (bounds : |u - x| + |v| ≤ 2 * L * |k * x| ∧ |l - k| ≤ 40 * L ^ 2 * |k| * |x| ^ 3) :
    Event.Solver C ⟨x, 0, 0, k, u, v, l⟩ := by
  refine .contact rfl rfl (bounds.1.trans ?_) (bounds.2.trans ?_)
  · exact mul_le_mul_of_nonneg_right (by linarith only [h.sq, sq_nonneg L, hC]) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (abs_nonneg _)) (by positivity)

/-- Small input pairs and a larger chart for the two outgoing traces. -/
structure Box (m : GasSolver G base) where
  radius : ℝ
  positive : 0 < radius
  d : ℝ
  le : radius ≤ d
  inside : d ≤ m.radius
  B : ℝ
  L : ℝ
  scale : Scale L (2 * d)
  bound : B ≤ L
  reflect : m.L * B ≤ L
  laws : Laws m (closedBall base d) (2 * d) B (pressure base)
  recovers : ∀ a ∈ closedBall base radius, ∀ b ∈ closedBall base radius, Recovers m a b
  fan : ∀ a ∈ closedBall base radius, ∀ c ∈ closedBall base radius,
    Fan m (closedBall base d) a c

/-- A single radius and constant for both orders, including when a wave
vanishes. The state displacement costs B and the join estimate costs m.L
times that displacement, so choose L before shrinking the chart. -/
theorem exists_box (m : GasSolver G base) : Nonempty (Box m) := by
  obtain ⟨s,hs,hm,B,hB,laws⟩ := PhysicalCubic.uniform m
  let L := max B (m.L * B)
  have hL : 1 ≤ L := hB.trans (le_max_left _ _)
  have pos := zero_lt_one.trans_le hL
  let d := min (s / 2) (1 / (84 * L ^ 2))
  have hd : 0 < d := lt_min (half_pos hs) (by positivity)
  have hδ : 2 * d ≤ s := by linarith only [show d ≤ s / 2 from min_le_left _ _]
  have ds : d ≤ s := by linarith only [hd,hδ]
  have scale : Scale L (2 * d) := by
    refine ⟨hL,by positivity,?_⟩
    have h := (le_div_iff₀ (by positivity : 0 < 84 * L ^ 2)).mp
      (show d ≤ 1 / (84 * L ^ 2) from min_le_right _ _)
    linarith only [h]
  obtain ⟨law⟩ := laws _ _ hδ le_rfl _ (mem_closedBall_self hs.le) _
    (closedBall_subset_closedBall ds) (convex_closedBall _ _)
  obtain ⟨r,hr,hrec,_⟩ := SingleSolver.exists_radii m
  obtain ⟨t,ht,hfan⟩ := fan_radius m hd
  have sub := closedBall_subset_closedBall (x := base) (min_le_left r t)
  have sub' := closedBall_subset_closedBall (x := base) (min_le_right r t)
  exact ⟨⟨min r t,lt_min hr.1 ht.1,d,(min_le_right r t).trans ht.2.le,ds.trans hm,
    B,L,scale,le_max_left _ _,le_max_right _ _,law,
    fun _ ha _ hb => hrec _ (sub ha) _ (sub hb),
    fun _ ha _ hc => hfan _ (sub' ha) _ (sub' hc)⟩⟩

namespace Box

variable (D : Box m)

theorem subset : closedBall base D.radius ⊆ closedBall base D.d :=
  closedBall_subset_closedBall D.le

theorem sample : closedBall base D.radius ⊆ closedBall base m.radius :=
  D.subset.trans (closedBall_subset_closedBall D.inside)

/-- A w wave followed by a contact. Apply join to α at the incoming
middle state b. The transmitted w wave starts after the outgoing contact. -/
theorem w_contact_estimate
    (ha : a ∈ closedBall base D.radius) (hb : b ∈ closedBall base D.radius)
    (hc : c ∈ closedBall base D.radius) (hw : a = wStart m.curves (x,b))
    (hk : Jump b c k) :
    |m.F.β a c - x| + |m.F.α a c| ≤ 2 * D.L * |k * x| ∧
    |m.F.k a c - k| ≤ 40 * D.L ^ 2 * |k| * |x| ^ 3 := by
  have zero := ((D.recovers a ha b hb).w hw.symm).1
  have contact := ((D.recovers b hb c hc).contact hk.vel hk.press).1
  have f := D.fan a ha c hc
  have hl : Jump (zTrace m a c) (wTrace m a c) (m.F.k a c) :=
    ⟨f.velocity_eq, f.pressure_eq, f.k.symm⟩
  obtain ⟨hx,inc⟩ := D.laws.w_pair (D.subset ha) (D.subset hb) hw
  obtain ⟨hu,out⟩ := D.laws.w_pair f.w_mem f.right_mem (σ := m.F.β a c) rfl
  obtain ⟨_,ref⟩ := D.laws.z_pair f.left_mem f.z_mem (σ := m.F.α a c) rfl
  have hv : |m.F.α a c| ≤ D.L * |k * x| := by
    have hj := m.sampling.z.join (D.sample ha) (D.sample hb) (D.sample hc)
    simp only [Function.uncurry, zero, contact, add_zero,
      sub_zero, hk.dist_eq, dist_comm a b] at hj
    calc
      _ ≤ m.L * (D.B * |x|) * |k| := hj.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left inc.dist m.sampling.z.nonneg) (abs_nonneg _))
      _ = m.L * D.B * |k * x| := by rw [abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right D.reflect (abs_nonneg _)
  refine estimate D.laws.sw D.laws.sz D.scale D.bound f.left_mem f.w_mem f.left_mem
    hx (hk.small (D.subset hb) (D.subset hc)) hu hv ?_ ?_ ?_
  · linarith only [inc.velocity, hk.vel, ref.velocity, hl.vel, out.velocity]
  · linarith only [inc.entropy, hk.ent, ref.entropy, hl.ent, out.entropy]
  · refine (dist_triangle a (zTrace m a c) (wTrace m a c)).trans ?_
    rw [dist_comm a (zTrace m a c), hl.dist_eq, mul_add, mul_add]
    have h₁ := ref.dist.trans (mul_le_mul_of_nonneg_right D.bound (abs_nonneg _))
    have h₂ := le_mul_of_one_le_left (abs_nonneg (m.F.k a c)) D.scale.one
    exact add_le_add (h₁.trans (le_add_of_nonneg_left (mul_nonneg D.scale.pos
      (abs_nonneg _)))) h₂

/-- A contact followed by a z wave. Join β at b. The left states for
the incident and transmitted z waves differ by exactly the contact. -/
theorem contact_z_estimate
    (ha : a ∈ closedBall base D.radius) (hb : b ∈ closedBall base D.radius)
    (hc : c ∈ closedBall base D.radius) (hk : Jump a b k)
    (hz : c = zEnd m.curves (x,b)) :
    |m.F.α a c - x| + |m.F.β a c| ≤ 2 * D.L * |k * x| ∧
    |m.F.k a c - k| ≤ 40 * D.L ^ 2 * |k| * |x| ^ 3 := by
  have zero := ((D.recovers b hb c hc).z hz.symm).2.1
  have contact := ((D.recovers a ha b hb).contact hk.vel hk.press).2.1
  have f := D.fan a ha c hc
  have hl : Jump (zTrace m a c) (wTrace m a c) (m.F.k a c) :=
    ⟨f.velocity_eq, f.pressure_eq, f.k.symm⟩
  obtain ⟨hx,inc⟩ := D.laws.z_pair (D.subset hb) (D.subset hc) hz
  obtain ⟨hu,out⟩ := D.laws.z_pair f.left_mem f.z_mem (σ := m.F.α a c) rfl
  obtain ⟨_,ref⟩ := D.laws.w_pair f.w_mem f.right_mem (σ := m.F.β a c) rfl
  have hv : |m.F.β a c| ≤ D.L * |k * x| := by
    have hj := m.sampling.w.join (D.sample ha) (D.sample hb) (D.sample hc)
    simp only [Function.uncurry, zero, contact, add_zero,
      sub_zero, hk.dist_eq, dist_comm b c] at hj
    calc
      _ ≤ m.L * |k| * (D.B * |x|) := hj.trans (mul_le_mul_of_nonneg_left inc.dist
        (mul_nonneg m.sampling.w.nonneg (abs_nonneg _)))
      _ = m.L * D.B * |k * x| := by rw [abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right D.reflect (abs_nonneg _)
  refine estimate D.laws.sz D.laws.sw D.scale D.bound (D.subset hb) f.left_mem f.w_mem
    hx (hk.small (D.subset ha) (D.subset hb)) hu hv ?_ ?_ ?_
  · linarith only [hk.vel, inc.velocity, out.velocity, hl.vel, ref.velocity]
  · linarith only [hk.ent, inc.entropy, out.entropy, hl.ent, ref.entropy]
  · rw [dist_comm, hk.dist_eq]
    exact (le_mul_of_one_le_left (abs_nonneg _) D.scale.one).trans
      (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (abs_nonneg _)).trans
        (le_add_of_nonneg_right (abs_nonneg _))) D.scale.pos)

/-- Lemma 2.1(i) in the event coordinates of the unit-time estimates. -/
theorem w_contact (hC : 40 * D.L ^ 2 ≤ C)
    (ha : a ∈ closedBall base D.radius) (hb : b ∈ closedBall base D.radius)
    (hc : c ∈ closedBall base D.radius) (hw : a = wStart m.curves (x,b))
    (hk : Jump b c k) : Event.Solver C (wEvent m.F a c x k) :=
  solver_of_bounds D.scale hC (D.w_contact_estimate ha hb hc hw hk)

theorem contact_z (hC : 40 * D.L ^ 2 ≤ C)
    (ha : a ∈ closedBall base D.radius) (hb : b ∈ closedBall base D.radius)
    (hc : c ∈ closedBall base D.radius) (hk : Jump a b k)
    (hz : c = zEnd m.curves (x,b)) : Event.Solver C (zEvent m.F a c x k) :=
  solver_of_bounds D.scale hC (D.contact_z_estimate ha hb hc hk hz)

end Box

/-- Both physical orders, with the event determined by the incoming
strengths and the Riemann problem between the outer states. -/
inductive Incoming (m : GasSolver G base) (a b c : State) : Event → Prop where
  | w_contact {x k : ℝ} (hw : a = wStart m.curves (x,b)) (hk : Jump b c k) :
      Incoming m a b c (wEvent m.F a c x k)
  | contact_z {x k : ℝ} (hk : Jump a b k) (hz : c = zEnd m.curves (x,b)) :
      Incoming m a b c (zEvent m.F a c x k)

/-- The input radius and the lower bound on C depend only on the gas
solver. All strengths and both outgoing contact traces are controlled
by the three incoming states. -/
theorem uniform (m : GasSolver G base) :
    ∃ r > 0, r ≤ m.radius ∧ ∃ K ≥ (1 : ℝ), ∀ C ≥ K,
      ∀ a ∈ closedBall base r, ∀ b ∈ closedBall base r, ∀ c ∈ closedBall base r,
      ∀ e, Incoming m a b c e → Event.Solver C e := by
  obtain ⟨D⟩ := exists_box m
  refine ⟨D.radius, D.positive, D.le.trans D.inside, 40 * D.L ^ 2,
    by linarith only [D.scale.one,D.scale.sq], ?_⟩
  intro C hC a ha b hb c hc e hin
  cases hin with
  | w_contact hw hk => exact D.w_contact hC ha hb hc hw hk
  | contact_z hk hz => exact D.contact_z hC ha hb hc hk hz

end ContactInteraction
end PeriodicEuler
end
end
