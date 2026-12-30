-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.BinarySolver
public import PeriodicEuler.ContactAxes

@[expose] public section
noncomputable section
open Metric Set Filter
open scoped Topology
namespace PeriodicEuler
namespace PhysicalEvents
open PhysicalTimes Interaction PhysicalCubic SingleSolver ContactInteraction
open UnitInteractions (Event)
open PrefixLink (Resolution)

variable {G : Gas} {base a b c : State} {m : GasSolver G base} {x k : ℝ}

/-- One input radius, output chart, and interaction constant for
both orientations of all accurate and simplified binary events. -/
structure Box (m : GasSolver G base) extends TwoSounds.Box m where
  B : ℝ
  one : 1 ≤ B
  axes : 4 * m.L * B ^ 2 ≤ L
  short : Laws m (closedBall base d) (2 * d) B (pressure base)

theorem exists_joint (m : GasSolver G base) : Nonempty (Box m) := by
  have gas := m.estimates.regular base (mem_closedBall_self m.positive.le)
  obtain ⟨a,ha,K,_,contact⟩ := ContactPotential.oriented gas
  obtain ⟨b,hb,hrec,_⟩ := SingleSolver.exists_radii m
  obtain ⟨s,hs,hm,H,hH,laws⟩ := PhysicalCubic.uniform m
  let L := max (max H K) (4 * m.L * H ^ 2)
  have hL : 1 ≤ L := hH.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hp := zero_lt_one.trans_le hL
  let d := min b (min a (min (s / 2) (1 / (84 * L ^ 2))))
  have hd : 0 < d := lt_min hb.1 (lt_min ha (lt_min (half_pos hs) (by positivity)))
  have ⟨db,da,ds,dl⟩ : d ≤ b ∧ d ≤ a ∧ d ≤ s / 2 ∧ d ≤ 1 / (84 * L ^ 2) := by
    simp only [← le_min_iff]
    exact le_rfl
  have hδ : 2 * d ≤ s := by linarith only [ds]
  have sub := closedBall_subset_closedBall (x := base) da
  have recSub := closedBall_subset_closedBall (x := base) db
  have ds' : d ≤ s := by linarith only [hδ,hd]
  obtain ⟨t,ht,hfan⟩ := fan_radius m hd
  have small := closedBall_subset_closedBall (x := base) (min_le_left t (d / 2))
  have hHL : H ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hKL : K ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨p⟩ := laws _ _ hδ le_rfl _ (mem_closedBall_self hs.le) _ (closedBall_subset_closedBall ds') (convex_closedBall _ _)
  refine ⟨⟨⟨min t (d / 2),lt_min ht.1 (half_pos hd),d,?_,ds'.trans hm,L,
    ⟨hL,by positivity,?_⟩,?_,?_,fun _ hU _ hR => hrec _ (recSub hU) _ (recSub hR),
    fun _ hU _ hR => hfan _ (small hU) _ (small hR)⟩,H,hH,le_max_right _ _,p⟩⟩
  · linarith only [min_le_right t (d / 2)]
  · have h := (le_div_iff₀ (by positivity : 0 < 84 * L ^ 2)).mp dl
    linarith only [h]
  · intro U hU
    have h₀ : pressure U ∈ closedBall (pressure base) d := by
      simp only [mem_closedBall,Prod.dist_eq,max_le_iff] at hU
      exact hU.2.1
    exact laws _ _ hδ hHL _ (closedBall_subset_closedBall ds' h₀)
      _ (closedBall_subset_closedBall ds') (convex_closedBall _ _)
  · intro U hU A hA B hB
    exact contact _ _ hKL U (sub hU) A (sub hA) B (sub hB)

namespace Box

variable (p : Box m)


theorem sample : closedBall base p.radius ⊆ closedBall base m.radius :=
  p.toBox.subset.trans (closedBall_subset_closedBall p.inside)

theorem w_contact (ha : a ∈ closedBall base p.radius) (hb : b ∈ closedBall base p.radius)
    (hc : c ∈ closedBall base p.radius) (hw : a = wStart m.curves (x,b)) (hk : Jump b c k) :
    Resolution (closedBall base p.d) (2*p.d) p.L (wEvent m.F a c x k) := by
  have h₁ := p.toBox.subset ha
  have h₂ := p.toBox.subset hb
  have h₃ := p.toBox.subset hc
  have zero := ((p.recovers _ h₁ _ h₂).w hw.symm).1
  have contact := ((p.recovers _ h₂ _ h₃).contact hk.vel hk.press).1
  have f := p.fan a ha c hc
  have hl : Jump (zTrace m a c) (wTrace m a c) (m.F.k a c) :=
    ⟨f.velocity_eq,f.pressure_eq,f.k.symm⟩
  obtain ⟨law⟩ := p.laws a h₁
  obtain ⟨_,inc⟩ := law.w_pair h₁ h₂ hw
  obtain ⟨_,out⟩ := law.w_pair f.w_mem f.right_mem (σ := m.F.β a c) rfl
  obtain ⟨_,ref⟩ := law.z_pair f.left_mem f.z_mem (σ := m.F.α a c) rfl
  have size := (p.short.w_pair h₁ h₂ hw).2.dist
  have axes := m.sampling.z.axes_sound_contact (p.sample ha) (p.sample hb) (p.sample hc)
    zero contact (x := x) p.one (by rwa [dist_comm]) (hk.dist_eq.le.trans
      (le_mul_of_one_le_left (abs_nonneg _) p.one)) p.axes
  refine .accurate (.contact rfl rfl ⟨law.sw,law.sz,a,wTrace m a c,a,h₁,f.w_mem,h₁,
    ?_,axes,?_,?_,?_⟩)
  · have small := ContactInteraction.Jump.small hk hb hc
    have hx : |x| ≤ 2 * p.radius := by
      rw [← inc.velocity,← Real.dist_eq]
      exact ((le_max_left _ _).trans ((dist_triangle_right b a base).trans (add_le_add hb ha))).trans_eq (two_mul _).symm
    change |x| + |k| ≤ 2 * p.d
    linarith only [small,hx,p.size]
  · change x = m.F.β a c + m.F.α a c
    linarith only [inc.velocity,hk.vel,ref.velocity,hl.vel,out.velocity]
  · change k + law.sw.jump x a = m.F.k a c + law.sw.jump (m.F.β a c) (wTrace m a c) +
      law.sz.jump (m.F.α a c) a
    linarith only [inc.entropy,hk.ent,ref.entropy,hl.ent,out.entropy]
  · change dist a (wTrace m a c) ≤ p.L * (|k| + |m.F.α a c| + |m.F.k a c|)
    refine (dist_triangle a (zTrace m a c) (wTrace m a c)).trans ?_
    rw [dist_comm a (zTrace m a c),hl.dist_eq,mul_add,mul_add]
    exact add_le_add (ref.dist.trans (le_add_of_nonneg_left
      (mul_nonneg p.scale.pos (abs_nonneg _)))) (le_mul_of_one_le_left (abs_nonneg _) p.scale.one)

theorem contact_z (ha : a ∈ closedBall base p.radius) (hb : b ∈ closedBall base p.radius)
    (hc : c ∈ closedBall base p.radius) (hk : Jump a b k) (hz : c = zEnd m.curves (x,b)) :
    Resolution (closedBall base p.d) (2*p.d) p.L (zEvent m.F a c x k) := by
  have h₁ := p.toBox.subset ha
  have h₂ := p.toBox.subset hb
  have h₃ := p.toBox.subset hc
  have zero := ((p.recovers _ h₂ _ h₃).z hz.symm).2.1
  have contact := ((p.recovers _ h₁ _ h₂).contact hk.vel hk.press).2.1
  have f := p.fan a ha c hc
  have hl : Jump (zTrace m a c) (wTrace m a c) (m.F.k a c) :=
    ⟨f.velocity_eq,f.pressure_eq,f.k.symm⟩
  obtain ⟨law⟩ := p.laws a h₁
  obtain ⟨_,inc⟩ := law.z_pair h₂ h₃ hz
  obtain ⟨_,out⟩ := law.z_pair f.left_mem f.z_mem (σ := m.F.α a c) rfl
  obtain ⟨_,ref⟩ := law.w_pair f.w_mem f.right_mem (σ := m.F.β a c) rfl
  have size := (p.short.z_pair h₂ h₃ hz).2.dist
  have axes := m.sampling.w.axes_contact_sound (p.sample ha) (p.sample hb) (p.sample hc)
    contact zero p.one (hk.dist_eq.le.trans (le_mul_of_one_le_left (abs_nonneg _) p.one))
    (x := x) (by rwa [dist_comm]) p.axes
  refine .accurate (.contact rfl rfl ⟨law.sz,law.sw,b,a,wTrace m a c,h₂,h₁,f.w_mem,
    ?_,axes,?_,?_,?_⟩)
  · have small := hk.small ha hb
    have hx : |x| ≤ 2 * p.radius := by
      rw [← inc.velocity,← Real.dist_eq]
      exact ((le_max_left _ _).trans ((dist_triangle_right c b base).trans (add_le_add hc hb))).trans_eq (two_mul _).symm
    change |x| + |k| ≤ 2 * p.d
    linarith only [small,hx,p.size]
  · change x = m.F.α a c + m.F.β a c
    linarith only [hk.vel,inc.velocity,out.velocity,hl.vel,ref.velocity]
  · change k + law.sz.jump x b = m.F.k a c + law.sz.jump (m.F.α a c) a +
      law.sw.jump (m.F.β a c) (wTrace m a c)
    linarith only [hk.ent,inc.entropy,out.entropy,hl.ent,ref.entropy]
  · change dist b a ≤ p.L * (|k| + |m.F.β a c| + |m.F.k a c|)
    rw [dist_comm,hk.dist_eq]
    exact (le_mul_of_one_le_left (abs_nonneg _) p.scale.one).trans
      (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (abs_nonneg _)).trans
        (le_add_of_nonneg_right (abs_nonneg _))) p.scale.pos)

/-- Physical transitions. The simplified solver superposes incoming
strengths and leaves the signed contact unchanged. -/
inductive Reads (m : GasSolver G base) (a b c : State) : Event → Prop where
  | contact {e} (h : ContactInteraction.Incoming m a b c e) : Reads m a b c e
  | sound {fast : Bool} {x y z : ℝ} (h : TwoSounds.Incoming m a b c fast x y z) :
      Reads m a b c (TwoSounds.solverEvent m.F a c fast x y z)
  | simplified {e : Event}
      (binary : (e.y = 0 ∧ e.z = 0) ∨ (e.y = 0 ∧ e.k = 0) ∨ (e.z = 0 ∧ e.k = 0))
      (u : e.u = e.x + e.y) (v : e.v = e.z) (out : e.l = e.k) : Reads m a b c e

theorem resolve (ha : a ∈ closedBall base p.radius) (hb : b ∈ closedBall base p.radius)
    (hc : c ∈ closedBall base p.radius) {e : Event} (read : Reads m a b c e) :
    Resolution (closedBall base p.d) (2*p.d) p.L e := by
  cases read with
  | contact input =>
    cases input with
    | w_contact hw hk => exact p.w_contact ha hb hc hw hk
    | contact_z hk hz => exact p.contact_z ha hb hc hk hz
  | sound input => exact p.toBox.accurate ha hb hc input
  | simplified binary u v out => exact .simplified binary u v out

end Box
end PhysicalEvents
end PeriodicEuler
end
end
