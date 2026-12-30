-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.ShortGeometry
public import PeriodicEuler.SlabSegments

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PeriodicEuler
set_option autoImplicit false

namespace Backward.Slab

/-- With forward time origin s and right cut r, test the gap in the original
finite diagram. The same integer translation is used along the entire curve. -/
def ForwardAt (D : Slab) (s r : ℝ) (k : ℤ) (y : ℝ → ℝ) (v V : ℝ) : Prop :=
  ((∀ g ∈ D.fs, y v - k ≠ g.pos (r - (v-s))) ∧
    V = sound D.c D.fs (r - (v-s)) (y v - k)) ∨
  ∃ g ∈ D.fs, g.kind = .rare ∧ V = g.v ∧
    y =ᶠ[𝓝 v] fun u => g.pos (r - (u-s)) + k

private theorem forward (D : Slab) {s r v : ℝ} {k : ℤ} {y f : ℝ → ℝ}
    (reg : Regular D.c D.fs f (r - (v-s)))
    (eq : y =ᶠ[𝓝 v] fun u => f (r - (u-s)) + k) :
    ∃ c V : ℝ, y =ᶠ[𝓝 v] (fun u => c + V*u) ∧ D.ForwardAt s r k y v V := by
  have rev : Continuous (fun u : ℝ => r - (u-s)) :=
    continuous_const.sub (continuous_id.sub continuous_const)
  have at_v : y v - k = f (r - (v-s)) := by rw [eq.eq_of_nhds, add_sub_cancel_right]
  rcases reg with ⟨gap, a, line⟩ | ⟨g, hg, rare, line⟩
  · let V := sound D.c D.fs (r - (v-s)) (f (r - (v-s)))
    refine ⟨a - V*(r+s) + k, V, ?_, Or.inl ?_⟩
    · filter_upwards [eq, (rev.tendsto v).eventually line] with u hu he
      change f (r - (u-s)) = a - V*(r - (u-s)) at he
      rw [hu, he]
      ring
    rw [at_v]
    exact ⟨gap, rfl⟩
  · have ride : y =ᶠ[𝓝 v] fun u => g.pos (r - (u-s)) + k := by
      filter_upwards [eq, (rev.tendsto v).eventually line] with u hu he
      exact hu.trans (congrArg (fun a : ℝ => a + k) he)
    refine ⟨g.x - g.v*(r+s) + k, g.v, ?_, Or.inr ⟨g, hg, rare, rfl, ride⟩⟩
    filter_upwards [ride] with u hu
    rw [hu, Front.pos]
    ring

end Backward.Slab

namespace Cycle.Driver.End
open Backward AssignedStrips

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {a b l r s v : ℝ}

namespace Cell.Lift

variable {c : Cell z l r} {w : Bool} (Q : c.Lift w) {g : Front}

private theorem solver_ball (d : Driver m p j) :
    closedBall base d.R ⊆ closedBall base m.radius :=
  closedBall_subset_closedBall (d.script.limit.trans ((min_le_left _ _).trans
    ((min_le_left _ _).trans d.A.D.inside)))

/-- Reflection interchanges the two sound speeds. The physical states
remain in the solver ball, including on residual fronts. -/
theorem front_bounds (hg : g ∈ Q.slab.fs) :
    g.Speeds ∧ g.left ∈ Icc m.M⁻¹ m.J ∧ g.right ∈ Icc m.M⁻¹ m.J := by
  obtain ⟨n, hn, k, rfl⟩ := Q.origin g hg
  obtain ⟨hl, hr⟩ := c.f.live_sound n hn
  obtain ⟨bl, br⟩ := c.f.live_ball n hn
  have left : G.soundSpeed (c.f.x.entries n).left ∈ Icc m.M⁻¹ m.J :=
    ⟨FanReadout.sound_floor m (solver_ball d bl), hl.2⟩
  have right : G.soundSpeed (c.f.x.entries n).right ∈ Icc m.M⁻¹ m.J :=
    ⟨FanReadout.sound_floor m (solver_ball d br), hr.2⟩
  refine ⟨Entry.backward_speeds (c.f.tune.fits n hn) hl.1 hr.1 w (c.coord n r), ?_⟩
  cases w
  · exact ⟨right, left⟩
  exact ⟨left, right⟩

/-- The slab velocity uses the adjusted speed of the original label.
For the slow family the oriented speed is its negative. -/
theorem wave_speed (hg : g ∈ Q.slab.fs) (hw : g.W) : g.v ∈ Ioo 0 m.J := by
  obtain ⟨n, hn, k, rfl⟩ := Q.origin g hg
  obtain ⟨σ, kind⟩ := (Cell.wave k).mp hw
  have band := c.f.physical_band hn kind
  cases w
  · exact ⟨neg_pos.mpr band.2, neg_lt.mp band.1⟩
  exact band

/-- A rare front in the tile is an integer copy of a live rarefaction,
with its signed strength, perturbed velocity and physical site. -/
theorem rare_origin (hg : g ∈ Q.slab.fs) (rare : g.kind = .rare) :
    ∃ n ∈ c.f.F.labels, ∃ k : ℤ, g = (c.front w n).offset k ∧
      (c.f.x.entries n).kind = some (PassageWindow.family w, c.f.F.σ n) ∧
      c.f.F.σ n ∈ Ioc 0 (2*d.A.ε) ∧ g.v = (if w then c.f.v n else -c.f.v n) ∧
      ∀ t, site w (g.pos (r-t)) = (c.f.F.withSpeeds c.f.v).site n (t-c.f.u) := by
  have hw : g.W := by simp [Front.W, rare]
  obtain ⟨n, hn, k, rfl⟩ := Q.origin g hg
  obtain ⟨σ, kind⟩ := (Cell.wave k).mp hw
  have row := Clock.tight c.f.depart.forget (d.script.safe d.scale c.f.depart.forget)
  have edge := row.edge hn kind
  have pos : 0 < σ := by
    refine lt_of_le_of_ne (le_of_not_gt ?_) (LaunchSpeeds.strength_ne edge).symm
    intro neg
    simp [Front.offset, Cell.front, Entry.backward, kind, PassageWindow.family, neg] at rare
  refine ⟨n, hn, k, rfl, ?_, ?_, rfl, Cell.copy_site hn k⟩
  · rw [row.strength n hn, Entry.strength, kind]
  rw [row.strength n hn, Entry.strength, kind]
  exact ⟨pos, Mixed.rare_size edge (by cases w <;> simp [PassageWindow.family]) pos⟩

theorem rare_mem (hg : g ∈ Q.slab.fs) (rare : g.kind = .rare) :
    g.v ∈ Ioo m.M⁻¹ m.J := by
  obtain ⟨speeds, left, _⟩ := Q.front_bounds hg
  simp only [Front.Speeds, rare] at speeds
  exact ⟨left.1.trans_lt speeds.1, (Q.wave_speed hg (by simp [Front.W, rare])).2⟩

/-- The base case also covers total annihilation. Its speed comes from
the retained cut state, even when the word supplies no live label. -/
theorem sound_mem (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R) (t x : ℝ) :
    Backward.sound Q.slab.c Q.slab.fs t x ∈ Icc m.M⁻¹ m.J := by
  have baseSpeed : Q.slab.c ∈ Icc m.M⁻¹ m.J := by
    rw [Q.speed]
    exact ⟨FanReadout.sound_floor m (solver_ball d (c.f.cut_ball c.cut start)),
      (c.f.cut_sound c.cut start).2⟩
  suffices ∀ fs : List Front, fs ⊆ Q.slab.fs →
      Backward.sound Q.slab.c fs t x ∈ Icc m.M⁻¹ m.J from this _ (List.Subset.refl _)
  intro fs
  induction fs with
  | nil => exact fun _ => baseSpeed
  | cons g fs ih =>
    intro sub
    rw [Backward.sound]
    split
    · exact ih (fun _ hg => sub (List.mem_cons_of_mem _ hg))
    exact (Q.front_bounds (sub List.mem_cons_self)).2.2

theorem velocity_mem (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    {k : ℤ} {y : ℝ → ℝ} {V : ℝ} (law : Q.slab.ForwardAt s r k y v V) :
    V ∈ Icc m.M⁻¹ m.J := by
  rcases law with ⟨_, rfl⟩ | ⟨g, hg, rare, rfl, _⟩
  · exact Q.sound_mem start _ _
  exact Ioo_subset_Icc_self (Q.rare_mem hg rare)

theorem empty_word (empty : c.cut.word = []) : Q.slab.fs = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro g hg
  obtain ⟨n, hn, _⟩ := Q.origin g hg
  have mem := (c.live n).mpr hn
  simp [empty] at mem

end Cell.Lift

namespace Division

variable (q : Division z a b) (w : Bool) (i : Fin q.grid.size)

/-- Cut the backward list just before the cell with forward index i. -/
theorem slabs_split :
    q.slabs w = (q.slabs w).take i.rev.val ++
      (q.lifts i w).slab :: (q.slabs w).drop (i.rev.val+1) := by
  have h : i.rev.val < (q.slabs w).length := by simpa only [length_slabs] using i.rev.isLt
  have e := List.take_append_drop (i.rev.val+1) (q.slabs w)
  rw [List.take_succ_eq_append_getElem h, q.getElem_slabs_rev w i, List.append_assoc,
    List.singleton_append] at e
  exact e.symm

private theorem curve_follow (x : ℝ) (hv : v-s ≤ q.grid.cut (i.val+1)) :
    q.curve w s v x =
      (follow (q.slabs w) (lo (Int.fract x))
        (elapsed ((q.slabs w).take i.rev.val) + (q.grid.cut (i.val+1) - (v-s)))).x + ⌊x⌋ := by
  have time : elapsed ((q.slabs w).take i.rev.val) + (q.grid.cut (i.val+1) - (v-s)) =
      s+b-v := by rw [q.elapsed_take_rev]; ring
  have pos : 0 ≤ s+b-v := time ▸ add_nonneg (elapsed_nonneg _) (sub_nonneg.mpr hv)
  rw [time, curve, PeriodicLift.curve, zero_add, sub_zero]
  exact congrArg (fun a : ℝ => a + ⌊x⌋)
    (PeriodicLift.walk_x (q.slabs w) (lo (Int.fract x)) pos)

/-- The position agrees even at the two cuts, independently of which
side flag is carried across a join. -/
theorem curve_trace_closed (x : ℝ)
    (hv : v-s ∈ Icc (q.grid.cut i) (q.grid.cut (i.val+1))) :
    q.curve w s v x =
      Backward.trace (q.lifts i w).slab.c (q.lifts i w).slab.fs
        (land ((q.slabs w).take i.rev.val) (lo (Int.fract x)))
        (q.grid.cut (i.val+1) - (v-s)) + ⌊x⌋ := by
  have ht : q.grid.cut (i.val+1) - (v-s) ≤ (q.lifts i w).slab.T := by
    rw [(q.lifts i w).length]
    exact sub_le_sub_left hv.1 _
  rw [q.curve_follow w i x hv.2]
  nth_rw 1 [q.slabs_split w i]
  rw [follow_append _ _ _ (sub_nonneg.mpr hv.2), follow]
  rcases ht.eq_or_lt with eq | lt
  · rw [eq, ite_eq_right (lt_irrefl _), sub_self, follow_start]
    rfl
  rw [ite_eq_left lt]
  rfl

theorem curve_trace (x : ℝ) (hv : v-s ∈ q.grid.cell i) :
    q.curve w s v x =
      Backward.trace (q.lifts i w).slab.c (q.lifts i w).slab.fs
        (land ((q.slabs w).take i.rev.val) (lo (Int.fract x)))
        (q.grid.cut (i.val+1) - (v-s)) + ⌊x⌋ :=
  q.curve_trace_closed w i x (Ioo_subset_Icc_self hv)

/-- In an empty cell the retained cut state gives a single affine line
over the entire closed interval. -/
theorem curve_empty (x : ℝ) (empty : (q.cell i).cut.word = [])
    (hv : v-s ∈ Icc (q.grid.cut i) (q.grid.cut (i.val+1))) :
    q.curve w s v x =
      (land ((q.slabs w).take i.rev.val) (lo (Int.fract x))).x -
        G.soundSpeed (q.cell i).cut.cut * (q.grid.cut (i.val+1) - (v-s)) + ⌊x⌋ := by
  rw [q.curve_trace_closed w i x hv, (q.lifts i w).empty_word empty,
    Backward.trace, (q.lifts i w).speed]

/-- Pull the finite exceptional set back by time reversal on this very cell. -/
theorem curve_regular (s x : ℝ) :
    ∀ᶠ v in cofinite, v-s ∈ q.grid.cell i →
      ∃ c V : ℝ, (fun t => q.curve w s t x) =ᶠ[𝓝 v] (fun t => c + V*t) ∧
        (q.lifts i w).slab.ForwardAt s (q.grid.cut (i.val+1)) ⌊x⌋
          (fun t => q.curve w s t x) v V := by
  have reg := follow_regular ((q.slabs w).take i.rev.val) ((q.slabs w).drop (i.rev.val+1))
    (lo (Int.fract x)) (q.lifts i w).slab
  rw [← q.slabs_split w i] at reg
  have inj : Function.Injective (fun t : ℝ => q.grid.cut (i.val+1) - (t-s)) :=
    fun _ _ h => sub_left_inj.mp (sub_right_inj.mp h)
  filter_upwards [inj.tendsto_cofinite.eventually reg] with v h
  intro hv
  have ht : q.grid.cut (i.val+1) - (v-s) ∈ Ioo 0 (q.lifts i w).slab.T := by
    rw [(q.lifts i w).length]
    exact ⟨sub_pos.mpr hv.2, sub_lt_sub_left hv.1 _⟩
  apply Backward.Slab.forward _ (h ht)
  have sub : Continuous (fun t : ℝ => t-s) := continuous_id.sub continuous_const
  filter_upwards [(sub.tendsto v).eventually (isOpen_Ioo.eventually_mem hv)] with t htime
  exact q.curve_follow w i x htime.2.le

/-- The slope in forward time is positive in either orientation. The
alternative records its exact value in the gap or on the rare front. -/
theorem curve_velocity (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R) (s x : ℝ) :
    ∀ᶠ v in cofinite, v-s ∈ q.grid.cell i →
      ∃ c V : ℝ, V ∈ Icc m.M⁻¹ m.J ∧ 0 < V ∧
        (fun t => q.curve w s t x) =ᶠ[𝓝 v] (fun t => c + V*t) ∧
        HasDerivAt (fun t => q.curve w s t x) V v ∧
        (q.lifts i w).slab.ForwardAt s (q.grid.cut (i.val+1)) ⌊x⌋
          (fun t => q.curve w s t x) v V := by
  filter_upwards [q.curve_regular w i s x] with v h
  intro hv
  obtain ⟨c, V, line, law⟩ := h hv
  have bounds := (q.lifts i w).velocity_mem start law
  refine ⟨c, V, bounds, (FanReadout.speed_floor_pos m).trans_le bounds.1, line,
    line.hasDerivAt_iff.mpr ?_, law⟩
  simpa only [mul_one] using ((hasDerivAt_id' v).const_mul V).const_add c

/-- One finite exceptional set works for both boundaries and every cell.
No separation of the terminal points is needed. -/
theorem boundaries_regular (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (s x₁ x₂ : ℝ) :
    ∀ᶠ v in cofinite, ∀ i : Fin q.grid.size, v-s ∈ q.grid.cell i →
      ∀ x ∈ ({x₁, x₂} : Set ℝ), ∃ c V : ℝ, V ∈ Icc m.M⁻¹ m.J ∧ 0 < V ∧
        (fun t => q.curve w s t x) =ᶠ[𝓝 v] (fun t => c + V*t) ∧
        HasDerivAt (fun t => q.curve w s t x) V v ∧
        (q.lifts i w).slab.ForwardAt s (q.grid.cut (i.val+1)) ⌊x⌋
          (fun t => q.curve w s t x) v V := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [q.curve_velocity w i start s x₁, q.curve_velocity w i start s x₂] with v h₁ h₂
  intro hv x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact h₁ hv
  rw [Set.mem_singleton_iff.mp hx]
  exact h₂ hv

end Division
end Cycle.Driver.End
end PeriodicEuler
end
end
