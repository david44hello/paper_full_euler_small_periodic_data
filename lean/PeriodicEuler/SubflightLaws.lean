-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SqrtChart
public import PeriodicEuler.ShockMean
public import PeriodicEuler.PhysicalCubic
public import PeriodicEuler.FanReadout

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace PeriodicEuler
namespace Width

open ActualPhi EntropyProduction Subflight
set_option autoImplicit false

/-! # Width laws for physical subflights

The physical data at a cut use the unperturbed shock speed or the
isentropic integral. The moving cut itself uses the adjusted speed.
All estimates below use one box, independent of the row and the mesh. -/

variable {G : Gas} {base l r : State} {s v A B H ε N : ℝ} {w : Bool}
  {a : PhysicalChart G base} {p : Subflight} {i : ℕ}

namespace PhysicalChart

/-- The bounds needed before applying the square-root chart. The
primitive is evaluated at each endpoint's own entropy. -/
structure SubflightBox (a : PhysicalChart G base) where
  radius : ℝ
  positive : 0 < radius
  inside : radius ≤ a.δ
  b : ℝ
  one : 1 ≤ b
  mean : ShockMean.Bounds G (closedBall base radius) b
  shock : ∀ {l r : State} {s : ℝ} {w : Bool},
    l ∈ closedBall base radius → r ∈ closedBall base radius →
    velocity r < velocity l → (if w then 0 < s else s < 0) → RankineHugoniot G l r s →
    |phi G (pressure base) r - phi G (pressure base) l - oriented w (velocity r - velocity l)| +
      |entropy r - entropy l| ≤ b * |velocity r - velocity l| ^ 3
  rare : ∀ {l r : State}, l ∈ closedBall base radius → r ∈ closedBall base radius →
    entropy r = entropy l → phi G (pressure base) r - phi G (pressure base) l =
      primitive G (pressure l) (pressure r) (entropy l)
  lip : ∀ {l r : State}, l ∈ closedBall base radius → r ∈ closedBall base radius →
    |phi G (pressure base) r - phi G (pressure base) l| + |entropy r - entropy l| ≤
      b * dist l r

/-- Recover the solver branch by classifying the physical jump. This
step also handles the fast shock specified by its right endpoint. -/
private theorem shock_cubic {m : GasSolver G base} (f : FrozenFront.Box m)
    {d L : ℝ} (h : PhysicalCubic.Laws m (closedBall base d) (2*d) L (pressure base))
    (hl : l ∈ closedBall base f.radius) (hr : r ∈ closedBall base f.radius)
    (dl : l ∈ closedBall base d) (dr : r ∈ closedBall base d)
    (drop : velocity r < velocity l) (sign : if w then 0 < s else s < 0)
    (rh : RankineHugoniot G l r s) :
    |phi G (pressure base) r - phi G (pressure base) l - oriented w (velocity r - velocity l)| +
      |entropy r - entropy l| ≤ 2 * L * |velocity r - velocity l| ^ 3 := by
  have single := m.estimates.classify _ (f.subset hl) _ (f.subset hr) _ rh drop.le
  have wave := f.wave_of_single hl hr single (sub_neg.mpr drop) rfl sign
  rw [two_mul,add_mul]
  cases w with
  | false =>
    obtain ⟨hd,hj⟩ := h.z_pair dl dr wave
    rw [hj.phi,hj.entropy,oriented,ite_eq_right Bool.false_ne_true,add_sub_cancel_left]
    exact add_le_add (h.rz.size hd dl) (h.sz.size hd dl)
  | true =>
    obtain ⟨hd,hj⟩ := h.w_pair dl dr wave
    rw [hj.phi,hj.entropy,oriented,ite_eq_left rfl,add_sub_cancel_left]
    exact add_le_add (h.rw.size hd dl) (h.sw.size hd dl)

/-- Intersect the solver, primitive, shock-speed and square-root
neighborhoods once, before any front or tracking parameters are fixed. -/
theorem exists_subflightBox (a : PhysicalChart G base) (m : GasSolver G base) :
    Nonempty (SubflightBox a) := by
  have gas := m.estimates.regular base (mem_closedBall_self m.positive.le)
  obtain ⟨d,hd,_,L,_,cubic⟩ := PhysicalCubic.exists_box m
  obtain ⟨laws⟩ := cubic _ (mem_closedBall_self hd.le)
  obtain ⟨f⟩ := FrozenFront.exists_box m
  obtain ⟨t,ht,K,hK,mean⟩ := ShockMean.uniform gas
  have hp : ContDiffAt ℝ 1 (phi G (pressure base)) base :=
    ((smooth_primitive gas).comp base (f := fun x : State => (pressure base,x.2))
      (contDiffAt_const.prodMk contDiffAt_snd)).of_le (by simp)
  obtain ⟨J,U,hU,lip⟩ := hp.exists_lipschitzOnWith
  obtain ⟨u,hu,sub⟩ := nhds_basis_closedBall.mem_iff.mp hU
  let ρ := min a.δ (min d (min f.radius (min t u)))
  have hρ : 0 < ρ := lt_min a.small_pos (lt_min hd (lt_min f.positive (lt_min ht hu)))
  have ⟨ha,dc,df,dt,du⟩ : ρ ≤ a.δ ∧ ρ ≤ d ∧ ρ ≤ f.radius ∧ ρ ≤ t ∧ ρ ≤ u := by
    simp only [← le_min_iff]
    exact le_rfl
  let b := max K (max (2*L) (J + 1 : ℝ))
  have ⟨kb,lb,jb⟩ : K ≤ b ∧ 2*L ≤ b ∧ (J : ℝ) + 1 ≤ b := by
    simp only [← max_le_iff]
    exact le_rfl
  have sf := closedBall_subset_closedBall (x := base) df
  have sc := closedBall_subset_closedBall (x := base) dc
  have su := (closedBall_subset_closedBall (x := base) du).trans sub
  refine ⟨⟨ρ,hρ,ha,b,hK.trans kb,mean.mono (closedBall_subset_closedBall dt) kb,?_,?_,?_⟩⟩
  · intro l r s w hl hr drop sign rh
    exact (shock_cubic f laws (sf hl) (sf hr) (sc hl) (sc hr) drop sign rh).trans
      (mul_le_mul_of_nonneg_right lb (by positivity))
  · intro l r hl hr he
    unfold phi
    rw [he]
    exact f.subtract _ (sf hl) _ (sf hr) _ (sf hl)
  · intro l r hl hr
    have hv := lip.dist_le_mul _ (su hr) _ (su hl)
    rw [Real.dist_eq,dist_comm r l] at hv
    have he : |entropy r - entropy l| ≤ dist l r := by
      rw [← Real.dist_eq,dist_comm l r,Prod.dist_eq,Prod.dist_eq]
      exact (le_max_right _ _).trans (le_max_right _ _)
    apply (add_le_add hv he).trans
    exact (by rw [add_mul,one_mul] : (J : ℝ) * dist l r + dist l r ≤
      ((J : ℝ) + 1) * dist l r).trans (mul_le_mul_of_nonneg_right jb dist_nonneg)

def subflightBox (a : PhysicalChart G base) (m : GasSolver G base) : SubflightBox a :=
  (a.exists_subflightBox m).some

end PhysicalChart

namespace Subflight

/-- The physical jump law and the actual adjustment at an interior
cut. N bounds the absolute speed of a nonphysical cut in either direction. -/
def PhysicalEdge (G : Gas) (N ε : ℝ) (l r : State) (w : Bool) (k : Kind) (v : ℝ) : Prop :=
  match k with
  | .shock s => velocity r < velocity l ∧ (if w then 0 < s else s < 0) ∧
      RankineHugoniot G l r s ∧ |v - s| ≤ ε
  | .rare => entropy r = entropy l ∧
      primitive G (pressure l) (pressure r) (entropy l) = oriented w (velocity r - velocity l) ∧
      |v - oriented w ((G.soundSpeed l + G.soundSpeed r)/2)| ≤ ε
  | .contact => velocity l = velocity r ∧ pressure l = pressure r ∧ v = 0
  | .nonphysical => |v| ≤ N

/-- A boundary can follow the characteristic or either side of a
small rarefaction. Its other state need not belong to the subflight. -/
def PhysicalEnd (G : Gas) (Ω : Set State) (ε : ℝ) (w : Bool) (l : State) (v : ℝ) : Prop :=
  v = oriented w (G.soundSpeed l) ∨ ∃ r ∈ Ω, entropy r = entropy l ∧
    |primitive G (pressure l) (pressure r) (entropy l)| = |velocity r - velocity l| ∧
    |velocity r - velocity l| ≤ 2*ε ∧
    |v - oriented w ((G.soundSpeed l + G.soundSpeed r)/2)| ≤ ε

/-- Forget strengths and fan endpoints after recording the exact shock speed. -/
def readKind : FrontConvergence.Kind → Kind
  | .shock _ s => .shock s
  | .rare _ _ _ => .rare
  | .contact => .contact
  | .nonphysical _ _ => .nonphysical

open PrefixLink.CrossingGeometry LaunchSpeeds
open scoped Classical

/-- The cut label for an edge of an actual physical fan. -/
def launchKind (G : Gas) (f : LaunchSpeeds.Front) : Kind :=
  if f.wave.1 = .contact then .contact
  else if f.wave.2 < 0 then .shock (f.nominal G) else .rare

theorem PhysicalEdge.of_edge {f : LaunchSpeeds.Front} {δ : ℝ}
    (edge : InitialFans.Edge G base δ f.left f.wave f.right)
    (fits : f.Fits G v) (adj : |v - f.nominal G| ≤ ε) :
    PhysicalEdge G N ε f.left f.right (FanReadout.family f) (launchKind G f) v := by
  obtain ⟨x,l,r,c,d⟩ := f
  change InitialFans.Edge G base δ l (c,d) r at edge
  cases edge with
  | shock drop strength sign rh =>
    have hv := sub_neg.mp (strength.trans_lt drop)
    have eq := ShockSpeed.actual_eq rh hv.ne
    rcases sign with ⟨rfl,neg,_⟩ | ⟨rfl,pos,_⟩ <;>
      simp only [PhysicalEdge,launchKind,LaunchSpeeds.Front.nominal,reduceCtorEq,ite_false,
        drop,ite_true,eq,FanReadout.family] at adj ⊢
    · exact ⟨hv,neg,rh,adj⟩
    · exact ⟨hv,pos,rh,adj⟩
  | rare rise _ strength he law =>
    rcases law with ⟨rfl,_,hi⟩ | ⟨rfl,_,hi⟩ <;>
      simp only [PhysicalEdge,launchKind,LaunchSpeeds.Front.nominal,reduceCtorEq,ite_false,
        rise.not_gt,FanReadout.family,oriented,ite_true,strength,characteristic] at adj ⊢
    · refine ⟨he,hi,?_⟩
      rw [← neg_div,neg_add]
      exact adj
    · exact ⟨he,hi,adj⟩
  | stationary _ hu hp =>
    simp only [LaunchSpeeds.Front.Fits,ite_true] at fits
    simp only [PhysicalEdge,launchKind,ite_true]
    exact ⟨hu,hp,fits⟩

/-- Mixed comparison rows already carry precisely this provenance. -/
theorem PhysicalEdge.of_source {L : Localize.LineSolver G base} {models : LineFans L}
    {R c : ℝ} {q : FrontConvergence.Front} (src : FanReadout.Source models R c ε w q) :
    PhysicalEdge G |c| ε q.left q.right w (readKind q.kind) q.speed := by
  cases src with
  | @wave f δ v edge _ fits adj =>
    have hk : readKind (FanReadout.physical models f v).kind = launchKind G f := by
      unfold FanReadout.physical launchKind
      split_ifs <;> rfl
    rw [hk]
    exact .of_edge edge fits adj
  | residual => exact le_rfl

end Subflight

namespace PhysicalChart.SubflightBox

variable (q : SubflightBox a)

abbrev states := closedBall base q.radius

theorem subset : q.states ⊆ closedBall base a.δ := closedBall_subset_closedBall q.inside

theorem contact (hl : l ∈ q.states) (hr : r ∈ q.states)
    (hu : velocity l = velocity r) (hp : pressure l = pressure r) :
    |phi G (pressure base) r - phi G (pressure base) l| + |entropy r - entropy l| ≤
      q.b * |entropy r - entropy l| := by
  have hd : dist l r = |entropy r - entropy l| := by
    rw [Prod.dist_eq,Prod.dist_eq]
    change max (dist (velocity l) (velocity r))
      (max (dist (pressure l) (pressure r)) (dist (entropy l) (entropy r))) = _
    rw [hu,hp,dist_self,dist_self,max_eq_right dist_nonneg,max_eq_right dist_nonneg,
      dist_comm,Real.dist_eq]
  exact (q.lip hl hr).trans_eq (congrArg (q.b * ·) hd)

theorem waveLaw (hl : p.state i ∈ q.states) (hr : p.state (i+1) ∈ q.states)
    (edge : PhysicalEdge G N ε (p.state i) (p.state (i+1)) (p.family i) (p.kind i) (p.v (i+1)))
    (cap : p.sound i ≤ A) :
    p.toRow.WaveLaw (phi G (pressure base)) A q.b i := by
  cases hk : p.kind i with
  | shock s =>
    rw [hk,PhysicalEdge] at edge
    have hc := q.shock hl hr edge.1 edge.2.1 edge.2.2.1
    cases hf : p.family i <;>
      simp [WaveRow.WaveLaw,WaveRow.jump,toRow,Subflight.sound,velocityJump,hk,hf,
        oriented,-neg_sub] at cap hc ⊢ <;>
      exact ⟨cap,hc⟩
  | rare =>
    rw [hk,PhysicalEdge] at edge
    obtain ⟨hs,hi,_⟩ := edge
    have hc := (q.rare hl hr hs).trans hi
    have hb := zero_le_one.trans q.one
    cases hf : p.family i <;>
      simp [WaveRow.WaveLaw,WaveRow.jump,toRow,Subflight.sound,velocityJump,hk,hf,
        hc,hs,oriented] at cap ⊢ <;>
      exact ⟨cap,by positivity⟩
  | contact =>
    rw [hk,PhysicalEdge] at edge
    simpa only [WaveRow.WaveLaw,WaveRow.jump,toRow,hk] using q.contact hl hr edge.1 edge.2.1
  | nonphysical =>
    simpa only [WaveRow.WaveLaw,WaveRow.jump,toRow,hk] using q.lip hl hr

theorem increments (inside : ∀ i ≤ p.n, p.state i ∈ q.states)
    (edges : ∀ i < p.n, PhysicalEdge G N ε (p.state i) (p.state (i+1))
      (p.family i) (p.kind i) (p.v (i+1)))
    (cap : ∀ i < p.n, p.sound i ≤ A) (mesh : p.E ≤ ε) :
    p.toRow.Increments (phi G (pressure base)) A q.b ε := by
  refine ⟨q.one,fun i hi => q.waveLaw (inside i hi.le) (inside (i+1) hi)
    (edges i hi) (cap i hi),?_⟩
  simpa only [toRow_size,toRow_extra,E] using mesh

theorem motion (hl : p.state i ∈ q.states) (hr : p.state (i+1) ∈ q.states)
    (edge : PhysicalEdge G N ε (p.state i) (p.state (i+1)) (p.family i) (p.kind i) (p.v (i+1)))
    (hb : q.b ≤ B) (hn : N ≤ B) : p.Motion G.soundSpeed B ε i := by
  cases hk : p.kind i <;> rw [hk,PhysicalEdge] at edge
  · obtain ⟨drop,sign,rh,adj⟩ := edge
    exact ShockMean.Bounds.motion (ShockMean.Bounds.mono q.mean (Subset.refl _) hb)
      hl hr hk rh (sub_neg.mpr drop) sign adj
  · rw [Motion,hk]
    exact edge.2.2
  · rw [Motion,hk]
    exact edge.2.2
  · rw [Motion,hk]
    exact edge.trans hn

/-- The isentropic integral controls the change of the square root
directly. Multiply by the sum of the roots for the boundary speed. -/
theorem rare_speed (hl : l ∈ q.states) (hr : r ∈ q.states)
    (hs : entropy r = entropy l)
    (hi : |primitive G (pressure l) (pressure r) (entropy l)| = |velocity r - velocity l|) :
    |G.soundSpeed r - G.soundSpeed l| ≤
      2 * Real.sqrt a.cMax * a.M * |velocity r - velocity l| := by
  have lmem := q.subset hl
  have rmem := q.subset hr
  have hj := a.chart.lip (a.actual rmem) (a.actual lmem)
  change |a.g (entropy r) (phi G (pressure base) r) -
    a.g (entropy l) (phi G (pressure base) l)| ≤ _ at hj
  rw [a.value rmem,a.value lmem,q.rare hl hr hs,hi,hs,sub_self,abs_zero,add_zero] at hj
  have sl := a.speed_mem lmem
  have sr := a.speed_mem rmem
  have eq : G.soundSpeed r - G.soundSpeed l =
      (Real.sqrt (G.soundSpeed r) + Real.sqrt (G.soundSpeed l)) *
      (Real.sqrt (G.soundSpeed r) - Real.sqrt (G.soundSpeed l)) := by
    rw [← sq_sub_sq,Real.sq_sqrt (a.min_pos.le.trans sr.1),Real.sq_sqrt (a.min_pos.le.trans sl.1)]
  rw [eq,abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    mul_assoc (2 * _),two_mul]
  exact mul_le_mul (add_le_add (Real.sqrt_le_sqrt sr.2) (Real.sqrt_le_sqrt sl.2))
    hj (abs_nonneg _) (by positivity)

theorem boundary {j : ℕ} (hl : p.state i ∈ q.states)
    (h : PhysicalEnd G q.states ε true (p.state i) (p.v j))
    (hb : 2 * Real.sqrt a.cMax * a.M ≤ B) : p.Boundary G.soundSpeed B ε j i := by
  rcases h with he | ⟨r,hr,hs,hi,hm,ha⟩
  · exact Or.inl he
  · exact Or.inr ⟨r,hm,(q.rare_speed hl hr hs hi).trans
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _)),ha⟩

/-- One choice of B for every mesh and both orientations. -/
def constant (N : ℝ) := max (a.localConstant q.b) (max N (2 * Real.sqrt a.cMax * a.M))

end PhysicalChart.SubflightBox

/-- The raw tracking data on a strip. Its two boundary speeds correspond
to family w. Interior labels always refer to increasing physical position. -/
structure Subflight.Physical (p : Subflight) (G : Gas) (Ω : Set State)
    (w : Bool) (N A ε : ℝ) : Prop where
  inside : ∀ i ≤ p.n, p.state i ∈ Ω
  edges : ∀ i < p.n, PhysicalEdge G N ε (p.state i) (p.state (i+1))
    (p.family i) (p.kind i) (p.v (i+1))
  cap : ∀ i < p.n, p.sound i ≤ A
  mesh : p.E ≤ ε
  left : PhysicalEnd G Ω ε w (p.state 0) (p.v 0)
  right : PhysicalEnd G Ω ε w (p.state p.n) (p.v (p.n+1))

namespace PhysicalChart

/-- The coefficient may be enlarged uniformly to match other estimates. -/
theorem laws_of_edges (q : SubflightBox a) (hA : A ∈ Icc (0 : ℝ) 1)
    (hε : 0 ≤ ε) (hH : 0 ≤ H) (small : H * A ≤ a.δ)
    (variation : p.V true + p.V false ≤ H * A)
    (data : p.Physical G q.states true N A ε) (hB : q.constant N ≤ B) :
    p.Laws (a.flightBounds B hA hε hH) := by
  obtain ⟨hb,hn,hs⟩ := (show a.localConstant q.b ≤ B ∧ N ≤ B ∧
      2 * Real.sqrt a.cMax * a.M ≤ B by simpa only [SubflightBox.constant,max_le_iff] using hB)
  exact a.laws_of_increments hA hε hH (fun i hi => q.subset (data.inside i hi))
    small variation (q.increments data.inside data.edges data.cap data.mesh) hb
    (fun i hi => q.motion (data.inside i hi.le) (data.inside (i+1) hi) (data.edges i hi)
      ((le_max_left _ _).trans hb) hn)
    (q.boundary (data.inside 0 (Nat.zero_le _)) data.left hs)
    (q.boundary (data.inside p.n le_rfl) data.right hs)

/-- Apply the physical width laws with the constants supplied by the
local solver. Only state, strength and mesh caps and cut data are needed. -/
theorem laws_of_physical (a : PhysicalChart G base) (m : GasSolver G base)
    (hA : A ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hH : 0 ≤ H)
    (small : H * A ≤ a.δ) (variation : p.V true + p.V false ≤ H * A)
    (data : p.Physical G (a.subflightBox m).states true N A ε) :
    p.Laws (a.flightBounds ((a.subflightBox m).constant N) hA hε hH) :=
  laws_of_edges (a.subflightBox m) hA hε hH small variation data le_rfl

end PhysicalChart

namespace Subflight

private theorem reverse_integral {x y z : ℝ} :
    primitive G y x z = -primitive G x y z := intervalIntegral.integral_symm _ _

/-- A rarefaction on a boundary allows either trace assignment. -/
theorem PhysicalEnd.of_rare {Ω : Set State}
    (hl : l ∈ Ω) (hr : r ∈ Ω) (edge : PhysicalEdge G N ε l r w .rare v)
    (mesh : |velocity r - velocity l| ≤ 2*ε) :
    PhysicalEnd G Ω ε w l v ∧ PhysicalEnd G Ω ε w r v := by
  obtain ⟨hs,hi,ha⟩ := edge
  have h : |primitive G (pressure l) (pressure r) (entropy l)| = |velocity r - velocity l| := by
    rw [hi]
    cases w <;> simp [oriented,-neg_sub]
  refine ⟨Or.inr ⟨r,hr,hs,h,mesh,ha⟩,Or.inr ⟨l,hl,hs.symm,?_,?_,?_⟩⟩
  · rw [hs,reverse_integral,abs_neg,h,abs_sub_comm]
  · rw [abs_sub_comm]
    exact mesh
  · rw [add_comm (G.soundSpeed r)]
    exact ha

/-! Reflection for a z strip. Reverse the velocity relative to the
reference velocity, so even a nonzero reference state stays fixed.
This differs from velocity negation by a constant translation. -/

def flipState (base x : State) : State := (2 * velocity base - velocity x,x.2)

theorem flipState_dist (base l r : State) :
    dist (flipState base l) (flipState base r) = dist l r := by
  simp only [flipState,Prod.dist_eq,Real.dist_eq,sub_sub_sub_cancel_left,velocity]
  rw [abs_sub_comm r.1 l.1]

theorem flipState_mem {d : ℝ} (hl : l ∈ closedBall base d) :
    flipState base l ∈ closedBall base d := by
  have eq : flipState base base = base := by
    refine Prod.ext ?_ rfl
    change 2 * velocity base - velocity base = velocity base
    ring
  exact mem_closedBall.mpr ((show dist (flipState base l) base = dist l base by
    simpa only [eq] using flipState_dist base l base).trans_le hl)

theorem flipState_jump (base l r : State) :
    velocity (flipState base l) - velocity (flipState base r) = velocity r - velocity l :=
  sub_sub_sub_cancel_left _ _ _

theorem flipState_rh (base : State) (h : RankineHugoniot G l r s) :
    RankineHugoniot G (flipState base r) (flipState base l) (-s) := by
  refine ⟨?_,?_,?_⟩
  · rw [flipState_jump]
    change -s * (G.volumeAt l - G.volumeAt r) = _
    linear_combination h.mass
  · rw [flipState_jump]
    change -s * (velocity r - velocity l) = pressure l - pressure r
    linear_combination -h.momentum
  · have eq (x : State) : G.energyAt (flipState base x) =
        G.energyAt x + 2 * velocity base ^ 2 - 2 * velocity base * velocity x := by
      change G.energy (G.volumeAt x,entropy x) + (2 * velocity base - velocity x)^2 / 2 = _
      unfold Gas.energyAt
      ring
    rw [eq,eq]
    change _ = pressure l * (2 * velocity base - velocity l) -
      pressure r * (2 * velocity base - velocity r)
    linear_combination h.energy - 2 * velocity base * h.momentum

def Kind.reflect : Kind → Kind
  | .shock s => .shock (-s)
  | .rare => .rare
  | .contact => .contact
  | .nonphysical => .nonphysical

private theorem orient_flip (w : Bool) (x : ℝ) : oriented (!w) x = -oriented w x := by
  cases w <;> simp [oriented]

private theorem adj_flip (h : |v - s| ≤ ε) : |-v - -s| ≤ ε := by
  rw [neg_sub_neg,abs_sub_comm]
  exact h

theorem PhysicalEdge.reflect {k : Kind} (h : PhysicalEdge G N ε l r w k v) (base : State) :
    PhysicalEdge G N ε (flipState base r) (flipState base l) (!w) k.reflect (-v) := by
  cases k with
  | shock s =>
    obtain ⟨hd,hs,rh,ha⟩ := h
    refine ⟨sub_neg.mp (by rw [flipState_jump]; exact sub_neg.mpr hd),?_,flipState_rh base rh,
      adj_flip ha⟩
    cases w <;> simp_all only [Bool.not_true,Bool.not_false,reduceCtorEq,ite_false,ite_true,
      neg_lt_zero,neg_pos]
  | rare =>
    obtain ⟨hs,hi,ha⟩ := h
    refine ⟨hs.symm,?_,?_⟩
    · rw [flipState_jump,orient_flip]
      change primitive G (pressure r) (pressure l) (entropy r) = _
      rw [hs,reverse_integral,hi]
    · change |-v - oriented (!w) ((G.soundSpeed r + G.soundSpeed l)/2)| ≤ ε
      rw [orient_flip,add_comm (G.soundSpeed r)]
      exact adj_flip ha
  | contact =>
    obtain ⟨hu,hp,hv⟩ := h
    refine ⟨?_,hp.symm,by rw [hv,neg_zero]⟩
    exact sub_eq_zero.mp ((flipState_jump base r l).trans (sub_eq_zero.mpr hu))
  | nonphysical =>
    change |-v| ≤ N
    rw [abs_neg]
    exact h

theorem PhysicalEnd.reflect {d : ℝ} (h : PhysicalEnd G (closedBall base d) ε w l v) :
    PhysicalEnd G (closedBall base d) ε (!w) (flipState base l) (-v) := by
  rcases h with hv | ⟨r,hr,hs,hi,hm,ha⟩
  · left
    rw [orient_flip,hv]
    rfl
  · refine Or.inr ⟨flipState base r,flipState_mem hr,hs,?_,?_,?_⟩
    · rw [flipState_jump,abs_sub_comm (velocity l)]
      exact hi
    · rw [flipState_jump,abs_sub_comm]
      exact hm
    · rw [orient_flip]
      exact adj_flip ha

/-- Reverse n+2 cuts and n+1 cells. Interior cut i+1 now carries
original front n-1-i, with both its exact and tracked speeds reversed. -/
def reflect (p : Subflight) (base : State) : Subflight where
  n := p.n
  state i := flipState base (p.state (p.n-i))
  x i := -p.x (p.n+1-i)
  v i := -p.v (p.n+1-i)
  kind i := (p.kind (p.n-1-i)).reflect
  family i := !p.family (p.n-1-i)

theorem reflect_pos (p : Subflight) (base : State) (t : ℝ) (i : ℕ) :
    (p.reflect base).pos t i = -p.pos t (p.n+1-i) := by
  simp only [reflect,pos]
  ring

theorem reflect_velocityJump (base : State) (hi : i < p.n) :
    (p.reflect base).velocityJump i = p.velocityJump (p.n-1-i) := by
  simp only [velocityJump,reflect,flipState_jump]
  rw [show p.n-(i+1) = p.n-1-i by omega,show p.n-i = p.n-1-i+1 by omega]

theorem reflect_sound (base : State) (hi : i < p.n) :
    (p.reflect base).sound i = p.sound (p.n-1-i) := by
  unfold sound
  rw [reflect_velocityJump base hi]
  cases hk : p.kind (p.n-1-i) <;> simp [reflect,hk,Kind.reflect]

private theorem sum_reverse {f g : ℕ → ℝ} {n : ℕ}
    (h : ∀ i < n, f i = g (n-1-i)) :
    ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range n, g i := by
  rw [← Finset.sum_range_reflect g]
  exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

theorem reflect_V (p : Subflight) (base : State) (w : Bool) :
    (p.reflect base).V w = p.V (!w) := by
  unfold V
  apply sum_reverse (n := p.n)
  intro i hi
  rw [reflect_sound base hi]
  cases w <;> cases hf : p.family (p.n-1-i) <;> simp [reflect,hf]

theorem reflect_E (p : Subflight) (base : State) : (p.reflect base).E = p.E := by
  unfold E
  apply sum_reverse (n := p.n)
  intro i hi
  change i < p.n at hi
  cases hk : p.kind (p.n-1-i) <;> simp [extra,reflect,hk,Kind.reflect,flipState_dist]
  rw [show p.n-(i+1) = p.n-1-i by omega,show p.n-i = p.n-1-i+1 by omega,dist_comm]

theorem reflect_K (p : Subflight) (base : State) : (p.reflect base).K = p.K := by
  unfold K
  apply sum_reverse (n := p.n)
  intro i hi
  change i < p.n at hi
  cases hk : p.kind (p.n-1-i) <;> simp [contact,reflect,hk,Kind.reflect,flipState,entropy]
  rw [show p.n-(i+1) = p.n-1-i by omega,show p.n-i = p.n-1-i+1 by omega,abs_sub_comm]

/-- The signed strength is preserved, including for a compression. -/
theorem reflect_net (p : Subflight) (base : State) :
    (p.reflect base).net = ∑ i ∈ Finset.range p.n,
      (match p.kind i with
       | .shock _ | .rare => if p.family i then 0 else p.velocityJump i
       | _ => 0) := by
  unfold net
  apply sum_reverse (n := p.n)
  intro i hi
  unfold signedW
  rw [reflect_velocityJump base hi]
  cases hk : p.kind (p.n-1-i) <;> cases hf : p.family (p.n-1-i) <;>
    simp [reflect,hk,hf,Kind.reflect]

theorem Physical.reflect {d : ℝ}
    (h : p.Physical G (closedBall base d) w N A ε) :
    (p.reflect base).Physical G (closedBall base d) (!w) N A ε := by
  refine ⟨fun i _ => flipState_mem (h.inside _ (Nat.sub_le _ _)),?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < p.n at hi
    have he := (h.edges (p.n-1-i) (by omega)).reflect base
    rw [show p.n-1-i+1 = p.n-i by omega] at he
    simpa only [Subflight.reflect,Nat.add_sub_add_right,show p.n-(i+1) = p.n-1-i by omega] using he
  · intro i hi
    change i < p.n at hi
    rw [reflect_sound base hi]
    exact h.cap _ (by omega)
  · rw [reflect_E]
    exact h.mesh
  · simpa only [Subflight.reflect,Nat.sub_zero] using h.right.reflect
  · simpa only [Subflight.reflect,Nat.sub_self] using h.left.reflect

end Subflight

/-- The same constants and hypotheses work for a z strip in reflected
coordinates. Both boundaries are assigned before the reversal. -/
theorem PhysicalChart.laws_of_reflected (a : PhysicalChart G base) (m : GasSolver G base)
    (hA : A ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hH : 0 ≤ H)
    (small : H * A ≤ a.δ) (variation : p.V true + p.V false ≤ H * A)
    (data : p.Physical G (a.subflightBox m).states false N A ε) :
    (p.reflect base).Laws (a.flightBounds ((a.subflightBox m).constant N) hA hε hH) := by
  apply a.laws_of_physical m hA hε hH small _ data.reflect
  rw [reflect_V,reflect_V,add_comm]
  exact variation

namespace Subflight

def reflectFlow (base : State) (U : Flow) : Flow :=
  fun t x => flipState base (U t (-x))

theorem Cells.reflect {U : Flow} {I : Set ℝ} (h : p.Cells U I) (base : State) :
    (p.reflect base).Cells (reflectFlow base U) I := by
  have rev (t : ℝ) (i : ℕ) (hi : i < p.n+1) :
      (p.reflect base).pos t i = -p.pos t (p.n-i+1) ∧
      (p.reflect base).pos t (i+1) = -p.pos t (p.n-i) := by
    rw [reflect_pos,reflect_pos,show p.n+1-i = p.n-i+1 by omega,Nat.add_sub_add_right]
    exact ⟨rfl,rfl⟩
  constructor
  · intro t ht i hi
    obtain ⟨hl,hr⟩ := rev t i hi
    rw [hl,hr]
    exact neg_le_neg (h.ordered t ht _ (Nat.lt_succ_of_le (Nat.sub_le _ _)))
  · intro t ht i hi x hx
    obtain ⟨hl,hr⟩ := rev t i hi
    rw [hl,hr] at hx
    have hm : -x ∈ Ioo (p.pos t (p.n-i)) (p.pos t (p.n-i+1)) :=
      ⟨lt_neg.mpr hx.2,neg_lt.mp hx.1⟩
    exact congrArg (flipState base) (h.trace t ht _ (Nat.lt_succ_of_le (Nat.sub_le _ _)) _ hm)

/-- Reversing the spatial integral and the two boundary positions
leaves the actual width unchanged, even for coincident cuts. -/
theorem reflect_D (p : Subflight) (base : State) (G : Gas) (cMax : ℝ) (U : Flow) (t : ℝ) :
    (p.reflect base).D G.soundSpeed cMax (reflectFlow base U) t =
      p.D G.soundSpeed cMax U t := by
  unfold D weighted
  rw [reflect_pos,reflect_pos,show (p.reflect base).n = p.n from rfl,Nat.sub_self,Nat.sub_zero]
  change (∫ x in -p.pos t (p.n+1).. -p.pos t 0,
      Real.sqrt (cMax / G.soundSpeed (U t (-x)))) = _
  rw [intervalIntegral.integral_comp_neg (f := fun x => Real.sqrt (cMax / G.soundSpeed (U t x))),
    neg_neg,neg_neg]
  rfl

end Subflight

/-- With the actual open-cell traces the two families give the same
width functional on the original strip. -/
theorem PhysicalChart.regular_of_physical (a : PhysicalChart G base) (m : GasSolver G base)
    {U : Flow} {I : Set ℝ} (hA : A ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hH : 0 ≤ H)
    (small : H * A ≤ a.δ) (variation : p.V true + p.V false ≤ H * A)
    (data : p.Physical G (a.subflightBox m).states w N A ε) (cells : p.Cells U I) :
    (if w then p else p.reflect base).Regular
      (a.flightBounds ((a.subflightBox m).constant N) hA hε hH)
      (if w then U else reflectFlow base U) (p.D G.soundSpeed a.cMax U) I := by
  cases w with
  | false =>
    exact ⟨a.laws_of_reflected m hA hε hH small variation data,cells.reflect base,
      fun t _ => (p.reflect_D base G a.cMax U t).symm⟩
  | true =>
    exact ⟨a.laws_of_physical m hA hε hH small variation data,cells,fun _ _ => rfl⟩

namespace Subflight

open RunInput FrontConvergence

variable {L : Localize.LineSolver G base} {models : LineFans L}
  {R c t : ℝ} {row : RunInput.Row} {run : OneStep.Run} {Ω : Set State}

/-- A strip may read a cyclic sublist, with a different first cut.
Injectivity prevents charging two translates of a front. -/
structure Reads (p : Subflight) (row : RunInput.Row) (e : Fin p.n ↪ Fin row.m) : Prop where
  left : ∀ i, p.state i.val = (row.front (e i)).left
  right : ∀ i, p.state (i.val+1) = (row.front (e i)).right
  family : ∀ i, p.family i.val = row.family (e i)
  kind : ∀ i, p.kind i.val = readKind (row.front (e i)).kind
  speed : ∀ i, p.v (i.val+1) = (row.front (e i)).speed

private theorem source_sound {f : FrontConvergence.Front}
    (src : FanReadout.Source models R c ε w f)
    (hl : p.state i = f.left) (hr : p.state (i+1) = f.right)
    (hk : p.kind i = readKind f.kind) :
    p.sound i = f.sound := by
  unfold Subflight.sound velocityJump
  rw [hk,hl,hr]
  cases src with
  | residual => rfl
  | @wave g δ v edge _ _ _ =>
    obtain ⟨x,l,r,a,d⟩ := g
    change InitialFans.Edge G base δ l (a,d) r at edge
    cases edge with
    | shock _ hu | rare _ _ hu =>
      unfold FanReadout.physical
      split_ifs <;> simp [readKind,Front.sound,hu]
    | stationary =>
      simp only [FanReadout.physical,ite_true,readKind,Front.sound]

private theorem subrow_sum {n m : ℕ} (e : Fin n ↪ Fin m) (f : ℕ → ℝ) (g : Fin m → ℝ)
    (eq : ∀ i, f i.val = g (e i)) (hn : ∀ j, 0 ≤ g j) :
    ∑ i ∈ Finset.range n, f i ≤ ∑ j, g j := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j ∈ Finset.univ.map e, g j := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => eq i
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => hn j)

/-- The full period pays for the sound and error fronts without any
extra multiplicity. The first state also covers an empty subflight. -/
theorem Physical.of_row {e : Fin p.n ↪ Fin row.m}
    (d : FanReadout.RowData models Ω R c ε run t row) (read : p.Reads row e)
    (first : p.state 0 ∈ Ω) (sound : run.sound t ≤ A)
    (left : PhysicalEnd G Ω ε w (p.state 0) (p.v 0))
    (right : PhysicalEnd G Ω ε w (p.state p.n) (p.v (p.n+1))) :
    p.Physical G Ω w |c| A ε ∧ p.V true + p.V false ≤ A := by
  have mass : ∑ i ∈ Finset.range p.n, p.sound i ≤ A := by
    apply le_trans _ (d.sound.trans_le sound)
    refine subrow_sum e _ _ (fun i => source_sound (d.source (e i))
      (read.left i) (read.right i) (read.kind i)) ?_
    intro j
    rw [sound_eq]
    exact abs_nonneg _
  refine ⟨⟨?_,?_,?_,?_,left,right⟩,p.sound_sum.symm.trans_le mass⟩
  · rintro (_ | i) hi
    · exact first
    · exact (read.right ⟨i,hi⟩).symm ▸ (d.states (e ⟨i,hi⟩)).2
  · intro i hi
    let j : Fin p.n := ⟨i,hi⟩
    have h := PhysicalEdge.of_source (d.source (e j))
    rw [← read.left j,← read.right j,← read.family j,← read.kind j,← read.speed j] at h
    exact h
  · intro i hi
    refine (Finset.single_le_sum (f := p.sound) ?_ (Finset.mem_range.mpr hi)).trans mass
    intro j _
    unfold Subflight.sound
    split <;> first | exact abs_nonneg _ | exact le_rfl
  · apply le_trans _ d.extra
    refine subrow_sum e _ _ ?_ ?_
    · intro j
      unfold Subflight.extra Front.extra
      rw [read.kind j,read.left j,read.right j]
      cases (row.front (e j)).kind <;> rfl
    · intro j
      unfold Front.extra
      split <;> first | exact dist_nonneg | exact le_rfl

end Subflight

/-- Direct application to an actual selection from a one-period row.
The row supplies the mesh cap and the full sound bound gives H = 1. -/
theorem PhysicalChart.regular_of_row (a : PhysicalChart G base) (m : GasSolver G base)
    {L : Localize.LineSolver G base} {models : LineFans L} {R c t : ℝ}
    {row : RunInput.Row} {run : OneStep.Run} {e : Fin p.n ↪ Fin row.m}
    {I : Set ℝ} (hA : A ∈ Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (small : A ≤ a.δ)
    (d : FanReadout.RowData models (a.subflightBox m).states R c ε run t row)
    (read : p.Reads row e) (first : p.state 0 ∈ (a.subflightBox m).states)
    (sound : run.sound t ≤ A)
    (left : PhysicalEnd G (a.subflightBox m).states ε w (p.state 0) (p.v 0))
    (right : PhysicalEnd G (a.subflightBox m).states ε w (p.state p.n) (p.v (p.n+1)))
    (cells : p.Cells run.profile I) :
    (if w then p else p.reflect base).Regular
      (a.flightBounds ((a.subflightBox m).constant |c|) hA hε zero_le_one)
      (if w then run.profile else reflectFlow base run.profile)
      (p.D G.soundSpeed a.cMax run.profile) I := by
  obtain ⟨data,variation⟩ := Subflight.Physical.of_row d read first sound left right
  exact a.regular_of_physical m hA hε zero_le_one (by simpa using small)
    (by simpa using variation) data cells

end Width
end PeriodicEuler
end
end
