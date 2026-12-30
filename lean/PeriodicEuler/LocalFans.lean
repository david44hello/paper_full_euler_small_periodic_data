-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.RunInput

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicEuler
namespace LocalFans

open OneStep Localize FrontConvergence RunInput

set_option autoImplicit false

/-! Short forward comparison at an ordinary time (§2, local theory).
Time in W is measured from the observation. The line input concerns a
single jump at the origin. We allow the far data to be changed to stay
in the domain of the line semigroup. -/

/-- Isolated Riemann consistency (E2/E3), including the constant problem.
Only one line trajectory per pair of states is needed. The radius and
the duration of agreement may depend on the pair. -/
structure Isolated {G : Gas} {base : State} (L : LineSolver G base)
    (F : State → State → Profile) : Prop where
  diagonal : ∀ u, dist u base ≤ L.smallRadius → ∀ z, F u u z = u
  model : ∀ u v, dist u base ≤ L.smallRadius → dist v base ≤ L.smallRadius →
    ∃ (R : Flow) (d : ℝ), L.line R ∧ 0 < d ∧
      EqOn (R 0) (jump u v 0) (Ioo (-d) d) ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ x : ℝ, x ∈ Ioo (-d) d → R h x = F u v (x/h)

abbrev Lift (p : Row) := Fin p.m × ℤ

def pos (p : Row) (a : Lift p) (h : ℝ) : ℝ :=
  (p.front a.1).x + a.2 + (p.front a.1).speed * h

/-- The two descriptions of the state of a gap, by its next front and
its preceding front. The value on a front belongs to the gap on its right. -/
structure InGaps (p : Row) (h : ℝ) (u : Profile) : Prop where
  left : ∀ a x, x < pos p a h →
    (∀ b, x < pos p b h → pos p a h ≤ pos p b h) → u x = (p.front a.1).left
  right : ∀ a x, pos p a h ≤ x →
    (∀ b, pos p b h ≤ x → pos p b h ≤ pos p a h) → u x = (p.front a.1).right

/-- Physical data near an ordinary time. Labels need not be sorted by
position. When there are no fronts the one state is fixed in time too. -/
structure Ordinary (p : Row) (W : Flow) : Prop where
  distinct : Function.Injective (fun i => (p.front i).x)
  states : ∀ᶠ h in 𝓝 (0 : ℝ), InGaps p h (W h)
  empty : p.m = 0 → ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x, W h x = W 0 0

variable {p : Row} {W : Flow} {z y : ℝ}

/-- Choosing representatives in any one half-open period makes all
integer translates distinct. -/
theorem Ordinary.separated (o : Ordinary p W)
    (hp : ∀ i, (p.front i).x ∈ Ico z (z+1)) :
    Function.Injective (fun a => pos p a 0) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  simp only [pos, mul_zero, add_zero] at e
  have jl : j < l+1 := by
    have : (j : ℝ) < (l : ℝ) + 1 := by linarith only [e, (hp i).1, (hp k).2]
    exact_mod_cast this
  have lj : l < j+1 := by
    have : (l : ℝ) < (j : ℝ) + 1 := by linarith only [e, (hp k).1, (hp i).2]
    exact_mod_cast this
  have : j = l := by omega
  subst l
  exact Prod.ext (o.distinct (add_right_cancel e)) rfl

/-- Strict comparisons with y persist near (0,y), simultaneously for
the entire lifted row. For each label only the closest strictly lower
and strictly upper integer translates have to be checked. -/
private theorem sides (p : Row) (y : ℝ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (0,y), ∀ a : Lift p,
      (pos p a 0 < y → pos p a w.1 < w.2) ∧
      (y < pos p a 0 → w.2 < pos p a w.1) := by
  have one (i : Fin p.m) :
      ∀ᶠ w : ℝ × ℝ in 𝓝 (0,y), ∀ j : ℤ,
        (pos p (i,j) 0 < y → pos p (i,j) w.1 < w.2) ∧
        (y < pos p (i,j) 0 → w.2 < pos p (i,j) w.1) := by
    let d := y - (p.front i).x
    let g : ℝ × ℝ → ℝ := fun w => w.2 - (p.front i).x - (p.front i).speed * w.1
    have hg : Tendsto g (𝓝 (0,y)) (𝓝 d) := by
      have hc : Continuous g := by unfold g; fun_prop
      simpa [g, d] using hc.continuousAt (x := (0,y)) |>.tendsto
    filter_upwards [hg.eventually_const_lt (show (⌈d⌉ : ℝ) - 1 < d by
      linarith only [Int.ceil_lt_add_one d]), hg.eventually_lt_const (Int.lt_floor_add_one d)]
      with w hlo hhi
    intro j
    simp only [pos, mul_zero, add_zero]
    dsimp only [g] at hlo hhi
    constructor
    · intro hj
      have h : j < ⌈d⌉ := Int.lt_ceil.mpr (by unfold d; linarith only [hj])
      have h' : (j : ℝ) + 1 ≤ ⌈d⌉ := by exact_mod_cast Int.add_one_le_iff.mpr h
      linarith only [hlo, h']
    · intro hj
      have h : ⌊d⌋ < j := Int.floor_lt.mpr (by unfold d; linarith only [hj])
      have h' : (⌊d⌋ : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_iff.mpr h
      linarith only [hhi, h']
  filter_upwards [eventually_all.mpr one] with w hw a using hw a.1 a.2

/-- Strict order relative to a moving front also persists. -/
private theorem order_near (p : Row) (a : Lift p) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ b : Lift p,
      (pos p b 0 < pos p a 0 → pos p b h < pos p a h) ∧
      (pos p a 0 < pos p b 0 → pos p a h < pos p b h) := by
  have hc : Continuous (fun h => (h, pos p a h)) := by unfold pos; fun_prop
  exact (hc.tendsto 0).eventually (sides p (pos p a 0))

/-- For a nonempty row we can take the largest of finitely many
predecessors, one obtained by rounding down for each label. -/
private theorem predecessor (hm : p.m ≠ 0) (y : ℝ) :
    ∃ a : Lift p, pos p a 0 ≤ y ∧ ∀ b, pos p b 0 ≤ y → pos p b 0 ≤ pos p a 0 := by
  let last (i : Fin p.m) : Lift p := (i, ⌊y - (p.front i).x⌋)
  have ne : (Finset.univ : Finset (Fin p.m)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, best⟩ := Finset.exists_max_image _ (fun i => pos p (last i) 0) ne
  refine ⟨last i, ?_, ?_⟩
  · simp only [last, pos, mul_zero, add_zero]
    linarith only [Int.floor_le (y - (p.front i).x)]
  · rintro ⟨k,l⟩ hl
    refine le_trans ?_ (best k (Finset.mem_univ _))
    simp only [last, pos, mul_zero, add_zero] at hl ⊢
    exact add_le_add_right (Int.cast_le.mpr (Int.le_floor.mpr (by linarith only [hl]))) _

/-- A neighborhood of a lifted front has exactly its two prescribed
states, separated by its affine trajectory. -/
theorem Ordinary.at_front (o : Ordinary p W)
    (hp : ∀ i, (p.front i).x ∈ Ico z (z+1)) (a : Lift p) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (0, pos p a 0),
      W w.1 w.2 = jump (p.front a.1).left (p.front a.1).right (pos p a w.1) w.2 := by
  have fst : Tendsto Prod.fst (𝓝 ((0 : ℝ), pos p a 0)) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [sides p (pos p a 0), fst.eventually (order_near p a),
    fst.eventually o.states] with w side ord gaps
  unfold jump
  split
  · rename_i hx
    refine gaps.left a _ hx ?_
    intro b hb
    rcases lt_trichotomy (pos p b 0) (pos p a 0) with h | h | h
    · exact (hb.asymm ((side b).1 h)).elim
    · rw [o.separated hp h]
    · exact ((ord b).2 h).le
  · rename_i hx
    refine gaps.right a _ (le_of_not_gt hx) ?_
    intro b hb
    rcases lt_trichotomy (pos p b 0) (pos p a 0) with h | h | h
    · exact ((ord b).1 h).le
    · rw [o.separated hp h]
    · exact (hb.not_gt ((side b).2 h)).elim

/-- In a gap the same predecessor remains immediately to the left of
all nearby observations. This includes observations across the seam. -/
theorem Ordinary.in_gap (o : Ordinary p W)
    (hp : ∀ i, (p.front i).x ∈ Ico z (z+1)) (hy : ∀ a, pos p a 0 ≠ y) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (0,y), W w.1 w.2 = W 0 y := by
  have fst : Tendsto Prod.fst (𝓝 ((0 : ℝ), y)) (𝓝 0) := continuous_fst.tendsto _
  by_cases hm : p.m = 0
  · filter_upwards [fst.eventually (o.empty hm)] with w hw
    exact (hw w.2).trans ((o.empty hm).self_of_nhds y).symm
  obtain ⟨a, ha, best⟩ := predecessor hm y
  have h0 := o.states.self_of_nhds.right a y ha best
  filter_upwards [sides p y, fst.eventually (order_near p a),
    fst.eventually o.states] with w side ord gaps
  refine Eq.trans (gaps.right a _ ((side a).1 (ha.lt_of_ne (hy a))).le ?_) h0.symm
  intro b hb
  have hby : pos p b 0 ≤ y := le_of_not_gt fun h => hb.not_gt ((side b).2 h)
  rcases (best b hby).eq_or_lt with he | hl
  · rw [o.separated hp he]
  · exact ((ord b).1 hl).le

/-- Extract a fixed spatial interval valid throughout a neighborhood
of elapsed time zero, including the initial slice. -/
private theorem rectangle {P : ℝ → ℝ → Prop}
    (h : ∀ᶠ w : ℝ × ℝ in 𝓝 (0,y), P w.1 w.2) :
    ∃ a b, y ∈ Ioo a b ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ Ioo a b, P t x := by
  rw [nhds_prod_eq] at h
  obtain ⟨U, hu, V, hv, sub⟩ := mem_prod_iff.mp h
  obtain ⟨a,b,hy,hv'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  refine ⟨a,b,hy,?_⟩
  filter_upwards [hu] with t ht x hx using sub (a := (t,x)) ⟨ht,hv' hx⟩

variable {G : Gas} {base : State} {L : LineSolver G base}
  {F : State → State → Profile} {V : Flow} {u v : State} {a b : ℝ}

/-- Transfer the single model at zero into a smaller interval about y.
The only comparison of distinct solutions here is E3, in the pointwise
form for right traces already proved by LineSolver.line_agree. -/
theorem Isolated.transfer (iso : Isolated L F) (hv : L.line V)
    (hu : dist u base ≤ L.smallRadius) (hv' : dist v base ≤ L.smallRadius)
    (hy : y ∈ Ioo a b) (h0 : EqOn (V 0) (jump u v y) (Ioo a b)) :
    ∃ c d, y ∈ Ioo c d ∧ Ioo c d ⊆ Ioo a b ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ x : ℝ, x ∈ Ioo c d → V h x = ray (F u v) y h x := by
  obtain ⟨R, r, hr, hrpos, init, model⟩ := iso.model u v hu hv'
  let l := max a (y-r)
  let m := min b (y+r)
  have hl : l < y := max_lt hy.1 (by linarith)
  have hm : y < m := lt_min hy.2 (by linarith)
  obtain ⟨c, hlc, hcy⟩ := exists_between hl
  obtain ⟨d, hyd, hdm⟩ := exists_between hm
  have inside (x : ℝ) (hx : x ∈ Ioo l m) : x ∈ Ioo a b ∧ x-y ∈ Ioo (-r) r := by
    obtain ⟨hax, hx'⟩ := max_lt_iff.mp hx.1
    obtain ⟨hxb, hx''⟩ := lt_min_iff.mp hx.2
    exact ⟨⟨hax,hxb⟩, by constructor <;> linarith⟩
  have sub : Ioo c d ⊆ Ioo l m := Ioo_subset_Ioo hlc.le hdm.le
  refine ⟨c,d,⟨hcy,hyd⟩,fun x hx => (inside x (sub hx)).1,?_⟩
  have tr := L.translate hr (-y)
  have he : EqOn (V 0) (fun x => R 0 (x + -y)) (Ioo l m) := by
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := inside x hx
    change V 0 x = R 0 (x-y)
    rw [h0 hx₁, init hx₂]
    simp [jump, sub_neg]
  have ht : Tendsto (fun h => L.speed * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have tid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using tid.const_mul L.speed
  filter_upwards [model, ht.eventually_lt_const (sub_pos.mpr hlc),
    ht.eventually_lt_const (sub_pos.mpr hdm), Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)]
    with h hmodel nearL nearR time
  have hh : h ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self time
  filter_upwards [(measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae hmodel]
    with x hx
  intro hx'
  have hxcone : x ∈ L.cone l m h := by
    constructor <;> linarith only [nearL, nearR, hx'.1, hx'.2]
  exact (L.line_agree hv tr he hh hxcone).trans (hx (inside x (sub hx')).2)

/-- On an affine two-state patch the state bounds for the isolated
problem follow by sampling the initial slice on the two sides. -/
private theorem patch (iso : Isolated L F) (hv : L.line V)
    (small : ∀ x, dist (W 0 x) base ≤ L.smallRadius)
    (init : EqOn (V 0) (W 0) (Ioo a b)) (hy : y ∈ Ioo a b) (q : ℝ)
    (law : ∀ᶠ w : ℝ × ℝ in 𝓝 (0,y), W w.1 w.2 = jump u v (y + q*w.1) w.2) :
    ∃ c d, y ∈ Ioo c d ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ x : ℝ, x ∈ Ioo c d →
      W h x = ray (jump u v q) y h x ∧ V h x = ray (F u v) y h x := by
  obtain ⟨l,m,hlm,move⟩ := rectangle (P := fun t x => W t x = jump u v (y+q*t) x) law
  have initial : EqOn (W 0) (jump u v y) (Ioo l m) := by
    intro x hx
    simpa only [mul_zero, add_zero] using move.self_of_nhds x hx
  obtain ⟨x, hlx, hxy⟩ := exists_between hlm.1
  have hu := small x
  have hu' := initial (show x ∈ Ioo l m from ⟨hlx,hxy.trans hlm.2⟩)
  rw [hu', jump, ite_eq_left hxy] at hu
  have hv' := small y
  rw [initial hlm, jump, ite_eq_right (lt_irrefl _)] at hv'
  have hy' : y ∈ Ioo (max a l) (min b m) := by
    rw [← Ioo_inter_Ioo]
    exact ⟨hy,hlm⟩
  have he : EqOn (V 0) (jump u v y) (Ioo (max a l) (min b m)) := by
    rw [← Ioo_inter_Ioo]
    exact fun _ hx => (init hx.1).trans (initial hx.2)
  obtain ⟨c,d,hcd,sub,fan⟩ := iso.transfer hv hu hv' hy' he
  rw [← Ioo_inter_Ioo] at sub
  refine ⟨c,d,hcd,?_⟩
  filter_upwards [fan, move.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with h hfan step hh
  have posh : 0 < h := hh
  filter_upwards [hfan] with x hx
  intro hmem
  refine ⟨?_, hx hmem⟩
  rw [step x (sub hmem).2]
  simp only [ray, jump, div_lt_iff₀ posh, sub_lt_iff_lt_add']

/-- Uniformize local comparison on a compact set. Only finitely many
time restrictions and spatial exceptional sets are combined. -/
private theorem finite_cover {K : Set ℝ} (hK : IsCompact K) {P : ℝ → ℝ → Prop}
    (patches : ∀ y ∈ K, ∃ c d, y ∈ Ioo c d ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ x : ℝ, x ∈ Ioo c d → P h x) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ x : ℝ, x ∈ K → P h x := by
  choose c d hcd using fun y : K => patches y y.property
  obtain ⟨t, sub⟩ := hK.elim_finite_subcover (fun y => Ioo (c y) (d y))
    (fun _ => isOpen_Ioo) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩, (hcd ⟨y,hy⟩).1⟩)
  filter_upwards [(eventually_all_finset t).mpr (fun i _ => (hcd i).2)] with h hh
  filter_upwards [(eventually_all_finset t).mpr hh] with x hx
  intro hxK
  obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.mp (sub hxK)
  exact hx i hi hmem

/-- The local comparison on an arbitrary compact subset of the initial
agreement interval. This works for a translated period and includes
copies with negative or arbitrarily large indices. -/
theorem Ordinary.compare (o : Ordinary p W)
    (hp : ∀ i, (p.front i).x ∈ Ico z (z+1))
    (iso : Isolated L F)
    (fans : ∀ i, (p.front i).fan = F (p.front i).left (p.front i).right)
    (small : ∀ x, dist (W 0 x) base ≤ L.smallRadius)
    (hv : L.line V) (init : EqOn (V 0) (W 0) (Ioo a b))
    {K : Set ℝ} (hK : IsCompact K) (sub : K ⊆ Ioo a b) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ x : ℝ, x ∈ K → W h x ≠ V h x →
      ∃ (i : Fin p.m) (j : ℤ),
        W h x = (p.front i).stepAt j h x ∧ V h x = (p.front i).exactAt j h x := by
  apply finite_cover hK
  intro y hy
  by_cases hit : ∃ a, pos p a 0 = y
  · obtain ⟨i,rfl⟩ := hit
    have law := o.at_front hp i
    have law' : ∀ᶠ w : ℝ × ℝ in 𝓝 (0, pos p i 0),
        W w.1 w.2 = jump (p.front i.1).left (p.front i.1).right
          (pos p i 0 + (p.front i.1).speed * w.1) w.2 := by
      simpa only [pos, mul_zero, add_zero] using law
    obtain ⟨c,d,hcd,fit⟩ := patch iso hv small init (sub hy) _ law'
    refine ⟨c,d,hcd,?_⟩
    filter_upwards [fit] with h hh
    filter_upwards [hh] with x hx
    intro hmem _
    refine ⟨i.1, i.2, ?_⟩
    simpa only [Front.stepAt, Front.exactAt, fans, pos, mul_zero, add_zero] using hx hmem
  · have law : ∀ᶠ w : ℝ × ℝ in 𝓝 (0,y),
        W w.1 w.2 = jump (W 0 y) (W 0 y) (y + 0*w.1) w.2 := by
      simpa only [jump, ite_self] using o.in_gap hp (not_exists.mp hit)
    obtain ⟨c,d,hcd,fit⟩ := patch iso hv small init (sub hy) _ law
    refine ⟨c,d,hcd,?_⟩
    filter_upwards [fit] with h hh
    filter_upwards [hh] with x hx
    intro hmem hne
    obtain ⟨hstep,hfan⟩ := hx hmem
    apply (hne _).elim
    rw [hstep,hfan]
    simp only [ray, jump, ite_self, iso.diagonal _ (small y)]

/-- At positive elapsed time the closure of the current window already
lies strictly inside the original cutoff. It contains every later window. -/
theorem Ordinary.resolve_at (o : Ordinary p W)
    (hp : ∀ i, (p.front i).x ∈ Ico z (z+1))
    (iso : Isolated L F)
    (fans : ∀ i, (p.front i).fan = F (p.front i).left (p.front i).right)
    (small : ∀ x, dist (W 0 x) base ≤ L.smallRadius)
    {τ : ℝ} (hτ : 0 < τ) (hv : L.line V)
    (init : V 0 = truncate base (W 0) (start L) (finish L)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ x : ℝ,
      x ∈ Ioo (start L + shrink L*(τ+h)) (finish L - shrink L*(τ+h)) →
      W h x ≠ V h x → ∃ (i : Fin p.m) (j : ℤ),
        W h x = (p.front i).stepAt j h x ∧ V h x = (p.front i).exactAt j h x := by
  have he : EqOn (V 0) (W 0) (Ioo (start L) (finish L)) := by
    rw [init]
    exact (truncate_eq _ _ _ _).mono Ioo_subset_Icc_self
  have hs : 0 < shrink L := add_pos_of_nonneg_of_pos L.speed_nonneg zero_lt_one
  let K := Icc (start L + shrink L*τ) (finish L - shrink L*τ)
  have sub : K ⊆ Ioo (start L) (finish L) := by
    rintro x ⟨hl,hr⟩
    constructor <;> linarith only [hl,hr,mul_pos hs hτ]
  filter_upwards [o.compare hp iso fans small hv he isCompact_Icc sub,
    self_mem_nhdsWithin] with h hh ht
  have posh : 0 < h := ht
  filter_upwards [hh] with x hx
  rintro ⟨hl,hr⟩
  exact hx (by constructor <;> linarith only [hl,hr,mul_pos hs posh])

variable {r : Run} {rows : ℝ → Row} {s C ε : ℝ}

/-- The resolve field of RunInput.Path. The distinguished time in the
physical description is absolute, while τ is elapsed time since restart. -/
theorem resolve (iso : Isolated L F)
    (rep : ∀ t ∈ Icc s (s+1), (rows t).Represents r t (start L) C ε)
    (small : ∀ τ ∈ Icc (0 : ℝ) 1, Small base (r.profile (s+τ)) L.smallRadius)
    (physical : ∀ᵐ τ : ℝ, τ ∈ Ioo (0 : ℝ) 1 →
      Ordinary (rows (s+τ)) (fun h => r.profile (s+τ+h)) ∧
        ∀ i, let f := (rows (s+τ)).front i; f.fan = F f.left f.right) :
    ∀ᵐ τ : ℝ, τ ∈ Ioo (0 : ℝ) 1 →
    ∀ V : Flow, L.line V → V 0 = truncate base (r.profile (s+τ)) (start L) (finish L) →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ x : ℝ,
      x ∈ Ioo (start L + shrink L*(τ+h)) (finish L - shrink L*(τ+h)) →
      r.profile (s+(τ+h)) x ≠ V h x → ∃ (i : Fin (rows (s+τ)).m) (j : ℤ),
        r.profile (s+(τ+h)) x = ((rows (s+τ)).front i).stepAt j h x ∧
        V h x = ((rows (s+τ)).front i).exactAt j h x := by
  filter_upwards [physical] with τ hτ
  intro ht V hv init
  obtain ⟨o,fans⟩ := hτ ht
  have row := rep (s+τ) ⟨le_add_of_nonneg_right ht.1.le, add_le_add_right ht.2.le _⟩
  have bound := (small τ (Ioo_subset_Icc_self ht)).2.1
  have h := o.resolve_at (fun i => (row.valid i).1) iso fans
    (by simpa only [add_zero] using bound) ht.1 hv (by simpa only [add_zero] using init)
  simpa only [add_assoc] using h

/-- Assemble the actual path from physical rows off a countable set of
absolute event times. Time Lipschitz continuity is a separate input. -/
theorem path (iso : Isolated L F)
    (rep : ∀ t ∈ Icc s (s+1), (rows t).Represents r t (start L) C ε)
    (small : ∀ τ ∈ Icc (0 : ℝ) 1, Small base (r.profile (s+τ)) L.smallRadius)
    (lip : TimeLip (fun τ => r.profile (s+τ)) (start L) (finish L))
    {events : Set ℝ} (count : events.Countable)
    (physical : ∀ t ∈ Ioo s (s+1), t ∉ events →
      Ordinary (rows t) (fun h => r.profile (t+h)) ∧
        ∀ i, let f := (rows t).front i; f.fan = F f.left f.right) :
    RunInput.Path L r rows s C ε := by
  refine ⟨rep, small, lip, resolve iso rep small ?_⟩
  filter_upwards [(count.image (fun t => t-s)).ae_notMem volume] with τ hτ
  intro ht
  apply physical (s+τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact fun he => hτ ⟨s+τ,he,by ring⟩

end LocalFans
end PeriodicEuler
end
end
