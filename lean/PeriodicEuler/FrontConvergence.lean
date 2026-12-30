-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Step
public import PeriodicEuler.Localize

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PeriodicEuler
namespace FrontConvergence

/-! §2, local theory. Compare a tracking path with the line semigroup on a
shrinking interval. The comparison formula is independent of front tracking.
The Riemann hypotheses below describe profiles in the similarity variable.
All space and time errors are integrated with respect to Lebesgue measure. -/

/-- Spatial L¹ distance for ordered endpoints. -/
def gap (a b : ℝ) (u v : Profile) : ℝ := ∫ x in a..b, dist (u x) (v x)

/-- An integrable spatial majorant of the discrepancy, with its total cost.
This also handles fronts whose fans are clipped by a moving endpoint. -/
def Cost (u v : Profile) (B : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Integrable g ∧ (∀ x, dist (u x) (v x) ≤ g x) ∧ (∫ x, g x) ≤ B

variable {u v w : Profile} {a b B D C ε p h l r : ℝ}

theorem Cost.mono (hc : Cost u v B) (hb : B ≤ D) : Cost u v D := by
  obtain ⟨g,hi,hg,he⟩ := hc
  exact ⟨g,hi,hg,he.trans hb⟩

theorem Cost.add (hu : Cost u v B) (hv : Cost v w D) : Cost u w (B + D) := by
  obtain ⟨f,hi,hf,h₁⟩ := hu
  obtain ⟨g,hj,hg,h₂⟩ := hv
  refine ⟨fun x => f x + g x,hi.add hj,
    fun x => (dist_triangle _ (v x) _).trans (add_le_add (hf x) (hg x)),?_⟩
  rw [integral_add hi hj]
  exact add_le_add h₁ h₂

/-- A discrepancy of height B supported between the two rays has cost
at most elapsed time times the separation of their speeds times B. -/
theorem ray_cost (hh : 0 < h) (hlr : l ≤ r)
    (outside : ∀ z, z < l ∨ r < z → u z = v z)
    (inside : ∀ z ∈ Icc l r, dist (u z) (v z) ≤ B) (p : ℝ) :
    Cost (fun x => u ((x-p)/h)) (fun x => v ((x-p)/h)) (h * ((r-l) * B)) := by
  have hab : p + h*l ≤ p + h*r := by gcongr
  refine ⟨(Icc (p+h*l) (p+h*r)).indicator (fun _ => B),
    (integrable_indicator_iff measurableSet_Icc).mpr integrableOn_const,?_,?_⟩
  · intro x
    have hm : x ∈ Icc (p+h*l) (p+h*r) ↔ (x-p)/h ∈ Icc l r := by
      simp only [mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    by_cases hx : x ∈ Icc (p+h*l) (p+h*r)
    · rw [indicator_of_mem hx]
      exact inside _ (hm.mp hx)
    · dsimp only
      rw [indicator_of_notMem hx, outside _ (by
        have hn := mt hm.mpr hx
        simp only [mem_Icc, not_and_or, not_le] at hn
        exact hn), dist_self]
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hab,
      smul_eq_mul]
    exact le_of_eq (by ring)

/-- A single jump travelling at speed s, in similarity coordinates. -/
def jump (left right : State) (s : ℝ) : Profile :=
  fun z => if z < s then left else right

/-- Step and exact Riemann profile, centered at p and observed after time h. -/
def ray (f : Profile) (p h : ℝ) : Profile := fun x => f ((x-p)/h)

/-- Perturbing the speed changes a step only between the old and new rays. -/
theorem speed_cost {left right : State} {s t σ : ℝ} (hh : 0 < h)
    (hs : |s-t| ≤ ε) (hj : dist left right ≤ C * |σ|) (p : ℝ) :
    Cost (ray (jump left right s) p h) (ray (jump left right t) p h)
      (h * (C * ε * |σ|)) := by
  have hd := dist_nonneg.trans hj
  have hw : max s t - min s t ≤ ε := by
    rcases le_total s t with hst | hst
    · rw [max_eq_right hst, min_eq_left hst]
      linarith [(abs_le.mp hs).1]
    · rw [max_eq_left hst, min_eq_right hst]
      exact (abs_le.mp hs).2
  refine (ray_cost (u := jump left right s) (v := jump left right t) hh
    (l := min s t) (r := max s t) min_le_max ?_ ?_ p (B := C * |σ|)).mono ?_
  · intro z hz
    rcases hz with hz | hz
    · simp [jump, (lt_min_iff.mp hz).1, (lt_min_iff.mp hz).2]
    · simp [jump, (max_lt_iff.mp hz).1.not_gt, (max_lt_iff.mp hz).2.not_gt]
  · intro z _
    unfold jump
    split_ifs <;> first | exact hj | exact (dist_comm _ _).le.trans hj | simpa using hd
  · apply mul_le_mul_of_nonneg_left _ hh.le
    exact (mul_le_mul_of_nonneg_right hw hd).trans_eq (by ring)

/-- The exact fan agrees with the two exterior states and stays within
the given distance of both states in its interior. -/
structure Fan (left right : State) (f : Profile) (l r H : ℝ) : Prop where
  before : ∀ z, z < l → f z = left
  after : ∀ z, r < z → f z = right
  height : ∀ z ∈ Icc l r, dist left (f z) ≤ H ∧ dist right (f z) ≤ H

variable {left right : State} {f : Profile} {s σ : ℝ}

theorem Fan.cost (hf : Fan left right f l r B) (hh : 0 < h) (hs : s ∈ Icc l r)
    (p : ℝ) : Cost (ray (jump left right s) p h) (ray f p h) (h * ((r-l)*B)) := by
  apply ray_cost hh (hs.1.trans hs.2)
  · intro z hz
    rcases hz with hz | hz
    · simp [jump, hz.trans_le hs.1, hf.before z hz]
    · simp [jump, (hs.2.trans_lt hz).not_gt, hf.after z hz]
  · intro z hz
    unfold jump
    split
    · exact (hf.height z hz).1
    · exact (hf.height z hz).2

/-- The nominal rarefaction step uses the mean speed. Fan width and
height each give one power of strength before applying the mesh bound. -/
theorem rarefaction_cost (hh : 0 < h) (hc : 0 ≤ C) (hlr : l ≤ r)
    (hw : r-l ≤ C * |σ|) (hm : |σ| ≤ 2*ε) (hf : Fan left right f l r (C * |σ|))
    (p : ℝ) : Cost (ray (jump left right ((l+r)/2)) p h) (ray f p h)
      (h * (2*C^2 * ε * |σ|)) := by
  refine (hf.cost hh (s := (l+r)/2) ⟨by linarith,by linarith⟩ p).mono ?_
  apply mul_le_mul_of_nonneg_left _ hh.le
  have hw' := hw.trans (mul_le_mul_of_nonneg_left hm hc)
  exact (mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ C * |σ|)).trans_eq (by ring)

/-- For a nonphysical jump, the speed interval covering the jump and
the exact fan has bounded width. Only the height is small. -/
theorem nonphysical_cost (hh : 0 < h) (hc : 0 ≤ C) (hs : s ∈ Icc l r)
    (hw : r-l ≤ C) (hf : Fan left right f l r (C * dist left right)) (p : ℝ) :
    Cost (ray (jump left right s) p h) (ray f p h) (h * (C^2 * dist left right)) := by
  refine (hf.cost hh hs p).mono ?_
  apply mul_le_mul_of_nonneg_left _ hh.le
  exact (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ C * dist left right)).trans_eq
    (by ring)


inductive Kind where
  | shock (σ speed : ℝ)
  | rare (σ lo hi : ℝ)
  | contact
  | nonphysical (lo hi : ℝ)

/-- One front in the first period of the comparison window. The exact
Riemann solver at this jump has similarity profile `fan`. -/
structure Front where
  x : ℝ
  left : State
  right : State
  speed : ℝ
  fan : Profile
  kind : Kind

namespace Front

variable (q : Front)

def sound : ℝ :=
  match q.kind with
  | .shock σ _ | .rare σ _ _ => |σ|
  | _ => 0

def extra : ℝ :=
  match q.kind with
  | .nonphysical _ _ => dist q.left q.right
  | _ => 0

/-- Only geometric bounds on the solver and the front tracking conventions.
Neither an integrated error nor convergence is assumed here. -/
def Valid (C ε : ℝ) : Prop :=
  match q.kind with
  | .shock σ v =>
    |q.speed - v| ≤ ε ∧ dist q.left q.right ≤ C * |σ| ∧ q.fan = jump q.left q.right v
  | .rare σ l r =>
    |q.speed - (l+r)/2| ≤ ε ∧ dist q.left q.right ≤ C * |σ| ∧
    l ≤ r ∧ r-l ≤ C * |σ| ∧ |σ| ≤ 2*ε ∧ Fan q.left q.right q.fan l r (C * |σ|)
  | .contact => q.speed = 0 ∧ q.fan = jump q.left q.right 0
  | .nonphysical l r => q.speed ∈ Icc l r ∧ r-l ≤ C ∧
    Fan q.left q.right q.fan l r (C * dist q.left q.right)

def stepAt (j : ℤ) (h : ℝ) : Profile :=
  ray (jump q.left q.right q.speed) (q.x + j) h

def exactAt (j : ℤ) (h : ℝ) : Profile := ray q.fan (q.x + j) h

/-- Both costs apply to a rarefaction with a perturbed speed. Contacts
are stationary and incur no cost. -/
theorem cost (hq : q.Valid C ε) (hc : 0 ≤ C) (he : 0 ≤ ε) (hh : 0 < h) (j : ℤ) :
    Cost (q.stepAt j h) (q.exactAt j h)
      (h * ((C + 2*C^2) * ε * q.sound + C^2 * q.extra)) := by
  unfold stepAt exactAt sound extra
  unfold Valid at hq
  cases hk : q.kind with
  | shock σ v =>
    simp only [hk] at hq
    rw [hq.2.2]
    refine (speed_cost hh hq.1 hq.2.1 _).mono ?_
    simp only [mul_zero, add_zero]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  | rare σ l r =>
    simp only [hk] at hq
    obtain ⟨hs,hj,hl,hw,hm,hf⟩ := hq
    refine ((speed_cost hh hs hj _).add (rarefaction_cost hh hc hl hw hm hf _)).mono ?_
    exact le_of_eq (by ring)
  | contact =>
    simp only [hk] at hq
    rw [hq.1,hq.2]
    exact ⟨fun _ => 0,integrable_zero _ _ _,by simp,by simp⟩
  | nonphysical l r =>
    simp only [hk] at hq
    simpa only [mul_zero, zero_add] using
      nonphysical_cost hh hc hq.1 hq.2.1 hq.2.2 (q.x + j)

/-- The two profiles coincide outside some bounded speed interval.
The interval need not be uniform in the mesh or even in the front. -/
theorem support (hq : q.Valid C ε) :
    ∃ l r : ℝ, ∀ z, jump q.left q.right q.speed z ≠ q.fan z → z ∈ Icc l r := by
  have tails : ∃ l r : ℝ, (∀ z, z < l → q.fan z = q.left) ∧
      (∀ z, r < z → q.fan z = q.right) := by
    unfold Valid at hq
    cases hk : q.kind with
    | shock σ v =>
      simp only [hk] at hq
      rw [hq.2.2]
      exact ⟨v,v,fun _ hz => ite_eq_left hz,fun _ hz => ite_eq_right hz.not_gt⟩
    | rare σ l r =>
      simp only [hk] at hq
      obtain ⟨_,_,_,_,_,hf⟩ := hq
      exact ⟨l,r,hf.before,hf.after⟩
    | contact =>
      simp only [hk] at hq
      rw [hq.2]
      exact ⟨0,0,fun _ hz => ite_eq_left hz,fun _ hz => ite_eq_right hz.not_gt⟩
    | nonphysical l r =>
      simp only [hk] at hq
      exact ⟨l,r,hq.2.2.before,hq.2.2.after⟩
  obtain ⟨l,r,hl,hr⟩ := tails
  refine ⟨min q.speed l,max q.speed r,fun z hz => ⟨?_,?_⟩⟩
  · by_contra! h
    exact hz (by simp [jump, (lt_min_iff.mp h).1, hl z (lt_min_iff.mp h).2])
  · by_contra! h
    exact hz (by simp [jump, (max_lt_iff.mp h).1.not_gt, hr z (max_lt_iff.mp h).2])

end Front

/-- On the interval, each point of disagreement comes from a listed pair
of profiles. This needs no disjointness or integration of a moving partition. -/
theorem gap_le_sum {ι : Type*} [Fintype ι] {P Q : ι → Profile} {bills : ι → ℝ}
    (hab : a ≤ b) (hc : ∀ i, Cost (P i) (Q i) (bills i))
    (cover : ∀ᵐ x : ℝ, x ∈ Ioo a b → u x ≠ v x →
      ∃ i, u x = P i x ∧ v x = Q i x) :
    gap a b u v ≤ ∑ i, bills i := by
  choose g hi hg hb using hc
  have hn (i : ι) (x : ℝ) : 0 ≤ g i x := dist_nonneg.trans (hg i x)
  have hsum : Integrable (fun x => ∑ i, g i x) :=
    integrable_finsetSum _ fun i _ => hi i
  unfold gap
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  calc
    _ ≤ ∫ x in Ioo a b, ∑ i, g i x := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => dist_nonneg) hsum.integrableOn
      filter_upwards [ae_restrict_of_ae cover, ae_restrict_mem measurableSet_Ioo] with x hx hmem
      by_cases he : u x = v x
      · simp only [he,dist_self]
        exact Finset.sum_nonneg fun i _ => hn i x
      obtain ⟨i,hu,hv⟩ := hx hmem he
      rw [hu,hv]
      exact (hg i x).trans (Finset.single_le_sum (fun k _ => hn k x) (Finset.mem_univ i))
    _ ≤ ∫ x, ∑ i, g i x := setIntegral_le_integral hsum
        (ae_of_all _ fun x => Finset.sum_nonneg fun i _ => hn i x)
    _ ≤ ∑ i, bills i := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      exact Finset.sum_le_sum fun i _ => hb i

/-- Local rate per unit mesh for N copies of a period with sound mass at
most M. The last term pays for the total nonphysical strength per period. -/
def rate (N : ℕ) (C M : ℝ) : ℝ := N * ((C + 2*C^2) * M + C^2)

variable {N m : ℕ} {q : Fin m → Front} {M : ℝ}

/-- One-period mass bounds suffice on the covering line. The indices are
the copy number and the front in the period, respectively. -/
theorem local_cost (hab : a ≤ b) (hh : 0 < h) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (valid : ∀ i, (q i).Valid C ε)
    (sound : ∑ i, (q i).sound ≤ M) (extra : ∑ i, (q i).extra ≤ ε)
    (cover : ∀ᵐ x : ℝ, x ∈ Ioo a b → u x ≠ v x →
      ∃ k : Fin N × Fin m, u x = (q k.2).stepAt (k.1 : ℕ) h x ∧ v x = (q k.2).exactAt (k.1 : ℕ) h x) :
    gap a b u v ≤ h * (rate N C M * ε) := by
  refine (gap_le_sum hab (fun k : Fin N × Fin m =>
    (q k.2).cost (valid k.2) hc he hh (k.1 : ℕ)) cover).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib]
  calc
    _ ≤ (N : ℝ) * (h * ((C + 2*C^2) * ε * M + C^2 * ε)) := by gcongr
    _ = _ := by unfold rate; ring

theorem gap_nonneg (hab : a ≤ b) (u v : Profile) : 0 ≤ gap a b u v :=
  intervalIntegral.integral_nonneg_of_forall hab fun _ => dist_nonneg

theorem gap_congr (hab : a ≤ b) (u : Profile) (he : EqOn v w (Ioo a b)) :
    gap a b u v = gap a b u w :=
  intervalIntegral.integral_congr_Ioo_of_le hab fun _ hx => congrArg _ (he hx)

private theorem period_integrable (hu : PeriodBV u) (a b : ℝ) :
    IntervalIntegrable u volume a b :=
  hu.1.intervalIntegrable₀ one_ne_zero
    (hu.2.2.intervalIntegrable (by rw [uIcc_of_le zero_le_one])) a b

theorem dist_integrable (hu : PeriodBV u) (hv : PeriodBV v) (a b : ℝ) :
    IntervalIntegrable (fun x => dist (u x) (v x)) volume a b := by
  simp only [dist_eq_norm]
  exact ((period_integrable hu a b).sub (period_integrable hv a b)).norm

/-- Periodicity controls the initial error on an arbitrary larger window.
No comparison between the constants in the two far tails is needed. -/
theorem gap_periods (hu : PeriodBV u) (hv : PeriodBV v)
    (hab : a ≤ b) (hlen : b-a ≤ (N : ℝ)) :
    gap a b u v ≤ N * gap 0 1 u v := by
  have hp : Function.Periodic (fun x => dist (u x) (v x)) 1 := by
    intro x
    simp only [hu.1 x,hv.1 x]
  unfold gap
  refine (intervalIntegral.integral_mono_interval le_rfl hab
    (show b ≤ a + N by linarith) (ae_of_all _ fun _ => dist_nonneg)
    (dist_integrable hu hv _ _)).trans_eq ?_
  have he := hp.intervalIntegral_add_zsmul_eq (N : ℤ) a (dist_integrable hu hv)
  rw [hp.intervalIntegral_add_eq a 0] at he
  simpa [zsmul_eq_mul] using he

open Localize

variable {G : Gas} {base : State} {L : LineSolver G base} {K t δ : ℝ} {U W : Flow}

/-- Lipschitz continuity in time on the fixed spatial window. The
constant may depend on the particular comparison path. -/
def TimeLip (W : Flow) (a b : ℝ) : Prop :=
  ∃ H : ℝ, 0 ≤ H ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    gap a b (W s) (W t) ≤ H * |s-t|

/-- External small-BV line input (Lipschitz semigroup error formula,
§2, Bressan). The endpoints move strictly faster than the propagation
bound. At almost every s the local discrepancy is tested against an
exact line restart from the current data. Only the part of the path
inside the window is used. There are no periodicity or front hypotheses. -/
def LineErrorFormula (L : LineSolver G base) (K : ℝ) : Prop :=
  ∀ (V W : Flow) (a b d t : ℝ) (g : ℝ → ℝ), L.line V → L.speed < d →
    t ∈ Icc (0 : ℝ) 1 → a + d*t ≤ b - d*t →
    (∀ s ∈ Icc (0 : ℝ) 1, LineData base L.radius (truncate base (W s) a b)) →
    TimeLip W a b → IntervalIntegrable g volume 0 t →
    (∀ᵐ s : ℝ, s ∈ Ioo (0 : ℝ) t →
      ∃ R : Flow, L.line R ∧ EqOn (R 0) (W s) (Ioo a b) ∧
        ∀ᶠ h in 𝓝[>] (0 : ℝ), gap (a + d*(s+h)) (b - d*(s+h)) (W (s+h)) (R h)
          ≤ h * g s) →
    gap (a + d*t) (b - d*t) (W t) (V t) ≤
      K * (gap a b (W 0) (V 0) + ∫ s in (0 : ℝ)..t, g s)

/-- Use the very same cutoff as `LineSolver.Patched.window` for [0,1]. -/
def start (L : LineSolver G base) : ℝ := 0 - L.speed - 1
def finish (L : LineSolver G base) : ℝ := 1 + L.speed + 1
def shrink (L : LineSolver G base) : ℝ := L.speed + 1

theorem inside (L : LineSolver G base) (ht : t ∈ Icc (0 : ℝ) 1) :
    start L + shrink L*t ≤ 0 ∧ 1 ≤ finish L - shrink L*t := by
  have h := mul_le_of_le_one_right (show 0 ≤ shrink L by
    unfold shrink; linarith [L.speed_nonneg]) ht.2
  unfold start finish shrink at *
  constructor <;> linarith

/-- For fixed s > 0 the moving window has a positive margin on both
sides. For small h every copy causing a discrepancy inside it must have
started in the original window. Convert its integer shift to a finite
index using the same period count as in the BV localization. -/
theorem copy_index {s : ℝ} (hs : 0 < s) (f : Front)
    (hx : f.x ∈ Ico (start L) (start L + 1)) (hf : f.Valid C ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ (j : ℤ) (x : ℝ),
      x ∈ Ioo (start L + shrink L*(s+h)) (finish L - shrink L*(s+h)) →
      f.stepAt j h x ≠ f.exactAt j h x → ∃ k : Fin L.periods, ((k : ℕ) : ℤ) = j := by
  obtain ⟨l,r,hf'⟩ := f.support hf
  have hd : 0 < shrink L := by unfold shrink; linarith [L.speed_nonneg]
  have tiny (z : ℝ) : ∀ᶠ h in 𝓝[>] (0 : ℝ), h*z < shrink L*s := by
    have ht : Tendsto (fun h : ℝ => h*z) (𝓝[>] 0) (𝓝 (0*z)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const z
    exact ht.eventually_lt_const (by simpa using mul_pos hd hs)
  filter_upwards [tiny r,tiny (-l),self_mem_nhdsWithin] with h hr hl hh
  have hp : 0 < h := hh
  intro j x hmem hne
  have hz := hf' ((x - (f.x+j))/h) hne
  have h₁ := (le_div_iff₀ hp).mp hz.1
  have h₂ := (div_le_iff₀ hp).mp hz.2
  have hleft : (-1 : ℤ) < j := by
    have : (-1 : ℝ) < (j : ℝ) := by linarith [hx.2,hmem.1,mul_pos hd hp]
    exact_mod_cast this
  have hright : j < (L.periods : ℤ) := by
    have len : finish L - start L ≤ (L.periods : ℝ) := by
      unfold start finish LineSolver.periods
      linarith [Nat.le_ceil (2 * L.speed + 4)]
    have : (j : ℝ) < (L.periods : ℝ) := by linarith [hx.1,hmem.2,mul_pos hd hp]
    exact_mod_cast this
  exact ⟨⟨j.toNat,by omega⟩,Int.toNat_of_nonneg (by omega)⟩

/-- At ordinary times, resolve the short forward evolution on this cone
by isolated Riemann problems. The labels describe one period beginning
at the left cutoff. Points where the two evolutions agree need no label.
A is the sound mass per period, possibly depending on time. -/
structure Tracking (L : LineSolver G base) (W : Flow) (A : ℝ → ℝ) (C ε : ℝ) : Prop where
  mesh : 0 ≤ ε
  small : ∀ s ∈ Icc (0 : ℝ) 1, Small base (W s) L.smallRadius
  timeLip : TimeLip W (start L) (finish L)
  resolve : ∀ᵐ s : ℝ, s ∈ Ioo (0 : ℝ) 1 →
    ∀ R : Flow, L.line R → R 0 = truncate base (W s) (start L) (finish L) →
    ∃ (m : ℕ) (q : Fin m → Front),
      (∀ i, (q i).x ∈ Ico (start L) (start L + 1) ∧ (q i).Valid C ε) ∧
      ∑ i, (q i).sound ≤ A s ∧ ∑ i, (q i).extra ≤ ε ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ x : ℝ,
        x ∈ Ioo (start L + shrink L*(s+h)) (finish L - shrink L*(s+h)) →
        W (s+h) x ≠ R h x → ∃ (i : Fin m) (j : ℤ),
          W (s+h) x = (q i).stepAt j h x ∧ R h x = (q i).exactAt j h x

variable {A : ℝ → ℝ}

theorem Tracking.data (hw : Tracking L W A C ε) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    LineData base L.radius (truncate base (W s) (start L) (finish L)) :=
  L.window_data (hw.small s hs) le_rfl zero_le_one (by norm_num)

/-- Supply the pointwise-in-time input of the line formula from the
three front costs. The small forward time may depend on s and the mesh. -/
theorem Tracking.local_error (hw : Tracking L W A C ε) (hc : 0 ≤ C)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, A s ≤ M) :
    ∀ᵐ s : ℝ, s ∈ Ioo (0 : ℝ) 1 →
      ∃ R : Flow, L.line R ∧ EqOn (R 0) (W s) (Ioo (start L) (finish L)) ∧
        ∀ᶠ h in 𝓝[>] (0 : ℝ),
          gap (start L + shrink L*(s+h)) (finish L - shrink L*(s+h)) (W (s+h)) (R h)
            ≤ h * (rate L.periods C M * ε) := by
  filter_upwards [hw.resolve] with s hs
  intro hs'
  have hs₁ := Ioo_subset_Icc_self hs'
  obtain ⟨R,hR,h₀⟩ := L.solve_exact (hw.data s hs₁)
  obtain ⟨m,q,hq,ha,he,cover⟩ := hs hs' R hR h₀
  refine ⟨R,hR,?_,?_⟩
  · rw [h₀]
    exact (truncate_eq _ _ _ _).mono Ioo_subset_Icc_self
  have indices := eventually_all.mpr (fun i => copy_index hs'.1 (q i) (hq i).1 (hq i).2)
  filter_upwards [indices, cover, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hs'.2))] with h hind hcov hh ht
  have hp : 0 < h := hh
  have hu : h < 1-s := ht
  have hin := inside L (t := s+h) ⟨add_nonneg hs'.1.le hp.le, by linarith⟩
  refine local_cost (N := L.periods) (hin.1.trans (zero_le_one.trans hin.2)) hp hc hw.mesh
    (fun i => (hq i).2) (ha.trans (hm s hs₁)) he ?_
  filter_upwards [hcov] with x hx
  intro hmem hne
  obtain ⟨i,j,hstep,hexact⟩ := hx hmem hne
  obtain ⟨k,rfl⟩ := hind i j x hmem (by rwa [← hstep,← hexact])
  exact ⟨(k,i),hstep,hexact⟩

/-- Quantitative estimate on one period. Initial error is replicated
on the window only once. The integrated consistency error is linear in
both the observation time and the mesh. -/
theorem period_bound (formula : LineErrorFormula L K) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (patch : L.Patched u U) (hu : Small base u δ) (hδ : δ ≤ L.smallRadius)
    (hw : Tracking L W A C ε) (hm : ∀ s ∈ Icc (0 : ℝ) 1, A s ≤ M)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    gap 0 1 (W t) (U t) ≤ K * (L.periods * gap 0 1 (W 0) u + t * (rate L.periods C M * ε)) := by
  obtain ⟨V,hV,h₀,hmatch⟩ := patch.window hu hδ zero_le_one (by norm_num)
  have hin := inside L ht
  have hab : start L ≤ finish L := by
    unfold start finish; linarith [L.speed_nonneg]
  have hlen : finish L - start L ≤ (L.periods : ℝ) := by
    unfold start finish LineSolver.periods
    linarith [Nat.le_ceil (2 * L.speed + 4)]
  have ini : gap (start L) (finish L) (W 0) (V 0) ≤ L.periods * gap 0 1 (W 0) u := by
    have he : EqOn (V 0) u (Ioo (start L) (finish L)) := by
      rw [h₀]
      exact (truncate_eq _ _ _ _).mono Ioo_subset_Icc_self
    rw [gap_congr hab _ he]
    exact gap_periods (hw.small 0 ⟨le_rfl,zero_le_one⟩).1 hu.1 hab hlen
  have err := formula V W (start L) (finish L) (shrink L) t (fun _ => rate L.periods C M * ε)
    hV (by unfold shrink; linarith) ht (hin.1.trans (zero_le_one.trans hin.2)) hw.data hw.timeLip
    intervalIntegrable_const ((hw.local_error hc hm).mono fun s hs h =>
      hs ⟨h.1,h.2.trans_le ht.2⟩)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at err
  rw [gap_congr zero_le_one _ ((hmatch t ht).mono Ioo_subset_Icc_self)]
  have hi : IntervalIntegrable (fun x => dist (W t x) (V t x)) volume
      (start L + shrink L*t) (finish L - shrink L*t) := by
    simp only [dist_eq_norm]
    exact ((period_integrable (hw.small t ht).1 _ _).sub
      ((L.bv hV t ht).intervalIntegrable (subset_univ _))).norm
  refine (intervalIntegral.integral_mono_interval hin.1 zero_le_one hin.2
    (ae_of_all _ fun _ => dist_nonneg) hi).trans (err.trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add_left ini _) hk

/-- Identify the real interval integral with the L¹ seminorm in Mathlib,
including the change of the endpoint convention on the period. -/
theorem eLpNorm_eq_gap (hu : PeriodBV u) (hv : PeriodBV v) :
    eLpNorm (u-v) 1 (volume.restrict (Icc (0 : ℝ) 1)) = ENNReal.ofReal (gap 0 1 u v) := by
  have hi : IntegrableOn (u-v) (Icc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (period_integrable hu 0 1)).sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (period_integrable hv 0 1))
  rw [(memLp_one_iff_integrable.mpr hi.integrable).eLpNorm_eq_integral_rpow_norm
    one_ne_zero ENNReal.one_ne_top, gap, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  simp [dist_eq_norm]

theorem tendsto_gap_iff {P : ℕ → Profile} (hp : ∀ᶠ n in atTop, PeriodBV (P n))
    (hu : PeriodBV u) :
    Tendsto (fun n => gap 0 1 (P n) u) atTop (𝓝 0) ↔
    Tendsto (fun n => eLpNorm (P n - u) 1 (volume.restrict (Icc (0 : ℝ) 1))) atTop (𝓝 0) := by
  constructor
  · intro h
    have he := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at he
    exact he.congr' (hp.mono fun _ hn => (eLpNorm_eq_gap hn hu).symm)
  · intro h
    have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at he
    apply he.congr'
    filter_upwards [hp] with n hn
    rw [Function.comp_apply, eLpNorm_eq_gap hn hu, ENNReal.toReal_ofReal
      (gap_nonneg zero_le_one _ _)]

variable {paths : ℕ → Flow} {mass : ℕ → ℝ → ℝ} {mesh : ℕ → ℝ}

/-- Uniform convergence on the closed time slab in spatial L¹. Initial
convergence has no prescribed rate relative to the tracking mesh. -/
theorem uniform_L1 (formula : LineErrorFormula L K) (hk : 0 ≤ K)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (patch : L.Patched u U)
    (hu : Small base u δ) (hδ : δ ≤ L.smallRadius)
    (fine : ∀ᶠ n in atTop, Tracking L (paths n) (mass n) C (mesh n) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, mass n s ≤ M)
    (vanish : Tendsto mesh atTop (𝓝 0))
    (initial : Tendsto (fun n => gap 0 1 (paths n 0) u) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n s => gap 0 1 (paths n s) (U s)) (fun _ => 0)
      atTop (Icc (0 : ℝ) 1) := by
  have lim : Tendsto (fun n => K * ((L.periods : ℝ) * gap 0 1 (paths n 0) u +
      rate L.periods C M * mesh n)) atTop (𝓝 0) := by
    simpa using ((initial.const_mul (L.periods : ℝ)).add
      (vanish.const_mul (rate L.periods C M))).const_mul K
  refine Metric.tendstoUniformlyOn_iff.mpr fun η hη => ?_
  filter_upwards [fine, lim.eventually_lt_const hη] with n hn he
  intro s hs
  rw [dist_zero_left, Real.norm_of_nonneg (gap_nonneg zero_le_one _ _)]
  refine lt_of_le_of_lt ((period_bound formula hk hc patch hu hδ hn.1 hn.2 hs).trans ?_) he
  have hp : 0 ≤ rate L.periods C M * mesh n := by
    have := hn.1.mesh
    unfold rate
    positivity
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_left hp hs.2) _) hk

/-- In particular this is the convergence in measure used for variation
lower semicontinuity. It holds at every observation time. -/
theorem converge (formula : LineErrorFormula L K) (hk : 0 ≤ K)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (patch : L.Patched u U)
    (hu : Small base u δ) (hδ : δ ≤ L.smallRadius)
    (fine : ∀ᶠ n in atTop, Tracking L (paths n) (mass n) C (mesh n) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, mass n s ≤ M)
    (vanish : Tendsto mesh atTop (𝓝 0))
    (initial : Tendsto (fun n => gap 0 1 (paths n 0) u) atTop (𝓝 0))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    TendstoInMeasure (volume.restrict (Icc (0 : ℝ) 1)) (fun n => paths n t) atTop (U t) := by
  have htend := (uniform_L1 formula hk hc hm patch hu hδ fine vanish initial).tendsto_at ht
  exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    ((tendsto_gap_iff (P := fun n => paths n t) (fine.mono fun _ hn => (hn.1.small t ht).1)
      (patch.periodBV hu hδ ht)).mp htend)

open OneStep

/-- Supply the two spatial convergence fields in Lemma 5.2 after a
restart at s. The sound cap comes from the existing stage bootstrap.
Variation and exact sound comparisons remain independent inputs. -/
theorem spatial {runs : ℕ → Run} {err : ℕ → ℝ} {s c α : ℝ}
    (formula : LineErrorFormula L K) (hk : 0 ≤ K) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (patch : L.Patched (U s) (fun τ => U (s+τ)))
    (hu : Small base (U s) δ) (hδ : δ ≤ L.smallRadius)
    (track : ∀ᶠ n in atTop, Tracking L (fun τ => (runs n).profile (s+τ))
      (fun τ => (runs n).sound (s+τ)) C (mesh n))
    (bound : OneStep.Bounded runs b l)
    (vanish : Tendsto mesh atTop (𝓝 0))
    (initial : Tendsto (fun n => gap 0 1 ((runs n).profile s) (U s)) atTop (𝓝 0))
    (ht : t ∈ Icc s (s+1))
    (vel : ∃ᶠ n in atTop, VarLe (velocity ∘ (runs n).profile t) (c * (runs n).sound t + err n))
    (pres : ∃ᶠ n in atTop, VarLe (pressure ∘ (runs n).profile t) (c * (runs n).sound t + err n))
    (exactSound : ∀ q : ℝ, VarLe (velocity ∘ U t) q → VarLe (pressure ∘ U t) q → α ≤ 2*c*q) :
    Spatial runs err (U t) α c t := by
  have ht' : t-s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  have he : s+(t-s) = t := by ring
  refine ⟨?_,?_,vel,pres,exactSound⟩
  · filter_upwards [track] with n hn
    simpa only [he] using (hn.small _ ht').1.1
  have fine : ∀ᶠ n in atTop, Tracking L (fun τ => (runs n).profile (s+τ))
      (fun τ => (runs n).sound (s+τ)) C (mesh n) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, (runs n).sound (s+τ) ≤ 2*b := by
    filter_upwards [track,bound] with n hn hn'
    exact ⟨hn,fun τ _ => (hn' _ (Nat.le_of_lt_succ ((runs n).stage (s+τ)).isLt)).1⟩
  simpa only [he] using converge (paths := fun n τ => (runs n).profile (s+τ))
    (mass := fun n τ => (runs n).sound (s+τ)) formula hk hc (by positivity : 0 ≤ 2*b)
    patch hu hδ fine vanish (by simpa only [add_zero] using initial) ht'

end FrontConvergence
end PeriodicEuler
end
end
