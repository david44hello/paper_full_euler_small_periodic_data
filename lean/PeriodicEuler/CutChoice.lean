-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CutClock

@[expose] public section
noncomputable section
open Set Filter
open scoped Classical Topology
namespace PeriodicEuler
open Localize Width Width.GridRegular
open LocalFans (pos)
open Backward (Cut)
set_option autoImplicit false

namespace Cycle.Driver.End.Cell

/-- Track the same integer copy through all the ordinary rows of a cell.
The cut used to list a row may change with the observation time. -/
private theorem row_line {G : Gas} {base : State} {m : GasSolver G base} {U : Profile}
    {P : Sampling.Plan m.F U} {j : ℕ} {D : Driver m P j} {z : D.End}
    {l r t τ : ℝ} (c : Cell z l r) {L : LineSolver G base} (fans : LineModels L)
    (hτ : τ-t ∈ Ioo l r) (q : LocalFans.Lift (z.physicalRows t fans τ)) :
    ∃ i ∈ c.f.F.labels, ∃ k : ℤ, (∀ v, pos _ q (v-τ) = c.coord i (v-t) + k) ∧
      ∀ u, u-t ∈ Ioo l r → ∃ q' : LocalFans.Lift (z.physicalRows t fans u),
        ∀ v, pos _ q (v-τ) = pos _ q' (v-u) := by
  let labels (u : ℝ) (hu : u-t ∈ Ioo l r) :
      GapRow ((c.f.F.withSpeeds c.f.v).move (u-t-c.f.u)) c.f.x.entries
        (z.physicalRows t fans u) := by
    simpa only [add_sub_cancel] using c.physicalGapLabels hu t fans
  have travel {u : ℝ} (hu : u-t ∈ Ioo l r) (a : LocalFans.Lift (z.physicalRows t fans u))
      {i : ℕ} {k : ℤ} (label : ((labels u hu).label a.1).val = i)
      (hit : pos _ a 0 = c.coord i (u-t) + k) (v : ℝ) :
      pos _ a (v-u) = c.coord i (v-t) + k := by
    have speed : ((z.physicalRows t fans u).front a.1).speed = c.f.v i := by
      rw [← label]
      exact (labels u hu).speed a.1
    simp only [pos, mul_zero, add_zero] at hit ⊢
    rw [hit, speed]
    unfold coord
    ring
  obtain ⟨k, hit⟩ := row_pos_coord (c := c) (labels τ hτ) q
  have hi := ((labels τ hτ).label q.1).property
  have line := travel hτ q rfl hit
  refine ⟨_, hi, k, line, ?_⟩
  intro u hu
  obtain ⟨a, label, eq⟩ := coord_row_pos (c := c) (labels u hu) hi k
  exact ⟨a, fun v => (line v).trans (travel hu a label eq v).symm⟩

end Cycle.Driver.End.Cell

namespace UnitRuns.Full.CutPair

variable {G : Gas} {base : State} {m : GasSolver G base} {L : LineInput G base}
    {fans : LineModels L.toLineSolver} {s : SoundChoice m fans}
    {U : Flow} {t e b k : ℝ} {h : Full s U t b k} {n : ℕ}
    {p : h.CutPair n e} {w : Bool} {x y : Cut} {E : Set ℝ}

/-- A sorted observation determines the slot. At a boundary use the strip
order, and at an interior front use uniqueness in the row of the hit. -/
theorem Partition.slot_of_sorted (a : p.Partition w x y E) (hs : Short (x,y))
    {i : ℕ} (hi : i < a.grid.size) (order : p.StripOrder w x y (a.grid.cell i))
    {τ : ℝ} (hτ : τ ∈ a.grid.cell i) {l r v₀ v₁ : ℝ} {lo up : Prop}
    (d : SlotSorted (h.run n) τ (h.rows n τ) l r v₀ v₁ lo up)
    (ends : ∀ u ∈ Icc (a.grid.cut i) (a.grid.cut (i+1)),
      d.p.pos u 0 = (if w then p.curve w u x else -p.curve w u y) ∧
      d.p.pos u (d.p.n+1) = (if w then p.curve w u y else -p.curve w u x))
    (left : End G (h.rows n τ) w (d.p.state 0) v₀)
    (right : End G (h.rows n τ) w (d.p.state d.p.n) v₁) :
    Slot (h.slabPath n) w d.p (a.grid.cut i) (a.grid.cut (i+1)) := by
  obtain ⟨j, cell, compare⟩ := order
  let c := p.division.cell j
  have outer (u) (hu : u ∈ a.grid.cell i) : d.p.pos u 0 ≤ d.p.pos u (d.p.n+1) := by
    obtain ⟨first, last⟩ := ends u (Ioo_subset_Icc_self hu)
    rw [first, last]
    have mono : p.curve w u x ≤ p.curve w u y := (p.order w hs u).1.1
    cases w
    · exact neg_le_neg mono
    · exact mono
  have cover (u) (hu : u ∈ a.grid.cell i) (q : LocalFans.Lift (h.rows n u)) :
      ∃ q' : LocalFans.Lift (h.rows n τ), pos _ q 0 = pos _ q' (u-τ) := by
    obtain ⟨_, _, _, _, move⟩ := c.row_line fans (cell u hu) q
    obtain ⟨q', eq⟩ := move τ (cell τ hτ)
    exact ⟨q', by simpa only [sub_self] using eq u⟩
  have tie (q : LocalFans.Lift (h.rows n τ)) (m : ℕ) (hm : m ≤ d.p.n+1)
      (v) (hv : v ∈ a.grid.cell i) (hit : pos _ q (v-τ) = d.p.pos v m)
      (u) (hu : u ∈ a.grid.cell i) : pos _ q (u-τ) = d.p.pos u m := by
    obtain ⟨b, hb, k, line, move⟩ := c.row_line fans (cell τ hτ) q
    have boundary (z : Cut) (hz : z ∈ ({x,y} : Set Cut)) :
        pos _ q (v-τ) = (if w then p.curve w v z else -p.curve w v z) →
        pos _ q (u-τ) = (if w then p.curve w u z else -p.curve w u z) := by
      rw [line, line]
      have persist (a : ℤ)
          (eq : p.curve w v z = (if w then c.coord b (v-t) else -c.coord b (v-t)) + a) :
          p.curve w u z = (if w then c.coord b (u-t) else -c.coord b (u-t)) + a := by
        rcases compare z hz b hb a with lt | gt | same
        · exact ((lt v hv).ne' eq).elim
        · exact ((gt v hv).ne eq).elim
        exact same u hu
      cases w
      · specialize persist (-k)
        simp only [Bool.false_eq_true, ite_false, Int.cast_neg, ← neg_add] at persist ⊢
        intro eq
        rw [persist (by rw [eq, neg_neg]), neg_neg]
      · exact fun eq => (persist k eq.symm).symm
    obtain ⟨lv, rv⟩ := ends v (Ioo_subset_Icc_self hv)
    obtain ⟨lu, ru⟩ := ends u (Ioo_subset_Icc_self hu)
    have atX := boundary x (by simp)
    have atY := boundary y (by simp)
    by_cases low : m = 0
    · rw [low, lv] at hit
      rw [low, lu]
      split_ifs at hit atX atY ⊢
      · exact atX hit
      · exact atY hit
    by_cases high : m = d.p.n+1
    · rw [high, rv] at hit
      rw [high, ru]
      split_ifs at hit atX atY ⊢
      · exact atY hit
      · exact atX hit
    let a' : Fin d.p.n := ⟨m-1, by omega⟩
    have ma : m = a'.val+1 := by dsimp [a']; omega
    rw [ma, d.front_at] at hit ⊢
    obtain ⟨_, _, _, _, move'⟩ := c.row_line fans (cell τ hτ) (d.e a')
    obtain ⟨q₁, e₁⟩ := move v (cell v hv)
    obtain ⟨q₂, e₂⟩ := move' v (cell v hv)
    have time := h.slabPath_ordinary n (a.ordinary hi hv)
    have same : q₁ = q₂ := LocalFans.lift_injective ((h.slabPath n).distinct time.1 time.2)
      (by simpa only [sub_self] using (e₁ v).symm.trans (hit.trans (e₂ v)))
    rw [e₁, e₂, same]
  obtain ⟨ordered, clear⟩ := d.travel (rows := h.rows n) hτ outer cover tie
  have duration := hτ.1.trans hτ.2
  exact ⟨ordered _ (left_mem_Icc.mpr duration.le), ordered _ (right_mem_Icc.mpr duration.le),
    fun u hu _ => clear u hu, τ, hτ, (a.clear i hi τ hτ).1, ⟨d.placed left right⟩⟩

/-- A choice retains the sample enumeration and the split membership
test, as well as the physical slot and its two oriented boundaries. -/
structure SlotChoice (a : p.Partition w x y E) (i : ℕ) (τ V W : ℝ) where
  lo : Prop
  hi : Prop
  d : SlotSorted (h.run n) τ (h.rows n τ)
    (if w then p.curve w τ x else -p.curve w τ y)
    (if w then p.curve w τ y else -p.curve w τ x)
    (if w then V else -W) (if w then W else -V) lo hi
  eligible : ∀ z, SlotSorted.Eligible
    (if w then p.curve w τ x else -p.curve w τ y)
    (if w then p.curve w τ y else -p.curve w τ x)
    lo hi (if w then z else -z) ↔
      Backward.Inside (p.split w τ x) (p.split w τ y) z
  slot : Slot (h.slabPath n) w d.p (a.grid.cut i) (a.grid.cut (i+1))
  ends : ∀ u ∈ Icc (a.grid.cut i) (a.grid.cut (i+1)),
    let f := orient base w d.p
    p.curve w u x = f.pos u 0 ∧ p.curve w u y = f.pos u (f.n+1)

/-- An actual row lift belongs to the oriented strip exactly when it
occurs at a unique index of this physical subflight. -/
theorem SlotChoice.inside_iff {a : p.Partition w x y E} {i : ℕ} {τ V W : ℝ}
    (c : SlotChoice a i τ V W) (q : LocalFans.Lift (h.rows n τ)) :
    Backward.Inside (p.split w τ x) (p.split w τ y)
      (if w then pos _ q 0 else -pos _ q 0) ↔ ∃! j, c.d.e j = q := by
  rw [← c.eligible,← c.d.exactly_once]
  cases w <;> simp

/-- Sort the physical row using the two split flags, reversing both
positions and speeds in the reflected family. -/
def Partition.chooseSlot (a : p.Partition w x y E) (hs : Short (x,y))
    {i : ℕ} (hi : i < a.grid.size) (order : p.StripOrder w x y (a.grid.cell i))
    {τ : ℝ} (hτ : τ ∈ a.grid.cell i) {c₀ V c₁ W : ℝ}
    (line₀ : EqOn (fun u => p.curve w u x) (fun u => c₀ + V*u)
      (Icc (a.grid.cut i) (a.grid.cut (i+1))))
    (line₁ : EqOn (fun u => p.curve w u y) (fun u => c₁ + W*u)
      (Icc (a.grid.cut i) (a.grid.cut (i+1))))
    (test₀ : RowEnd G (h.rows n τ) w ((h.run n).profile τ)
      (if w then p.curve w τ x else -p.curve w τ x) (if w then V else -V))
    (test₁ : RowEnd G (h.rows n τ) w ((h.run n).profile τ)
      (if w then p.curve w τ y else -p.curve w τ y) (if w then W else -W)) :
    SlotChoice a i τ V W := by
  let A := p.split w τ x
  let B := p.split w τ y
  let l := if w then p.curve w τ x else -p.curve w τ y
  let r := if w then p.curve w τ y else -p.curve w τ x
  let lo := if w then ¬A.right else B.right
  let up := if w then B.right else ¬A.right
  have cuts := p.order w hs τ
  have bounds : l ≤ r ∧ r ≤ l+1 ∧ (r = l+1 → ¬ (lo ∧ up)) :=
    SlotSorted.physical_bounds w cuts.1 cuts.2.1
  have time := h.slabPath_ordinary n (a.ordinary hi hτ)
  have ord := (h.slabPath n).gaps τ time.1 time.2
  have gaps : LocalFans.InGaps (h.rows n τ) 0 ((h.run n).profile τ) := by
    simpa only [add_zero] using ord.states.self_of_nhds
  have distinct := LocalFans.lift_injective ((h.slabPath n).distinct time.1 time.2)
  let d := SlotSorted.build (if w then V else -W) (if w then W else -V) lo up
    distinct gaps bounds.1 bounds.2.1 (fun eq _ _ => bounds.2.2 eq)
  have ends (u) (hu : u ∈ Icc (a.grid.cut i) (a.grid.cut (i+1))) :
      d.p.pos u 0 = (if w then p.curve w u x else -p.curve w u y) ∧
      d.p.pos u (d.p.n+1) = (if w then p.curve w u y else -p.curve w u x) := by
    rw [d.lo_at,d.hi_at]
    have sample := Ioo_subset_Icc_self hτ
    dsimp only [l,r]
    rw [show p.curve w τ x = c₀ + V*τ from line₀ sample,
      show p.curve w τ y = c₁ + W*τ from line₁ sample,
      show p.curve w u x = c₀ + V*u from line₀ hu,
      show p.curve w u y = c₁ + W*u from line₁ hu]
    cases w <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> ring
  refine ⟨lo, up, d, SlotSorted.eligible_inside w A B,
    a.slot_of_sorted hs hi order hτ d ends ?_ ?_,
    fun u hu => EndPoint.SlotChoice.oriented_ends (ends u hu)⟩
  · apply d.lo_end ord bounds.1
    cases w
    · simpa only [l, Bool.false_eq_true, ite_false] using test₁
    · simpa only [l, ite_true] using test₀
  · apply d.hi_end ord bounds.1
    cases w
    · simpa only [r, Bool.false_eq_true, ite_false] using test₀
    · simpa only [r, ite_true] using test₁

namespace SlotChoice

/-- A hit is the unique physical lift of the principal rarefaction
specified by the end test. Both other amounts vanish there. -/
private theorem hit_zero {G : Gas} {r : RunInput.Row} {w : Bool} {f : Profile} {z v : ℝ}
    (inj : Function.Injective (fun q => LocalFans.pos r q 0))
    (test : RowEnd G r w f z v) (j : Fin r.m) (k : ℤ) (hit : (r.front j).x + k = z) :
    |r.weight (!w) j| = 0 ∧ RunInput.contact (r.front j) = 0 := by
  have atEnd : LocalFans.pos r (j,k) 0 = z := by
    simpa only [LocalFans.pos,mul_zero,add_zero] using hit
  rcases test with ⟨miss,_⟩ | ⟨q,hq,family,kind,_⟩
  · exact (miss _ atEnd).elim
  have eq : q = (j,k) := inj (hq.trans atEnd.symm)
  subst q
  change r.family j = w at family
  change Subflight.readKind (r.front j).kind = .rare at kind
  constructor
  · simp [RunInput.Row.weight,family]
  · cases hk : (r.front j).kind <;> simp [Subflight.readKind,RunInput.contact,hk] at kind ⊢

private theorem eligible_open {x y z : ℝ} {lo hi : Prop} (left : z ≠ x) (right : z ≠ y) :
    SlotSorted.Eligible x y lo hi z ↔ z ∈ Ioo x y :=
  ⟨fun h => ⟨h.1.1.lt_of_ne left.symm,h.1.2.lt_of_ne right⟩,
    fun h => ⟨Ioo_subset_Icc_self h,fun eq => (left eq).elim,fun eq => (right eq).elim⟩⟩

/-- A row amount vanishing at principal rarefactions is independent
of both endpoint flags, even when the endpoints coincide. -/
private theorem open_sum {G : Gas} {r : RunInput.Row} {w : Bool} {f : Profile} {x y v u : ℝ}
    (inj : Function.Injective (fun q => LocalFans.pos r q 0))
    (test₀ : RowEnd G r w f (if w then x else -x) v)
    (test₁ : RowEnd G r w f (if w then y else -y) u)
    (lo hi : Prop) (g : Fin r.m → ℝ)
    (zero : ∀ j, |r.weight (!w) j| = 0 → RunInput.contact (r.front j) = 0 → g j = 0) :
    (∑ j, if ∃ k : ℤ, SlotSorted.Eligible (if w then x else -y) (if w then y else -x)
      lo hi ((r.front j).x + k) then g j else 0) =
    ∑ j, if ∃ k : ℤ, InitialBoundary.orient w (r.front j).x + k ∈ Ioo x y then g j else 0 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hz : g j = 0
  · simp [hz]
  have interior (k : ℤ) :
      SlotSorted.Eligible (if w then x else -y) (if w then y else -x) lo hi ((r.front j).x + k) ↔
      InitialBoundary.orient w ((r.front j).x + k) ∈ Ioo x y := by
    have miss {z s : ℝ} (test : RowEnd G r w f z s) : (r.front j).x + k ≠ z := by
      intro hit
      obtain ⟨sound, contact⟩ := hit_zero inj test j k hit
      exact hz (zero j sound contact)
    have left := miss test₀
    have right := miss test₁
    cases w
    · simp only [Bool.false_eq_true, ite_false, InitialBoundary.orient] at left right ⊢
      rw [eligible_open right left]
      simp only [mem_Ioo, neg_lt, lt_neg, and_comm]
    · exact eligible_open left right
  refine if_congr ((exists_congr interior).trans ?_) rfl rfl
  cases w
  · constructor <;> rintro ⟨k,hk⟩ <;> refine ⟨-k,?_⟩ <;>
      simpa only [InitialBoundary.orient, Bool.false_eq_true, ite_false, Int.cast_neg,
        neg_add_rev, neg_neg, add_comm] using hk
  · rfl

variable {I : Piece} {a : p.Partition w I.1 I.2 E} {i : ℕ} {τ V W : ℝ}
    (c : SlotChoice a i τ V W)

/-- Read the other acoustic family and the contacts directly on the
open interval at the sample time. -/
theorem transverse (hi : i < a.grid.size) (hτ : τ ∈ a.grid.cell i)
    (test₀ : RowEnd G (h.rows n τ) w ((h.run n).profile τ)
      (if w then p.curve w τ I.1 else -p.curve w τ I.1) (if w then V else -V))
    (test₁ : RowEnd G (h.rows n τ) w ((h.run n).profile τ)
      (if w then p.curve w τ I.2 else -p.curve w τ I.2) (if w then W else -W)) :
    (orient base w c.d.p).V false =
      (∑ j : Fin (h.rows n τ).m, if ∃ k : ℤ, InitialBoundary.orient w ((h.rows n τ).front j).x
        + k ∈ Ioo (p.curve w τ I.1) (p.curve w τ I.2) then |(h.rows n τ).weight (!w) j| else 0) ∧
    (orient base w c.d.p).K =
      ∑ j : Fin (h.rows n τ).m, if ∃ k : ℤ, InitialBoundary.orient w ((h.rows n τ).front j).x
        + k ∈ Ioo (p.curve w τ I.1) (p.curve w τ I.2) then RunInput.contact ((h.rows n τ).front j)
        else 0 := by
  have time := h.slabPath_ordinary n (a.ordinary hi hτ)
  have signed := ((h.slabPath n).data τ (Ioo_subset_Icc_self time.1)).signed
  have inj := LocalFans.lift_injective ((h.slabPath n).distinct time.1 time.2)
  rw [c.d.V_false_eq_sum base w signed,c.d.K_eq_sum base w]
  exact ⟨open_sum inj test₀ test₁ c.lo c.hi (fun j => |(h.rows n τ).weight (!w) j|)
      (fun _ sound _ => sound),
    open_sum inj test₀ test₁ c.lo c.hi (fun j => RunInput.contact ((h.rows n τ).front j))
      (fun _ _ contact => contact)⟩

end SlotChoice

variable {I : Piece}

/-- Use one ordinary observation of both ends and the intervening
physical row. The two slopes refer to the oriented coordinates. -/
structure Observed (p : h.CutPair n e) (w : Bool) (v : ℝ) (x : Cut) (V : ℝ) : Prop where
  test : RowEnd G (h.rows n v) w ((h.run n).profile v)
    (if w then p.curve w v x else -p.curve w v x) (if w then V else -V)

structure PlacedSlot (a : p.Partition w I.1 I.2 E) (i : ℕ) where
  time : ℝ
  inside : time ∈ a.grid.cell i
  V : ℝ
  W : ℝ
  choice : SlotChoice a i time V W
  left : p.Observed w time I.1 V
  right : p.Observed w time I.2 W
  order : p.StripOrder w I.1 I.2 (a.grid.cell i)

namespace Partition
variable (a : p.Partition w I.1 I.2 E)

def Positive (i : ℕ) := i < a.grid.size ∧ a.grid.cut i < a.grid.cut (i+1)

/-- At a regular observation the local velocity equals the slope
on the whole partition cell. -/
private theorem observed {i : ℕ} (ok : a.Positive (I := I) i) (z : Cut) {c V : ℝ}
    (line : EqOn (fun u => p.curve w u z) (fun u => c + V*u)
      (Icc (a.grid.cut i) (a.grid.cut (i+1)))) :
    ∀ᶠ v in cofinite, v ∈ a.grid.cell i → p.Observed w v z V := by
  obtain ⟨j, inside⟩ := a.forward_cell ok.1 ok.2
  filter_upwards [p.division.split_regular w p.level t z] with v regular
  intro hv
  have cell := inside v hv
  have before : v-t < p.division.date p.level :=
    sub_lt_iff_lt_add'.mpr (hv.2.trans_le ((a.grid.mono ok.1).trans a.grid.last.le))
  obtain ⟨d, W, localLine, law⟩ := regular j cell before
  have near : (fun u => p.curve w u z) =ᶠ[𝓝 v] fun u => c + V*u := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with u hu using line (Ioo_subset_Icc_self hu)
  have der (a b : ℝ) : HasDerivAt (fun u => a + b*u) b v := by
    simpa only [mul_one] using ((hasDerivAt_id' v).const_mul b).const_add a
  have same : V = W :=
    (near.hasDerivAt_iff.mpr (der c V)).unique (localLine.hasDerivAt_iff.mpr (der d W))
  subst W
  exact ⟨p.division.split_row_end w p.level t z fans j cell before law⟩

/-- Choose a single interior time regular for both split cuts. -/
theorem placed (short : Short I) (i : ℕ) (ok : a.Positive (I := I) i)
    (order : p.StripOrder w I.1 I.2 (a.grid.cell i)) :
    Nonempty (PlacedSlot (I := I) a i) := by
  obtain ⟨⟨c, V, left⟩, ⟨d, W, right⟩⟩ := a.affine i ok.1 ok.2
  have regular := (a.observed ok I.1 left).and (a.observed ok I.2 right)
  obtain ⟨v, hv, first, last⟩ :=
    ((Ioo_infinite ok.2).frequently_cofinite.and_eventually regular).exists
  have test₀ := first hv
  have test₁ := last hv
  exact ⟨v, hv, V, W, a.chooseSlot short ok.1 order hv left right test₀.test test₁.test,
    test₀, test₁, order⟩

end Partition
end UnitRuns.Full.CutPair
end PeriodicEuler
end
end
