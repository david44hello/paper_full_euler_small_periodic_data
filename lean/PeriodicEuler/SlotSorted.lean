-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StartSection

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace PeriodicEuler
namespace Width.GridRegular

open LocalFans (Lift pos InGaps)
set_option autoImplicit false

/-- Keep all interior lifts. A hit at either end needs that end's flag,
so at a collapsed interval a hit needs both flags. -/
def SlotSorted.Eligible (x y : ℝ) (keepLo keepHi : Prop) (z : ℝ) : Prop :=
  z ∈ Icc x y ∧ (z = x → keepLo) ∧ (z = y → keepHi)

/-- A physical subflight at a sample, before imposing the two endpoint
speed laws. The lift indices retain the actual integer translations. -/
structure SlotSorted (U : OneStep.Run) (t : ℝ) (r : RunInput.Row)
    (x y u v : ℝ) (keepLo keepHi : Prop) where
  p : Subflight
  e : Fin p.n ↪ Lift r
  loPos : p.pos t 0 = x
  hiPos : p.pos t (p.n+1) = y
  loSpeed : p.v 0 = u
  hiSpeed : p.v (p.n+1) = v
  short : y ≤ x+1
  gaps : InGaps r 0 (U.profile t)
  labels : Function.Injective (fun i => (e i).1)
  eligible : ∀ q, SlotSorted.Eligible x y keepLo keepHi (pos r q 0) ↔ ∃ i, e i = q
  strict : StrictMono (fun i => pos r (e i) 0)
  place : ∀ i, pos r (e i) 0 = p.pos t (i.val+1)
  order : ∀ i < p.n+1, p.pos t i ≤ p.pos t (i+1)
  clear : ∀ i < p.n+1, ∀ q, pos r q 0 ∉ Ioo (p.pos t i) (p.pos t (i+1))
  left : ∀ i, p.state i.val = (r.front (e i).1).left
  right : ∀ i, p.state (i.val+1) = (r.front (e i).1).right
  family : ∀ i, p.family i.val = r.family (e i).1
  kind : ∀ i, p.kind i.val = Subflight.readKind (r.front (e i).1).kind
  speed : ∀ i, p.v (i.val+1) = (r.front (e i).1).speed
  emptyState : p.n = 0 → p.state 0 = U.profile t ((x+y)/2)

namespace SlotSorted

variable {U : OneStep.Run} {t x y u v : ℝ} {r : RunInput.Row} {keepLo keepHi : Prop}
  {n : ℕ} {e : Fin n ↪ Lift r}

/-- Two different translates of the same front would have to occupy
both endpoints of a whole period. Thus the selected set is finite even
without any choice of representatives for the row. -/
private theorem enumerate (distinct : Function.Injective (fun q => pos r q 0))
    (short : y ≤ x+1)
    (seam : y = x+1 → ∀ q, pos r q 0 = x → ¬ (keepLo ∧ keepHi)) :
    ∃ (n : ℕ) (e : Fin n ↪ Lift r), Function.Injective (fun i => (e i).1) ∧
      (∀ q, Eligible x y keepLo keepHi (pos r q 0) ↔ ∃ i, e i = q) ∧
      StrictMono (fun i => pos r (e i) 0) := by
  let S := {q : Lift r | Eligible x y keepLo keepHi (pos r q 0)}
  have le {a b : Lift r} (ha : a ∈ S) (hb : b ∈ S) (eq : a.1 = b.1) : a.2 ≤ b.2 := by
    by_contra! h
    have step : pos r b 0 + 1 ≤ pos r a 0 := by
      have hz : (b.2 : ℝ) + 1 ≤ a.2 := by exact_mod_cast h
      simp only [pos, eq, mul_zero, add_zero, add_assoc]
      exact add_le_add_right hz _
    have low := hb.1.1
    have high := ha.1.2
    have bx : pos r b 0 = x := by linarith
    exact seam (by linarith) b bx ⟨hb.2.1 bx, ha.2.2 (by linarith)⟩
  have inj : InjOn Prod.fst S := fun _ ha _ hb eq =>
    Prod.ext eq (le_antisymm (le ha hb eq) (le hb ha eq.symm))
  have fin : S.Finite := Set.Finite.of_finite_image (Set.toFinite _) inj
  let ord : LinearOrder (Lift r) := LinearOrder.lift' (fun q => pos r q 0) distinct
  let f := fin.toFinset.orderEmbOfFin rfl
  have ran : range f = S := (Finset.range_orderEmbOfFin _ _).trans fin.coe_toFinset
  have mem (i) : f i ∈ S := ran.subset ⟨i,rfl⟩
  have mon := @OrderEmbedding.strictMono _ _ _ ord.toPreorder f
  exact ⟨_, f.toEmbedding, fun i j eq => f.injective (inj (mem i) (mem j) eq),
    fun q => show q ∈ S ↔ q ∈ range f by rw [ran], mon⟩

/-- Cut zero and cut n+1 carry the prescribed boundary data. -/
private def cuts (a b : ℝ) (f : Fin n → ℝ) : ℕ → ℝ
  | 0 => a
  | i+1 => if hi : i < n then f ⟨i,hi⟩ else b

private theorem cuts_last (a b : ℝ) (f : Fin n → ℝ) : cuts a b f (n+1) = b := by
  simp [cuts]

private theorem cuts_front (a b : ℝ) (f : Fin n → ℝ) (i : Fin n) :
    cuts a b f (i.val+1) = f i := by
  simp [cuts,i.isLt]

private theorem geometry (xy : x ≤ y)
    (all : ∀ q, Eligible x y keepLo keepHi (pos r q 0) ↔ ∃ i, e i = q)
    (strict : StrictMono (fun i => pos r (e i) 0)) :
    let z := cuts x y (fun i => pos r (e i) 0)
    (∀ i < n+1, z i ≤ z (i+1)) ∧
    (∀ i < n+1, ∀ q, pos r q 0 ∉ Ioo (z i) (z (i+1))) := by
  intro z
  have mem (i) := ((all (e i)).mpr ⟨i,rfl⟩).1
  have front (i : Fin n) : z (i.val+1) = pos r (e i) 0 := cuts_front _ _ _ i
  have ord (i) (hi : i < n+1) : z i ≤ z (i+1) := by
    cases i with
    | zero =>
      by_cases h : 0 < n
      · exact (mem ⟨0,h⟩).1.trans_eq (front ⟨0,h⟩).symm
      · simpa [z,cuts,h] using xy
    | succ i =>
      have lt : i < n := by omega
      rw [front ⟨i,lt⟩]
      by_cases h : i+1 < n
      · exact (strict (show (⟨i,lt⟩ : Fin n) < ⟨i+1,h⟩ from Nat.lt_succ_self i)).le.trans_eq
          (front ⟨i+1,h⟩).symm
      · simpa [z,cuts,h] using (mem ⟨i,lt⟩).2
  have mono (i j : ℕ) (h : i ≤ j) (hj : j ≤ n+1) : z i ≤ z j := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (ord j hj)
  refine ⟨ord,?_⟩
  intro i hi q hq
  have lo : x < pos r q 0 := (mono 0 i (Nat.zero_le _) hi.le).trans_lt hq.1
  have top : z (n+1) = y := cuts_last _ _ _
  have hi' : pos r q 0 < y := hq.2.trans_le ((mono (i+1) (n+1) hi le_rfl).trans_eq top)
  obtain ⟨j,rfl⟩ := (all q).mp ⟨⟨lo.le,hi'.le⟩,fun h => (lo.ne' h).elim,fun h => (hi'.ne h).elim⟩
  rw [← front j] at hq
  rcases Nat.lt_or_ge j.val i with lt | ge
  · exact hq.1.not_ge (mono _ _ lt hi.le)
  · exact hq.2.not_ge (mono _ _ (Nat.succ_le_succ ge) (by omega))

/-- Right continuity fixes the state just after the first lift. Since
there is no lift in between, this is also the next left state. -/
private theorem adjacent (gaps : InGaps r 0 (U.profile t)) {a b : Lift r}
    (lt : pos r a 0 < pos r b 0)
    (clear : ∀ q, pos r q 0 ∉ Ioo (pos r a 0) (pos r b 0)) :
    (r.front a.1).right = (r.front b.1).left :=
  (gaps.right a _ le_rfl (fun _ h => h)).symm.trans
    (gaps.left b _ lt fun q h => le_of_not_gt fun bad => clear q ⟨h,bad⟩)

/-- Sort the selected lifts, read their states in physical order, and
anchor every affine trajectory at the sample time. With no selected
front the midpoint supplies the only state, even if the ends coincide. -/
theorem nonempty (u v : ℝ) (keepLo keepHi : Prop)
    (distinct : Function.Injective (fun q => pos r q 0))
    (gaps : InGaps r 0 (U.profile t)) (xy : x ≤ y) (short : y ≤ x+1)
    (seam : y = x+1 → ∀ q, pos r q 0 = x → ¬ (keepLo ∧ keepHi)) :
    Nonempty (SlotSorted U t r x y u v keepLo keepHi) := by
  obtain ⟨n,e,labels,all,strict⟩ := enumerate distinct short seam
  let z := cuts x y (fun i => pos r (e i) 0)
  let speed := cuts u v (fun i => (r.front (e i).1).speed)
  have front (i : Fin n) : z (i.val+1) = pos r (e i) 0 := cuts_front _ _ _ i
  obtain ⟨order,clear⟩ := geometry xy all strict
  let state : ℕ → State
    | 0 => if h : 0 < n then (r.front (e ⟨0,h⟩).1).left else U.profile t ((x+y)/2)
    | i+1 => if h : i < n then (r.front (e ⟨i,h⟩).1).right else U.profile t ((x+y)/2)
  have right (i : Fin n) : state (i.val+1) = (r.front (e i).1).right := by
    simp [state,i.isLt]
  have left (j : Fin n) : state j.val = (r.front (e j).1).left := by
    rcases j with ⟨_|i,h⟩
    · simp [state,h]
    let a : Fin n := ⟨i,by omega⟩
    let b : Fin n := ⟨i+1,h⟩
    refine (right a).trans (adjacent gaps (strict (show a < b from Nat.lt_succ_self i)) ?_)
    rw [← front a, ← front b]
    exact clear (i+1) (by omega)
  let p : Subflight :=
    { n := n
      state := state
      x := fun i => z i - t * speed i
      v := speed
      kind := fun i => if h : i < n then Subflight.readKind (r.front (e ⟨i,h⟩).1).kind
        else .nonphysical
      family := fun i => if h : i < n then r.family (e ⟨i,h⟩).1 else false }
  have last : speed (n+1) = v := cuts_last _ _ _
  have speeds (i : Fin n) : speed (i.val+1) = (r.front (e i).1).speed :=
    cuts_front _ _ _ i
  have sample (i) : p.pos t i = z i := sub_add_cancel _ _
  refine ⟨⟨p,e,sample 0,(sample (n+1)).trans (cuts_last _ _ _),rfl,last,
    short,gaps,labels,all,strict,fun i => (front i).symm.trans (sample _).symm,?_,?_,left,right,
    ?_,?_,speeds,?_⟩⟩
  · intro i hi
    rw [sample,sample]
    exact order i hi
  · intro i hi q
    rw [sample,sample]
    exact clear i hi q
  · intro i
    exact dite_eq_left i.isLt
  · intro i
    exact dite_eq_left i.isLt
  · change n = 0 → state 0 = _
    intro hn
    simp [state,hn]

/-- The flags can both be set on a full period provided the seam is clear. -/
def build (u v : ℝ) (keepLo keepHi : Prop)
    (distinct : Function.Injective (fun q => pos r q 0))
    (gaps : InGaps r 0 (U.profile t)) (xy : x ≤ y) (short : y ≤ x+1)
    (seam : y = x+1 → ∀ q, pos r q 0 = x → ¬ (keepLo ∧ keepHi)) :
    SlotSorted U t r x y u v keepLo keepHi :=
  (nonempty u v keepLo keepHi distinct gaps xy short seam).some

variable (d : SlotSorted U t r x y u v keepLo keepHi)

theorem mem (i : Fin d.p.n) : Eligible x y keepLo keepHi (pos r (d.e i) 0) :=
  (d.eligible _).mpr ⟨i,rfl⟩

theorem exactly_once (q : Lift r) :
    Eligible x y keepLo keepHi (pos r q 0) ↔ ∃! i, d.e i = q := by
  rw [d.eligible]
  exact ⟨fun ⟨i,hi⟩ => ⟨i,hi,fun j hj => d.e.injective (hj.trans hi.symm)⟩,
    fun h => h.exists⟩

theorem sorted : StrictMono (fun i : Fin d.p.n => d.p.pos t (i.val+1)) := by
  intro i j h
  exact (d.place i).symm.trans_lt ((d.strict h).trans_eq (d.place j))

theorem empty_iff : d.p.n = 0 ↔ ∀ q, ¬ Eligible x y keepLo keepHi (pos r q 0) := by
  constructor
  · intro hn q h
    obtain ⟨i,_⟩ := (d.eligible q).mp h
    exact (Nat.not_lt_zero _ (i.isLt.trans_eq hn))
  · intro h
    by_contra ne
    exact h _ (d.mem ⟨0,Nat.pos_of_ne_zero ne⟩)

theorem collapsed (eq : x = y) (flags : ¬ (keepLo ∧ keepHi)) :
    d.p.n = 0 ∧ d.p.state 0 = U.profile t x := by
  have hn : d.p.n = 0 := by
    apply d.empty_iff.mpr
    rintro q ⟨⟨lo,hi⟩,hx,hy⟩
    have h := le_antisymm (hi.trans_eq eq.symm) lo
    exact flags ⟨hx h,hy (h.trans eq)⟩
  exact ⟨hn, (d.emptyState hn).trans (congrArg (U.profile t) (by rw [← eq]; ring))⟩

/-- The endpoint and lift trajectories can be evaluated at any other
time. Order away from the sample is a separate geometric question. -/
theorem cut_at (s : ℝ) (i : ℕ) :
    d.p.pos s i = d.p.pos t i + (s-t) * d.p.v i := by
  unfold Subflight.pos
  ring

theorem lo_at (s : ℝ) : d.p.pos s 0 = x + (s-t) * u := by
  rw [d.cut_at s, d.loPos, d.loSpeed]

theorem hi_at (s : ℝ) : d.p.pos s (d.p.n+1) = y + (s-t) * v := by
  rw [d.cut_at s, d.hiPos, d.hiSpeed]

theorem front_at (s : ℝ) (i : Fin d.p.n) :
    d.p.pos s (i.val+1) = pos r (d.e i) (s-t) := by
  rw [d.cut_at s, ← d.place, d.speed]
  simp only [pos,mul_zero,add_zero,mul_comm (s-t)]

theorem seam (turn : d.p.pos t (d.p.n+1) = d.p.pos t 0 + 1) (i j : Fin d.p.n)
    (lo : d.p.pos t (i.val+1) = d.p.pos t 0)
    (hi : d.p.pos t (j.val+1) = d.p.pos t (d.p.n+1)) :
    (d.e i).1 ≠ (d.e j).1 := by
  intro h
  obtain rfl := d.labels h
  linarith

theorem empty (hn : d.p.n = 0) :
    ∃ z, d.p.state 0 = U.profile t z ∧
      (d.p.pos t 0 < d.p.pos t 1 → z ∈ Ioo (d.p.pos t 0) (d.p.pos t 1)) := by
  have top := d.hiPos
  rw [hn] at top
  refine ⟨_,d.emptyState hn,?_⟩
  rw [d.loPos,top]
  intro lt
  constructor <;> linarith

theorem clear_empty (hn : d.p.n = 0) : ∀ q, pos r q 0 ∉ Ioo x y := by
  intro q h
  exact d.empty_iff.mp hn q ⟨⟨h.1.le,h.2.le⟩,fun e => (h.1.ne' e).elim,
    fun e => (h.2.ne e).elim⟩

/-- Including the lower hit assigns the state before it. Excluding
it assigns the state after it, even if no front is retained. -/
theorem lo_hit (lt : x < y) (q : Lift r) (hit : pos r q 0 = x) :
    d.p.state 0 = if keepLo then (r.front q.1).left else (r.front q.1).right := by
  split
  · rename_i keep
    obtain ⟨i,hi⟩ := (d.eligible q).mp (by
      rw [hit]
      exact ⟨⟨le_rfl,lt.le⟩,fun _ => keep,fun h => (lt.ne h).elim⟩)
    have first : i.val = 0 := by
      by_contra h
      let j : Fin d.p.n := ⟨0,by omega⟩
      have earlier := d.strict (show j < i from Nat.pos_of_ne_zero h)
      simp only [hi,hit] at earlier
      exact earlier.not_ge (d.mem j).1.1
    simpa only [first,hi] using d.left i
  · rename_i skip
    by_cases hn : d.p.n = 0
    · rw [d.emptyState hn]
      refine d.gaps.right q _ (by linarith) ?_
      intro a ha
      rw [hit]
      exact le_of_not_gt fun bad => d.clear_empty hn a ⟨bad,ha.trans_lt (by linarith)⟩
    let i : Fin d.p.n := ⟨0,Nat.pos_of_ne_zero hn⟩
    have strict := (d.mem i).1.1.lt_of_ne (fun h => skip ((d.mem i).2.1 h.symm))
    refine (d.left i).trans (adjacent d.gaps (hit.trans_lt strict) ?_).symm
    rw [hit,d.place]
    simpa only [d.loPos] using d.clear 0 (Nat.succ_pos _)

/-- At the upper end the included hit assigns the state after it. -/
theorem hi_hit (lt : x < y) (q : Lift r) (hit : pos r q 0 = y) :
    d.p.state d.p.n = if keepHi then (r.front q.1).right else (r.front q.1).left := by
  split
  · rename_i keep
    obtain ⟨i,hi⟩ := (d.eligible q).mp (by
      rw [hit]
      exact ⟨⟨lt.le,le_rfl⟩,fun h => (lt.ne' h).elim,fun _ => keep⟩)
    have last : i.val+1 = d.p.n := by
      by_contra h
      let j : Fin d.p.n := ⟨i.val+1,by omega⟩
      have later := d.strict (show i < j from Nat.lt_succ_self _)
      simp only [hi,hit] at later
      exact later.not_ge (d.mem j).1.2
    simpa only [last,hi] using d.right i
  · rename_i skip
    by_cases hn : d.p.n = 0
    · rw [hn,d.emptyState hn]
      refine d.gaps.left q _ (by linarith) ?_
      intro a ha
      rw [hit]
      exact le_of_not_gt fun bad => d.clear_empty hn a ⟨lt_trans (by linarith) ha,bad⟩
    let i : Fin d.p.n := ⟨d.p.n-1,by omega⟩
    have last : i.val+1 = d.p.n := by dsimp [i]; omega
    have strict := (d.mem i).1.2.lt_of_ne (fun h => skip ((d.mem i).2.2 h))
    rw [← last]
    refine (d.right i).trans (adjacent d.gaps (strict.trans_eq hit.symm) ?_)
    rw [hit,d.place,last]
    simpa only [d.hiPos] using d.clear d.p.n (Nat.lt_succ_self _)

/-- Supply just the two physical endpoint laws on the adjacent states. -/
def placed {G : Gas} {w : Bool} (lo : End G r w (d.p.state 0) u)
    (hi : End G r w (d.p.state d.p.n) v) : Placed G U t r w d.p where
  e := d.e
  place := d.place
  short := by rw [d.hiPos,d.loPos]; exact d.short
  seam := d.seam
  left := d.left
  right := d.right
  family := d.family
  kind := d.kind
  speed := d.speed
  empty := d.empty
  lo := by rw [d.loSpeed]; exact lo
  hi := by rw [d.hiSpeed]; exact hi

end SlotSorted
end Width.GridRegular
end PeriodicEuler
end
end
