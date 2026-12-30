-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleErrors
public import PeriodicEuler.CycleUnique

@[expose] public section
noncomputable section
open Metric
namespace PeriodicEuler
namespace Cycle
open FreeFlight
set_option autoImplicit false

/-! Spatial averaging on a moving cyclic word. The mean uses the summation
by parts form of the gap sum. Motion changes the coefficients, and a
stationary replacement telescopes at a single common coefficient. -/

namespace Average

variable {F : Scene ℕ} {x y v w : Speed} {s : Pending} {l r : List ℕ}
  {f g : Data} {a b base : State} {i : ℕ} {V d R : ℝ} {φ : State → ℝ}

/-- On a closed chain the coefficients of the states are exactly the gaps
after their fronts, including the final gap back to the cut. With no
fronts, the cut state specifies the constant profile. -/
def mean (φ : State → ℝ) (f : Data) (x : Speed) (l : List ℕ) (a : State) : ℝ :=
  φ a - ∑ i ∈ l.toFinset, x i * (φ (f i).right - φ (f i).left)

def jumps (F : Scene ℕ) (f : Data) : ℝ :=
  ∑ i ∈ F.labels, dist (f i).left (f i).right

theorem jumps_nonneg (F : Scene ℕ) (f : Data) : 0 ≤ jumps F f :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

/-- Subtract any common origin from the lifts. -/
theorem center (ord : Order F v s x l) (path : Chain f a l a)
    (φ : State → ℝ) (z : ℝ) :
    φ a - mean φ f x l a =
      ∑ i ∈ F.labels, (x i - z) * (φ (f i).right - φ (f i).left) := by
  have closed := (show Cyclic F v s f from ⟨x,l,a,ord,path⟩).closed φ
  simp only [mean, ord.labels, sub_sub_cancel, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, closed, mul_zero, sub_zero]

/-- Advancing the cut past a block adds one period to exactly that block.
Its total scalar jump cancels the change of cut state. -/
theorem rotate (ord : Order F v s x (l ++ r)) (pre : Chain f a l b)
    (φ : State → ℝ) :
    mean φ f (rotateLift x l) (r ++ l) b = mean φ f x (l ++ r) a := by
  have sub : l.toFinset ⊆ F.labels := by
    rw [← ord.labels, List.toFinset_append]
    exact Finset.subset_union_left
  have keep : F.labels.filter (fun i => i ∈ l) = l.toFinset := by
    ext i
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact and_iff_right_of_imp fun h => sub (List.mem_toFinset.mpr h)
  have split (i : ℕ) :
      rotateLift x l i * (φ (f i).right - φ (f i).left) =
        x i * (φ (f i).right - φ (f i).left) +
        if i ∈ l then φ (f i).right - φ (f i).left else 0 := by
    by_cases h : i ∈ l <;> simp [rotateLift,h,add_mul]
  rw [mean, mean, ord.labels, ord.rotate.labels]
  simp only [split, Finset.sum_add_distrib, ← Finset.sum_filter, keep,
    pre.telescope (List.nodup_append.mp ord.unique).1 φ]
  abel

private theorem weighted
    (lip : ∀ u z, |φ u - φ z| ≤ dist u z) (bound : ∀ i ∈ F.labels, |y i| ≤ V) :
    |∑ i ∈ F.labels, y i * (φ (f i).right - φ (f i).left)| ≤ V * jumps F f := by
  rw [jumps, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, dist_comm]
  exact mul_le_mul (bound _ hi) (lip _ _) (abs_nonneg _) ((abs_nonneg _).trans (bound _ hi))

/-- Exact change during a flight, including a flight ending in ties. -/
theorem change (ord : Order F v s x l) (φ : State → ℝ) (f : Data)
    (a : State) (w : Speed) (d : ℝ) :
    mean φ f (fun i => x i + w i * d) l a - mean φ f x l a =
      -(∑ i ∈ F.labels, w i * (φ (f i).right - φ (f i).left)) * d := by
  simp only [mean, ord.labels, add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_mul]
  simp only [mul_right_comm (w _) d]
  abel

theorem flight (ord : Order F v s x l) (lip : ∀ u z, |φ u - φ z| ≤ dist u z)
    (hd : 0 ≤ d) (speed : ∀ i ∈ F.labels, |w i| ≤ V) (f : Data) (a : State) :
    |mean φ f (fun i => x i + w i * d) l a - mean φ f x l a| ≤ V * jumps F f * d := by
  rw [change ord, abs_mul, abs_neg, abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_right (weighted lip speed) hd

/-- Spatial oscillation at the cut, valid even if an adjacent gap vanishes. -/
theorem cut_le (ord : Order F v s x l) (path : Chain f a l a)
    (lip : ∀ u z, |φ u - φ z| ≤ dist u z) :
    φ a ≤ mean φ f x l a + jumps F f := by
  cases l with
  | nil => simpa [mean] using jumps_nonneg F f
  | cons i l =>
    have bound (j : ℕ) (hj : j ∈ F.labels) : |x j - x i| ≤ 1 := by
      rw [← ord.labels, List.mem_toFinset] at hj
      rcases List.mem_cons.mp hj with rfl | mem
      · simp
      have pair := (List.pairwise_cons.mp ord.pairs).1 j mem
      rw [abs_of_nonneg (sub_nonneg.mpr pair.left)]
      exact sub_le_iff_le_add'.mpr pair.right
    have le := weighted (f := f) (y := fun j => x j - x i) lip bound
    rw [← center ord path, one_mul] at le
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans le)

/-- Rotate to either side of the requested label. No open gap or regular
vertical line has to attain the state. -/
theorem traces (ord : Order F v s x l) (path : Chain f a l a)
    (lip : ∀ u z, |φ u - φ z| ≤ dist u z) (hi : i ∈ F.labels) :
    φ (f i).left ≤ mean φ f x l a + jumps F f ∧
    φ (f i).right ≤ mean φ f x l a + jumps F f := by
  rw [← ord.labels, List.mem_toFinset] at hi
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hi
  obtain ⟨u,pre,tail⟩ := path.split
  obtain ⟨rfl,post⟩ := tail.head
  constructor
  · rw [← rotate ord pre]
    exact cut_le ord.rotate (tail.append pre) lip
  have first := pre.append (show Chain f (f i).left [i] (f i).right from .cons (.nil _))
  rw [show p ++ i :: q = (p ++ [i]) ++ q by simp] at ord ⊢
  rw [← rotate ord first]
  exact cut_le ord.rotate (post.append first) lip

private theorem segment {lo hi : ℝ} (path : Chain f a l b)
    (nd : l.Nodup) (sorted : l.Pairwise (fun i j => x i ≤ x j)) (len : lo ≤ hi)
    (box : ∀ i ∈ l, lo ≤ x i ∧ x i ≤ hi)
    (start : φ a ≤ R) (states : ∀ i ∈ l, φ (f i).right ≤ R) :
    hi * φ b - lo * φ a - (∑ i ∈ l.toFinset, x i * (φ (f i).right - φ (f i).left)) ≤
      (hi - lo) * R := by
  induction path generalizing lo with
  | nil =>
    simp only [List.toFinset_nil, Finset.sum_empty, sub_zero, ← sub_mul]
    exact mul_le_mul_of_nonneg_left start (sub_nonneg.mpr len)
  | @cons i l b _ ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    obtain ⟨left,right⟩ := box i List.mem_cons_self
    have tail := ih unique rest right
      (fun j hj => ⟨first _ hj,(box j (List.mem_cons_of_mem _ hj)).2⟩)
      (states i List.mem_cons_self) (fun j hj => states j (List.mem_cons_of_mem _ hj))
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using fresh)]
    linarith only [tail, mul_le_mul_of_nonneg_left start (sub_nonneg.mpr left)]

/-- The launch bound costs no spatial variation. This also applies to
signed observables and constant profiles. -/
theorem mean_le (ord : Order F v s x l) (path : Chain f a l a)
    (start : φ a ≤ R) (states : ∀ i ∈ F.labels, φ (f i).right ≤ R) :
    mean φ f x l a ≤ R := by
  cases l with
  | nil => simpa [mean] using start
  | cons i l =>
    have box (j : ℕ) (hj : j ∈ i :: l) : x i ≤ x j ∧ x j ≤ x i + 1 := by
      rcases List.mem_cons.mp hj with rfl|mem
      · simp
      have pair := (List.pairwise_cons.mp ord.pairs).1 j mem
      exact ⟨pair.left,pair.right⟩
    have cap := segment path ord.unique (ord.pairs.imp fun h => h.left)
      (le_add_of_nonneg_right zero_le_one) box start
      (fun j hj => states j (ord.labels ▸ List.mem_toFinset.mpr hj))
    unfold mean
    linarith only [cap]

private theorem block {z : ℝ} (path : Chain f a l b) (nd : (l ++ r).Nodup)
    (site : ∀ i ∈ l, x i = z) (φ : State → ℝ) :
    mean φ f x (l ++ r) a = mean φ f x r a - z * (φ b - φ a) := by
  have dis : Disjoint l.toFinset r.toFinset :=
    Finset.disjoint_left.mpr fun _ hl hr =>
      nd.disjoint (List.mem_toFinset.mp hl) (List.mem_toFinset.mp hr)
  have first : ∑ i ∈ l.toFinset, x i * (φ (f i).right - φ (f i).left) =
      z * (φ b - φ a) := by
    rw [← path.telescope (List.nodup_append.mp nd).1 φ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [site i (List.mem_toFinset.mp hi)]
  rw [mean, mean, List.toFinset_append, Finset.sum_union dis, first]
  abel

/-- The incoming pair and the entire packet have the same moment.
An empty output, even when it consumes the whole circle, keeps the
common exterior state. -/
theorem splice_eq {G : Gas} {c ε : ℝ} {p : ℕ × ℕ} {new : List ℕ}
    (pack : Packet G base c ε F f p g new) (pending : F.Pending s) (hp : p ∈ s)
    (ord : Order F (nominal G c f) s x (p.1 :: p.2 :: r)) (tie : x p.1 = x p.2)
    (path : Chain f (f p.1).left (p.1 :: p.2 :: r) (f p.1).left) (φ : State → ℝ) :
    mean φ (splice f g new) (insertAt x p new) (new ++ r) (f p.1).left =
      mean φ f x (p.1 :: p.2 :: r) (f p.1).left := by
  have old : Chain f (f p.1).left [p.1,p.2] (f p.2).right := by
    apply Chain.cons
    rw [path.head.2.head_eq]
    exact .cons (.nil _)
  have fresh := pack.chain.congr (g := splice f g new) fun i hi => ite_eq_left hi
  have after := pack.spliceOrder ord pending (pending.incoming _ hp)
  rw [block fresh after.unique (z := x p.1)
    (x := insertAt x p new) (fun i hi => ite_eq_left hi)]
  change _ = mean φ f x ([p.1,p.2] ++ r) (f p.1).left
  rw [block old (r := r) ord.unique (z := x p.1) (by simp [tie])]
  unfold mean
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  have keep := pack.old (Packet.remainder ord (List.mem_toFinset.mp hi)).1
  simp only [insertAt, splice, ite_eq_right keep]

private theorem offset_le {j : ℕ} (pending : F.Pending s)
    (hx : Before v x s i j) (hy : Before v y s i j)
    (same : Int.fract (x j - x i) = Int.fract (y j - y i)) :
    x j - x i ≤ y j - y i := by
  by_contra! lt
  have small := lt.trans_le (sub_le_iff_le_add'.mpr hx.right)
  rw [Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hy.left,small⟩] at same
  rcases hx.right.eq_or_lt with seam|strict
  · rw [seam,add_sub_cancel_left,Int.fract_one] at same
    exact (hx.seam seam).asymm pending (hy.tie (sub_eq_zero.mp same.symm).symm)
  rw [Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hx.left,sub_lt_iff_lt_add'.mpr strict⟩] at same
  exact lt.ne same.symm

private theorem same_head (pending : F.Pending s)
    (ord : Order F v s x (i :: l)) (path : Chain f a (i :: l) a)
    (ord' : Order F v s y (i :: r)) (path' : Chain f b (i :: r) b) (φ : State → ℝ) :
    mean φ f x (i :: l) a = mean φ f y (i :: r) b := by
  have state := path.head_eq.trans path'.head_eq.symm
  subst b
  suffices φ a - mean φ f x (i :: l) a = φ a - mean φ f y (i :: r) a from
    sub_right_injective this
  rw [center ord path φ (x i),center ord' path' φ (y i)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hl : j ∈ i :: l := by rw [← List.mem_toFinset,ord.labels]; exact hj
  have hr : j ∈ i :: r := by rw [← List.mem_toFinset,ord'.labels]; exact hj
  have same : Int.fract (x j - x i) = Int.fract (y j - y i) := by
    rw [← Int.fract_fract_sub_fract, ← Int.fract_fract_sub_fract (y j),
      ord.site _ hl, ord'.site _ hr, ord.site i List.mem_cons_self, ord'.site i List.mem_cons_self]
  by_cases e : j = i
  · simp [e]
  have hx := (List.pairwise_cons.mp ord.pairs).1 j ((List.mem_cons.mp hl).resolve_left e)
  have hy := (List.pairwise_cons.mp ord'.pairs).1 j ((List.mem_cons.mp hr).resolve_left e)
  rw [le_antisymm (offset_le pending hx hy same) (offset_le pending hy hx same.symm)]

/-- All representations of a nonempty scene give the same mean, including
representations whose cut splits a pending pair. -/
theorem agree (pending : F.Pending s) (ord : Order F v s x l) (path : Chain f a l a)
    (ord' : Order F v s y r) (path' : Chain f b r b) (ne : r ≠ []) (φ : State → ℝ) :
    mean φ f x l a = mean φ f y r b := by
  cases r with
  | nil => contradiction
  | cons i r =>
    have mem : i ∈ l := by
      rw [← List.mem_toFinset,ord.labels,← ord'.labels,List.mem_toFinset]
      exact List.mem_cons_self
    obtain ⟨p,q,rfl⟩ := List.append_of_mem mem
    obtain ⟨u,pre,post⟩ := path.split
    rw [← rotate ord pre]
    exact same_head pending ord.rotate (post.append pre) ord' path' φ

/-- Distance to the fixed base state. -/
def radial (base : State) (u : State) := dist u base

theorem radial_lip (base u z : State) :
    |radial base u - radial base z| ≤ dist u z := abs_dist_sub_le u z base

/-- A witness retains the value of a constant profile when the last
front disappears. For a nonempty word the choice is immaterial by `agree`. -/
def Bounded (φ : State → ℝ) (F : Scene ℕ) (v : Speed) (s : Pending) (f : Data) (R : ℝ) :=
  ∃ x l a, Order F v s x l ∧ Chain f a l a ∧ mean φ f x l a ≤ R

theorem of_inside (cyc : Cyclic F v s f) (pos : 0 ≤ R)
    (inside : Inside (closedBall base R) F f) : Bounded (radial base) F v s f R := by
  obtain ⟨x,l,a,ord,path⟩ := cyc
  cases l with
  | nil => exact ⟨x,[],base,ord,.nil _,by simpa [mean,radial] using pos⟩
  | cons i l =>
    refine ⟨x,_,a,ord,path,mean_le ord path ?_ (fun j hj => (inside j hj).2)⟩
    rw [path.head_eq]
    exact (inside i (ord.labels ▸ List.mem_toFinset.mpr List.mem_cons_self)).1

theorem Bounded.inside (h : Bounded (radial base) F v s f R) :
    Inside (closedBall base (R + jumps F f)) F f := by
  obtain ⟨_,_,_,ord,path,cap⟩ := h
  intro i hi
  obtain ⟨left,right⟩ := traces ord path (radial_lip base) hi
  exact ⟨left.trans (add_le_add_left cap _),right.trans (add_le_add_left cap _)⟩

theorem Bounded.fly {ids : Finset ℕ} {ε : ℝ}
    (h : Bounded φ F v ∅ f R) (lip : ∀ u z, |φ u - φ z| ≤ dist u z)
    (adj : (F.withSpeeds v).Adjustment ids ε w) (first : (F.withSpeeds w).First d)
    (speed : ∀ i ∈ F.labels, |w i| ≤ V) :
    Bounded φ ((F.withSpeeds w).move d) v ((F.withSpeeds w).arrivals d) f
      (R + V * jumps F f * d) := by
  obtain ⟨_,l,a,ord,path,cap⟩ := h
  refine ⟨_,l,a,ord.fly adj first,path,?_⟩
  have le := flight ord lip first.pos.le speed f a
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans le)).trans (add_le_add_left cap _)

theorem Bounded.replace {G : Gas} {c ε : ℝ} {p : ℕ × ℕ} {new : List ℕ}
    (h : Bounded φ F (nominal G c f) s f R) (pack : Packet G base c ε F f p g new)
    (pending : F.Pending s) (hp : p ∈ s) :
    Bounded φ (result G c F p g new) (nominal G c (splice f g new)) (s.erase p)
      (splice f g new) R := by
  obtain ⟨x,l,a,ord,path,cap⟩ := h
  have cyc : Cyclic F (nominal G c f) s f := ⟨x,l,a,ord,path⟩
  obtain ⟨_,_,cut,tie,chain⟩ := cyc.cut pending hp
  refine ⟨_,_,_,pack.spliceOrder cut pending (pending.incoming _ hp),
    pack.spliceChain cut chain,?_⟩
  rw [splice_eq pack pending hp cut tie chain, ← agree pending ord path cut chain (by simp)]
  exact cap

end Average

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m}
  {n k : ℕ} {t u V M Δ E D : ℝ} {x y : Memory} {F H : Scene ℕ} {s q : Pending}

namespace Clock
open Average

/-- The mean only pays for elapsed time. Each new running maximum is
charged once against the current spatial variation, even in the middle
of a simultaneous group. -/
theorem average_prefix (prev : A.tracker.Prefix 1 n t x F s) (hv : 0 ≤ V)
    (variation : ∀ {k u y H q}, A.tracker.Prefix 1 k u y H q → y.log <+: x.log →
      jumps H y.entries ≤ M)
    (speed : ∀ {k u y H w}, A.tracker.Prefix 1 k u y H ∅ → y.log <+: x.log →
      A.tracker.Tuned y H w → ∀ i ∈ H.labels, |w i| ≤ V) :
    Bounded (radial base) F (nominal G A.c x.entries) s x.entries
      (A.radius A.tracker.data + V * M * t) ∧
    A.radius x ≤ A.radius A.tracker.data + V * M * t + M := by
  have hm := (jumps_nonneg _ _).trans (variation prev (by rfl))
  induction prev with
  | start =>
    obtain ⟨pos,init⟩ := radius_initial.mp (le_refl (A.radius A.tracker.data))
    rw [mul_zero,add_zero]
    exact ⟨of_inside A.start.cyclic pos init,le_add_of_nonneg_right hm⟩
  | @fly n t d x F v prev tune first _ ih =>
    obtain ⟨mean,radius⟩ := ih variation speed
    have flew := mean.fly (radial_lip base) tune first (speed prev (by rfl) tune)
    have diff := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (variation prev (by rfl)) hv) first.pos.le
    rw [mul_add, ← add_assoc]
    obtain ⟨z,l,a,ord,path,cap⟩ := flew
    exact ⟨⟨z,l,a,ord,path,cap.trans (add_le_add_right diff _)⟩,
      radius.trans (add_le_add_left (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg hv hm) first.pos.le)) _)⟩
  | @replace n t x y F H s p prev hp rule loc ih =>
    have jump := variation (prev.replace hp rule loc) (by rfl)
    obtain ⟨g,new,sol,rfl,rfl⟩ := rule
    have sub : x.log <+: (x.append t F p g new).log := ⟨_,rfl⟩
    obtain ⟨mean,radius⟩ := ih (fun h l => variation h (l.trans sub))
      (fun h l => speed h (l.trans sub))
    obtain ⟨_,_,pack⟩ := sol.packet
    have next := mean.replace pack prev.pending hp
    refine ⟨next,radius_append.mpr ⟨radius,?_⟩⟩
    intro i hi
    have states := next.inside i (Finset.mem_union_right _ (List.mem_toFinset.mpr hi))
    simp only [splice,ite_eq_left hi] at states
    have inc := closedBall_subset_closedBall (x := base)
      (add_le_add_right jump (A.radius A.tracker.data + V * M * t))
    exact ⟨inc states.1,inc states.2⟩

end Clock

namespace Average
open UnitInteractions

/-- The full spatial variation uses every physical occurrence, including
contacts, and the actual distance across each live residual. -/
theorem jumps_le {f : Data} {c ε : ℝ} (m : GasSolver G base)
    (row : StateRow G base c ε F s f) (inside : Inside (closedBall base m.radius) F f) :
    jumps F f ≤ max m.J m.K * mass (signedRoster F f) +
      ∑ i ∈ residualLabels F f, dist (f i).left (f i).right := by
  rw [jumps, signedRoster, mass, Multiset.map_map, ← Finset.sum_eq_multiset_sum,
    residualLabels, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  cases kind : (f i).kind with
  | none => simp
  | some a =>
    have le := Extrema.edge_dist m (inside i hi).1 (inside i hi).2 (row.edge hi kind)
    simpa [kind,row.strength i hi,Entry.strength] using le

end Average

namespace Clock
open Average UnitInteractions

private theorem in_box (prev : A.tracker.Prefix 1 k u y H q) (sub : y.log <+: x.log)
    (small : A.radius x ≤ A.D.d) : Inside (closedBall base A.D.d) H y.entries := by
  have inc := closedBall_subset_closedBall (x := base) ((radius_mono sub.subset).trans small)
  exact fun i hi => ⟨inc (inside_radius prev i hi).1,inc (inside_radius prev i hi).2⟩

/-- A general tracker prefix allows every tuned velocity. No strengthened
choice of perturbation or restriction to a particular branch is needed. -/
theorem average_speed {w : Speed} (prev : A.tracker.Prefix 1 n t x F ∅)
    (small : A.radius x ≤ A.D.d) (tune : A.tracker.Tuned x F w) :
    ∀ i ∈ F.labels, |w i| ≤ A.c + A.ε := by
  intro i hi
  have pos := (zero_le_one.trans m.one).trans A.upper
  have bound : |nominal G A.c x.entries i| ≤ A.c := by
    cases kind : (x.entries i).kind with
    | none => simp [nominal,Entry.nominal,kind,abs_of_nonneg pos]
    | some a =>
      obtain ⟨_,row⟩ := (invariant prev).2.2
      have band := row.band (in_box prev (by rfl) small) A.D.bounds hi kind
      refine le_trans ?_ A.upper
      obtain ⟨family,σ⟩ := a
      cases family <;> simp only [LaunchSpeeds.Band] at band
      · rw [abs_of_pos band.1]
        exact band.2.le
      · rw [band,abs_zero]
        exact zero_le_one.trans m.one
      · rw [abs_of_neg band.2]
        exact neg_le.mp band.1.le
  have diff : |w i - nominal G A.c x.entries i| < A.ε := tune.small i hi
  linarith only [abs_sub_abs_le_abs_sub (w i) (nominal G A.c x.entries i),diff,bound]

/-- A replacement for the vertical-line estimate from instantaneous
physical mass and residual mass bounds on the given history. -/
theorem radius_of_masses (prev : A.tracker.Prefix 1 n t x F s)
    (small : A.radius x ≤ A.D.d)
    (loads : ∀ {k u y H q}, A.tracker.Prefix 1 k u y H q → y.log <+: x.log →
      mass (signedRoster H y.entries) ≤ Δ ∧
      (∑ i ∈ residualLabels H y.entries, dist (y.entries i).left (y.entries i).right) ≤ E) :
    A.radius x ≤ A.radius A.tracker.data + (A.c + A.ε + 1) * (max m.J m.K * Δ + E) := by
  have hv := add_nonneg ((zero_le_one.trans m.one).trans A.upper) A.pos.le
  have variation {k u y H q} (p : A.tracker.Prefix 1 k u y H q) (sub : y.log <+: x.log) :
      jumps H y.entries ≤ max m.J m.K * Δ + E := by
    obtain ⟨_,row⟩ := (invariant p).2.2
    have states := in_box p sub small
    have inc := closedBall_subset_closedBall (x := base) A.D.inside
    obtain ⟨physical,extra⟩ := loads p sub
    exact (jumps_le m row (fun i hi => ⟨inc (states i hi).1,inc (states i hi).2⟩)).trans
      (add_le_add (mul_le_mul_of_nonneg_left physical
        (m.sampling.nonneg.trans (le_max_right _ _))) extra)
  have speed {k u y H w} (p : A.tracker.Prefix 1 k u y H ∅) (sub : y.log <+: x.log)
      (tune : A.tracker.Tuned y H w) :=
    average_speed p ((radius_mono sub.subset).trans small) tune
  have h := (average_prefix prev hv variation speed).2
  have hm := (jumps_nonneg _ _).trans (variation prev (by rfl))
  linarith only [h,mul_le_mul_of_nonneg_left (prev.clock zero_le_one).2 (mul_nonneg hv hm)]

end Clock

namespace Clock
open Finiteness

/-- The current physical roster of an earlier prefix is a row of the
final physical subsequence, even after mixed edits on either end. -/
theorem signed_prefix (p : A.tracker.Prefix 1 k u y H q) (sub : y.log <+: x.log) :
    signedRoster H y.entries = Ticket.signedRows A (Ticket.steps x) y.size := by
  rw [← (prefix_signed_path p).last]
  change Ticket.signedRows A (Ticket.steps y) y.size = _
  have steps : Ticket.steps y <+: Ticket.steps x := sub.filter Ticket.physical
  cases len : y.size with
  | zero => rfl
  | succ j =>
    have hj : j < (Ticket.steps y).length := show j < y.size by omega
    rw [Ticket.signedRows_succ A hj, Ticket.signedRows_succ A (hj.trans_le steps.length_le),
      steps.getElem hj]

variable {U : Profile} {plan : Sampling.Plan m.F U} {j : ℕ} {δ : ℝ}

/-- Identify every signed row, using the same launch and binary event
readings as the local incident-packet estimate. -/
theorem average_rows (a : PathLedger.Physical plan j A.D.p D Δ)
    (prev : A.tracker.Prefix 1 n t x F s)
    (launch : ∃ l, LaunchSpeeds.Initial m plan j A.ε δ l ∧
      A.scene = LaunchSpeeds.scene G l ∧ A.entries = launchData l)
    (mesh : a.log.ε = A.ε) (len : a.n = x.size)
    (events : ∀ i (hi : i < x.size),
      ∃ pair, Ticket.PairRead A (x.atStep i hi) pair ∧ a.d.event i = pair.choose A.θ)
    (i : ℕ) (hi : i ≤ a.n) :
    Roster.values (a.history.row i) = Ticket.signedRows A (Ticket.steps x) i := by
  rw [a.values hi]
  induction i with
  | zero =>
    obtain ⟨l,init,scene,entries⟩ := launch
    rw [Ticket.signedRows_zero,scene,entries,signedRoster_launch,
      (initial_signedRoster init).2.2,BornTags.History.firstRow_values]
    simp only [PrefixLink.CrossingGeometry.Diagram.history,a.start,mesh,Sampling.Plan.initialDiagram]
  | succ i ih =>
    have lt : i < x.size := hi.trans_eq len
    obtain ⟨pair,read,event⟩ := events i lt
    have step := BornTags.History.SignedStep.of_layout a.layout hi (a.log.labels i hi)
      (a.updates.live hi) (a.log.fan i hi)
    rw [event,mesh,ih (Nat.le_of_succ_le hi)] at step
    obtain ⟨w,before,after⟩ := step
    obtain ⟨w',pre,post⟩ := ((prefix_signed_path prev).step i lt).2 pair read
    rw [after,post,add_left_cancel (before.symm.trans pre)]

end Clock

namespace ExtraTraces
open Ticket

variable (r : ExtraTraces A x F) (last : A.tracker.Prefix 1 n t x F s)
  {i : ℕ} {e : Ticket} {l rest : List Ticket}

include last

/-- A new residual reads either visit zero at a physical birth or the
output of a recorded mixed visit. Use the final paths in both cases. -/
private theorem emitted_size (split : x.log = l ++ e :: rest) (add : e.emits i) :
    let f := tag (l ++ [e]) i
    f < x.size ∧ ∃ j ≤ (r.error f).last,
      dist (e.packet i).left (e.packet i).right = (r.error f).size j := by
  have hist := Clock.prefix_history last
  have valid := hist.valid e (by rw [split]; simp)
  dsimp only
  rw [tag_append,ite_eq_left add.1]
  cases hp : e.physical with
  | true =>
    rw [ite_eq_left rfl]
    let f := (l.filter physical).length
    have display : steps x = l.filter physical ++ e :: rest.filter physical := by
      simp [steps,split,hp]
    have hf : f < x.size := by simp [Memory.size,display,f]
    have atStep : x.atStep f hf = e := by
      change (steps x)[f] = e
      simp [display,f]
    obtain ⟨a,pair⟩ := valid.pair hp
    obtain ⟨left,right⟩ := r.start f hf a (atStep.symm ▸ pair)
    refine ⟨hf,0,Nat.zero_le _,?_⟩
    rw [(Birth.read ⟨hp,i,add⟩ pair).2.2 i add]
    change dist (a.point A.θ) a.right = dist ((r.trace f).left 0) ((r.trace f).right 0)
    rw [trace,left,right]
  | false =>
    rw [ite_eq_right (by decide : false ≠ true)]
    have mem : e ∈ mixed x := List.mem_filter.mpr ⟨by rw [split]; simp,by simp [hp]⟩
    obtain ⟨j,hj,atVisit⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨f,hf,k,hk,index⟩ := r.cover j hj
    have hit := (r.reads f hf).hit k hk
    have birth := (r.reads f hf).birth k hk
    simp only [index,atVisit] at hit birth
    rw [mixedTag,prior_eq hist split] at birth
    rw [birth]
    refine ⟨hf,k+1,hk,?_⟩
    rw [(valid.mixed_emit hp).mp add,hit.after]
    rfl

/-- A bystander keeps its tag and its last recorded size. Thus every
earlier live residual occurs on the corresponding final path. -/
theorem earlier_size (init : A.NoResidual) (p : A.tracker.Prefix 1 k u y H q)
    (sub : y.log <+: x.log) (hi : Residual H y.entries i) :
    let f := tag y.log i
    f < x.size ∧ ∃ j ≤ (r.error f).last,
      dist (y.entries i).left (y.entries i).right = (r.error f).size j := by
  induction p with
  | start => exact (init i hi.1 hi.2).elim
  | fly _ _ _ _ ih => exact ih sub hi
  | @replace k u y z H I q pair prev hp rule loc ih =>
    obtain ⟨g,new,sol,rfl,rfl⟩ := rule
    let e : Ticket := ⟨u,H,pair,y.entries,g,new⟩
    obtain ⟨rest,eq⟩ := sub
    change (y.log ++ [e]) ++ rest = x.log at eq
    have split : x.log = y.log ++ e :: rest := by rw [← eq,List.append_assoc]; rfl
    have valid := (Clock.prefix_history last).valid e (by rw [split]; simp)
    change Residual (e.after A) e.next i at hi
    change tag (y.log ++ [e]) i < x.size ∧ ∃ j ≤ (r.error (tag (y.log ++ [e]) i)).last,
      dist (e.next i).left (e.next i).right = (r.error (tag (y.log ++ [e]) i)).size j
    rcases valid.source hi with add | ⟨old,_,_⟩
    · rw [next,splice,ite_eq_left add.1]
      exact r.emitted_size last split add
    obtain ⟨_,_,pack⟩ := valid.solver.packet
    have keep := pack.old old.1
    rw [tag_append,ite_eq_right keep,next,splice,ite_eq_right keep]
    exact ih ⟨_,split.symm⟩ old

/-- One terminal book bounds all earlier scenes, without any monotonicity
assumption on the choice of books across prefixes. -/
def earlierMap (init : A.NoResidual) (p : A.tracker.Prefix 1 k u y H q)
    (sub : y.log <+: x.log) (b : Finiteness.Book) (count : b.n = x.size)
    (paths : ∀ f < x.size, b.error f = r.error f) : ErrorMap H y.entries b := by
  refine ⟨tag y.log,?_,?_⟩
  · intro i hi j hj eq
    exact (Clock.prefix_rays p init).injective (Finset.mem_filter.mp hi) (Finset.mem_filter.mp hj) eq
  intro i hi
  obtain ⟨hf,j,hj,eq⟩ := r.earlier_size last init p sub (i := i) (Finset.mem_filter.mp hi)
  rw [count,paths _ hf]
  exact ⟨hf,j,hj,eq.le⟩

end ExtraTraces

namespace Clock
open UnitInteractions

/-- Read all spatial variations from a single terminal book. No estimate
on earlier running radii, other than the terminal chart bound, is used. -/
theorem radius_of_rows (prev : A.tracker.Prefix 1 n t x F s)
    (small : A.radius x ≤ A.D.d) (init : A.NoResidual)
    (rows : ∀ i ≤ x.size, mass (Ticket.signedRows A (Ticket.steps x) i) ≤ Δ)
    (r : ExtraTraces A x F) (b : Finiteness.Book) (count : b.n = x.size)
    (paths : ∀ i < x.size, b.error i = r.error i)
    (coeff : (A.c + A.ε + 1) * max m.J m.K ≤ D) :
    A.radius x ≤ A.radius A.tracker.data + D * Δ + D * b.nonphysical := by
  have pos (i : ℕ) (hi : i < b.n) : 0 ≤ (b.error i).size 0 := by
    rw [paths i (hi.trans_eq count)]
    exact dist_nonneg
  have loads {k u y H q} (p : A.tracker.Prefix 1 k u y H q) (sub : y.log <+: x.log) :
      mass (signedRoster H y.entries) ≤ Δ ∧
      (∑ i ∈ residualLabels H y.entries, dist (y.entries i).left (y.entries i).right) ≤
        b.nonphysical := by
    rw [signed_prefix p sub]
    exact ⟨rows _ (sub.filter Ticket.physical).length_le,
      (r.earlierMap prev init p sub b count paths).le_nonphysical pos⟩
  obtain ⟨w,e⟩ := loads prev (by rfl)
  have hd := (mass_nonneg _).trans w
  have he := (Finset.sum_nonneg (fun _ _ => dist_nonneg)).trans e
  have hv := add_nonneg (add_nonneg ((zero_le_one.trans m.one).trans A.upper) A.pos.le)
    zero_le_one
  have speed := (le_mul_of_one_le_right hv (m.one.trans (le_max_left m.J m.K))).trans coeff
  refine (radius_of_masses prev small loads).trans ?_
  rw [mul_add (A.c + A.ε + 1), ← mul_assoc, ← add_assoc]
  exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right coeff hd) _)
    (mul_le_mul_of_nonneg_right speed he)

variable {U : Profile} {plan : Sampling.Plan m.F U} {j : ℕ} {δ R : ℝ}

/-- The radius conclusion of `PathLedger.Lines.bound` from launch, the
physical events, and the paths of the terminal readout. -/
theorem radius_of_physical (a : PathLedger.Physical plan j A.D.p D Δ)
    (prev : A.tracker.Prefix 1 n t x F s)
    (small : A.radius x ≤ A.D.d) (coeff : (A.c + A.ε + 1) * max m.J m.K ≤ D)
    (launch : ∃ l, LaunchSpeeds.Initial m plan j A.ε δ l ∧
      A.scene = LaunchSpeeds.scene G l ∧ A.entries = launchData l)
    (mesh : a.log.ε = A.ε) (len : a.n = x.size)
    (events : ∀ i (hi : i < x.size),
      ∃ pair, Ticket.PairRead A (x.atStep i hi) pair ∧ a.d.event i = pair.choose A.θ)
    (r : ExtraTraces A x F) (b : Finiteness.Book) (count : b.n = x.size)
    (paths : ∀ i < x.size, b.error i = r.error i) :
    A.radius x ≤ A.radius A.tracker.data + D * Δ + D * b.nonphysical := by
  have init : A.NoResidual := by
    obtain ⟨_,_,_,entries⟩ := launch
    exact noResidual entries
  refine radius_of_rows prev small init ?_ r b count paths coeff
  intro i hi
  have h := hi.trans_eq len.symm
  rw [← average_rows a prev launch mesh len events i h]
  exact a.mass h

/-- The raw path table of the clock suffices. The readout can be chosen
on any realization of this log, since only the physical ticket data
and the sum of path peaks occur in the estimate. -/
theorem radius_of_average (a : PathLedger.Physical plan j A.D.p D Δ)
    (prev : A.tracker.Prefix 1 n t x F s)
    (small : A.radius x ≤ R) (domain : R ≤ Mixed.radius A.D A.B)
    (coeff : (A.c + A.ε + 1) * max m.J m.K ≤ D)
    (launch : ∃ l, LaunchSpeeds.Initial m plan j A.ε δ l ∧
      A.scene = LaunchSpeeds.scene G l ∧ A.entries = launchData l)
    (mesh : a.log.ε = A.ε) (len : a.n = x.size)
    (events : ∀ i (hi : i < x.size),
      ∃ pair, Ticket.PairRead A (x.atStep i hi) pair ∧ a.d.event i = pair.choose A.θ)
    (b : Finiteness.Book) (count : b.n = x.size) (errors : b.error = A.err x) :
    A.radius x ≤ A.radius A.tracker.data + D * Δ + D * b.nonphysical := by
  have init : A.NoResidual := by
    obtain ⟨_,_,_,entries⟩ := launch
    exact noResidual entries
  obtain ⟨r,paths⟩ := prefix_errors prev init (extraInside prev small domain)
  have box : A.radius x ≤ A.D.d :=
    (small.trans domain).trans ((min_le_left _ _).trans (min_le_left _ _))
  exact radius_of_physical a prev box coeff launch mesh len events r b count
    (fun i hi => (congrFun errors i).trans (paths i hi))

end Clock
end Cycle
end PeriodicEuler
end
end
