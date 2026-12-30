-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleAverage
public import PeriodicEuler.CycleLiftTrace

@[expose] public section
noncomputable section
namespace PeriodicEuler
namespace Cycle
open FreeFlight AffineRows

set_option autoImplicit false

variable {F H : Scene ℕ} {v x z : Speed} {s : Pending} {f g : Data}
    {l r new : List ℕ} {a b base : State} {G : Gas} {c ε : ℝ} {p : ℕ × ℕ}

/-! At a fixed observation point the weights for the profile are the
negatives of the levels. These can identify distinct sites. Halfway
between the old and new weights the order, ties and seam are unchanged,
so the two mean identities apply. Linearity then gives the endpoint. -/

namespace Average

private def midpointLift (y u : ℝ) := (u - level u y) / 2

private theorem strict_lift (y : ℝ) : StrictMono (midpointLift y) := by
  intro u q lt
  have le : level q y ≤ level u y :=
    add_le_add_left (Int.cast_le.mpr (Int.floor_mono (sub_le_sub_left lt.le y))) _
  unfold midpointLift
  linarith only [lt, le]

private theorem lift_add (y u : ℝ) (k : ℤ) :
    midpointLift y (u + k) = midpointLift y u + k := by
  unfold midpointLift level
  rw [← sub_sub y u, Int.floor_sub_intCast, Int.cast_sub]
  ring

private theorem lift_site (y : ℝ) {u q : ℝ} :
    Int.fract (midpointLift y u) = Int.fract (midpointLift y q) ↔
      Int.fract u = Int.fract q := by
  rw [Int.fract_eq_fract, Int.fract_eq_fract]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k, sub_eq_iff_eq_add'.mpr ((strict_lift y).injective
      (by rw [lift_add, sub_eq_iff_eq_add'.mp hk]))⟩
  rintro ⟨k,hk⟩
  exact ⟨k, sub_eq_iff_eq_add'.mpr (by rw [sub_eq_iff_eq_add'.mp hk, lift_add])⟩

private def stretch (F : Scene ℕ) (y : ℝ) : Scene ℕ :=
  { F with x := fun i => midpointLift y (F.x i) }

private theorem same_site (F : Scene ℕ) (y : ℝ) (i j : ℕ) :
    (stretch F y).site i 0 = (stretch F y).site j 0 ↔ F.site i 0 = F.site j 0 := by
  simp only [Scene.site_zero, stretch, lift_site]

private theorem stretch_pending (hs : F.Pending s) (y : ℝ) : (stretch F y).Pending s := by
  constructor
  · intro p hp
    have hit := hs.incoming p hp
    exact ⟨hit.left, hit.right, hit.faster, (same_site F y _ _).mpr hit.same,
      fun j hj eq => hit.only j hj ((same_site F y _ _).mp eq)⟩
  exact fun _ h _ k eq => hs.distinct h k ((same_site F y _ _).mp eq)

private theorem stretch_order (ord : Order F v s x l) (y : ℝ) :
    Order (stretch F y) v s (fun i => midpointLift y (x i)) l := by
  refine ⟨ord.unique, ord.labels, ?_, ord.pairs.imp ?_⟩
  · intro i hi
    simpa only [Scene.site_zero, stretch, lift_site] using ord.site i hi
  intro i j h
  have shift : midpointLift y (x i + 1) = midpointLift y (x i) + 1 := by
    simpa only [Int.cast_one] using lift_add y (x i) 1
  have mono := strict_lift y
  exact ⟨mono.monotone h.left, (mono.monotone h.right).trans_eq shift,
    fun e => h.tie (mono.injective e), fun e => h.seam (mono.injective (e.trans shift.symm))⟩

private theorem read_mean (ord : Order F v s x l) (path : Chain f a l a)
    (φ : State → ℝ) (y : ℝ) :
    φ (chainProfile x l f a y) =
      2 * mean φ f (fun i => midpointLift y (x i)) l a - mean φ f x l a := by
  rw [path.level_sum ord.unique (ord.pairs.imp fun h => ⟨h.left,h.right⟩) φ y]
  simp only [mean, midpointLift, div_mul_eq_mul_div, sub_mul, ← Finset.sum_div,
    Finset.sum_sub_distrib]
  ring

private theorem profile_ext {U V : Profile}
    (h : ∀ (φ : State → ℝ) (y : ℝ), φ (U y) = φ (V y)) : U = V := by
  funext y
  exact Prod.ext (h velocity y) (Prod.ext (h pressure y) (h entropy y))

end Average

open Average

/-- Moving the cut through a block of fronts preserves the entire
right-continuous profile, even when the block splits a tied packet. -/
theorem Order.chainProfile_rotate (ord : Order F v s x (l ++ r)) (pre : Chain f a l b)
    (post : Chain f b r a) :
    chainProfile (rotateLift x l) (r ++ l) f b = chainProfile x (l ++ r) f a := by
  apply profile_ext
  intro φ y
  have rot : (fun i => midpointLift y (rotateLift x l i)) =
      rotateLift (fun i => midpointLift y (x i)) l := by
    funext i
    simp only [rotateLift]
    split
    · simpa only [Int.cast_one] using lift_add y (x i) 1
    rfl
  rw [read_mean ord.rotate (post.append pre) φ y, read_mean ord (pre.append post) φ y, rot,
    Average.rotate (stretch_order ord y) pre, Average.rotate ord pre]

/-- Arbitrary choices of lifts and cuts agree on a nonempty scene.
An empty scene needs the same prescribed state at both cuts. -/
theorem Order.chainProfile_agree (ord : Order F v s x l) (hs : F.Pending s)
    (path : Chain f a l a) (ord' : Order F v s z r) (path' : Chain f b r b)
    (empty : r = [] → a = b) :
    chainProfile x l f a = chainProfile z r f b := by
  by_cases ne : r = []
  · have nil : l = [] := by simpa [ne] using ord.labels.trans ord'.labels.symm
    rw [nil, ne, empty ne]
    rfl
  apply profile_ext
  intro φ y
  rw [read_mean ord path φ y, read_mean ord' path' φ y,
    Average.agree (stretch_pending hs y) (stretch_order ord y) path (stretch_order ord' y) path' ne,
    Average.agree hs ord path ord' path' ne]

/-- At the cut just before the incoming pair, the whole output packet
has the same profile as the input. This includes total annihilation. -/
theorem Packet.chainProfile_splice (pack : Packet G base c ε F f p g new)
    (hs : F.Pending s) (hp : p ∈ s)
    (ord : Order F (nominal G c f) s x (p.1 :: p.2 :: r)) (tie : x p.1 = x p.2)
    (path : Chain f (f p.1).left (p.1 :: p.2 :: r) (f p.1).left) :
    chainProfile (insertAt x p new) (new ++ r) (splice f g new) (f p.1).left =
      chainProfile x (p.1 :: p.2 :: r) f (f p.1).left := by
  apply profile_ext
  intro φ y
  have packet : Packet G base c ε (stretch F y) f p g new :=
    ⟨pack.fresh, pack.unique, pack.chain, pack.legal, pack.ordered⟩
  have ins : (fun i => midpointLift y (insertAt x p new i)) =
      insertAt (fun i => midpointLift y (x i)) p new := by
    funext i
    simp only [insertAt]
    split <;> rfl
  rw [read_mean (pack.spliceOrder ord hs (hs.incoming _ hp)) (pack.spliceChain ord path) φ y,
    read_mean ord path φ y, ins,
    Average.splice_eq packet (stretch_pending hs y) hp (stretch_order ord y)
      (congrArg (midpointLift y) tie) path,
    Average.splice_eq pack hs hp ord tie path]

/-- The cuts on the two sides may be chosen independently. If the
result is empty, read the common exterior state of the removed pair. -/
theorem Packet.chainProfile_eq (pack : Packet G base c ε F f p g new)
    (hs : F.Pending s) (hp : p ∈ s)
    (ord : Order F (nominal G c f) s x l) (path : Chain f a l a)
    (ord' : Order (result G c F p g new) (nominal G c (splice f g new)) (s.erase p) z r)
    (path' : Chain (splice f g new) b r b) (empty : r = [] → b = (f p.1).left) :
    chainProfile z r (splice f g new) b = chainProfile x l f a := by
  have cyc : Cyclic F (nominal G c f) s f := ⟨x,l,a,ord,path⟩
  obtain ⟨_,_,cut,tie,chain⟩ := cyc.cut hs hp
  have hit := hs.incoming _ hp
  have after := pack.spliceOrder cut hs hit
  have live := hs.erase hp (pack.local_result hit)
  rw [ord.chainProfile_agree hs path cut chain (by simp),
    ← pack.chainProfile_splice hs hp cut tie chain]
  exact (after.chainProfile_agree live (pack.spliceChain cut chain) ord' path'
    (fun nil => (empty nil).symm)).symm

/-- Only consulted on an empty word. The last edit then consumed the
whole circle. In the absence of edits retain the given initial state. -/
def Memory.emptyState (h : Memory) (initial : State) : State :=
  match h.log.getLast? with
  | none => initial
  | some e => (e.trace e.pair.1).left

theorem Memory.emptyState_append (h : Memory) (t : ℝ) (F : Scene ℕ)
    (p : ℕ × ℕ) (g : Data) (new : List ℕ) (initial : State) :
    (h.append t F p g new).emptyState initial = (h.entries p.1).left := by
  simp [Memory.emptyState, Memory.append]

namespace Clock

variable {m : GasSolver G base} {A : Clock m} {h k : Memory} {initial : State}
    {γ t d : ℝ} {n : ℕ}

/-- A cut at a single instant. The same data work before, during and
after a simultaneous group, with no reference to a time partition. -/
structure Endpoint (A : Clock m) (initial : State) (h : Memory) (F : Scene ℕ) (s : Pending) where
  lift : Speed
  word : List ℕ
  cut : State
  order : Order F (nominal G A.c h.entries) s lift word
  chain : Chain h.entries cut word cut
  empty : word = [] → cut = h.emptyState initial

def Endpoint.profile (e : A.Endpoint initial h F s) : Profile :=
  chainProfile e.lift e.word h.entries e.cut

theorem Endpoint.profile_empty (e : A.Endpoint initial h F s) (nil : F.labels = ∅) :
    e.profile = fun _ => h.emptyState initial := by
  have he : e.word = [] := by simpa using e.order.labels.trans nil
  rw [profile, he, e.empty he]
  rfl

/-- The moving gap readout can use the same fallback for every choice of
cut. This matters on the clear flight after the last labels disappear. -/
theorem Endpoint.gapFlow_eq (e : A.Endpoint initial h F ∅) (v : Speed) :
    gapFlow (F.withSpeeds v) h.entries e.cut =
      gapFlow (F.withSpeeds v) h.entries (h.emptyState initial) := by
  rcases F.labels.eq_empty_or_nonempty with nil | ne
  · rw [e.empty (by simpa using e.order.labels.trans nil)]
  funext t y
  have live : ((F.withSpeeds v).move t).labels.Nonempty := ne
  simp only [gapFlow, gapProfile, dite_eq_left live]

theorem Endpoint.agree (e e' : A.Endpoint initial h F s) (hs : F.Pending s) :
    e.profile = e'.profile := by
  refine e.order.chainProfile_agree hs e.chain e'.order e'.chain fun nil => ?_
  have he : e.word = [] := by simpa [nil] using e.order.labels.trans e'.order.labels.symm
  exact (e.empty he).trans (e'.empty nil).symm

/-- At launch the prescribed initial cut also fixes an empty scene. -/
theorem Endpoint.profile_start (e : A.Endpoint initial A.tracker.data A.scene ∅)
    (ord : Order A.scene (nominal G A.c A.entries) ∅ x l)
    (path : Chain A.entries initial l initial) :
    e.profile = chainProfile x l A.entries initial := by
  refine e.order.chainProfile_agree ⟨by simp, by simp⟩ e.chain ord path fun nil => ?_
  exact e.empty (by simpa [nil] using e.order.labels.trans ord.labels.symm)

/-- The invariant supplies a closed word. No solver safety or mass
bound is needed to read a chosen prefix. -/
def Chosen.endpoint (run : A.Chosen γ n t h F s) (initial : State) : A.Endpoint initial h F s :=
  Classical.choice (by
    obtain ⟨_,row⟩ := (invariant run.forget).2.2
    obtain ⟨x,l,a,ord,path⟩ := row.cyclic
    cases l with
    | nil => exact ⟨⟨x,[],_,ord,.nil _,fun _ => rfl⟩⟩
    | cons i l => exact ⟨⟨x,_,a,ord,path,by simp⟩⟩)

/-- Move a cut without changing its state or its word. -/
def Endpoint.fly (e : A.Endpoint initial h F ∅) (tune : A.tracker.Tuned h F v)
    (first : (F.withSpeeds v).First d) :
    A.Endpoint initial h ((F.withSpeeds v).move d) ((F.withSpeeds v).arrivals d) :=
  ⟨_,_,_,e.order.fly tune first,e.chain,e.empty⟩

def Endpoint.fly_clear (e : A.Endpoint initial h F ∅) (tune : A.tracker.Tuned h F v)
    (hd : 0 ≤ d) (clear : (F.withSpeeds v).Clear d) :
    A.Endpoint initial h ((F.withSpeeds v).move d) ∅ :=
  ⟨_,_,_,e.order.fly_clear tune hd clear,e.chain,e.empty⟩

/-- Both solver branches preserve the exact endpoint, including a
replacement in the middle of a group or one leaving no labels. -/
theorem Chosen.profile_replace (prev : A.Chosen γ n t h F s) (hp : p ∈ s)
    (rule : A.tracker.solve t h F p k H) (src : A.Endpoint initial h F s)
    (dst : A.Endpoint initial k H (s.erase p)) : dst.profile = src.profile := by
  obtain ⟨g,new,sol,rfl,rfl⟩ := rule
  obtain ⟨_,_,pack⟩ := sol.packet
  exact pack.chainProfile_eq prev.forget.pending hp src.order src.chain dst.order dst.chain
    (fun nil => (dst.empty nil).trans (Memory.emptyState_append _ _ _ _ _ _ _))

private theorem arrivals_move (F : Scene ℕ) (d : ℝ) :
    (F.move d).arrivals 0 = F.arrivals d := by
  ext ⟨i,j⟩
  simp only [Scene.mem_arrivals, Scene.move_site_zero]
  rfl

private theorem Chosen.arrivals_of_past (prev : A.Chosen γ n t h F s)
    (hp : p ∈ s) (past : ∀ e ∈ h.log, e.time < t) : F.arrivals 0 = s := by
  cases prev with
  | start => exact (Finset.notMem_empty _ hp).elim
  | fly => exact arrivals_move _ _
  | @replace _ t h _ F _ _ q _ _ rule _ =>
    obtain ⟨g,new,_,rfl,rfl⟩ := rule
    exact (lt_irrefl t (past ⟨t,F,q,h.entries,g,new⟩ (by simp [Memory.append]))).elim

/-- Start with any ordered landing at the first ticket of this group.
Every intermediate prefix and the fully processed group give exactly
that profile. The suffix may include both physical and mixed edits. -/
theorem Chosen.profile_group {e : Ticket} {prior rest : List Ticket}
    (run : A.Chosen γ n t h F s) (split : h.log = prior ++ e :: rest)
    (time : e.time = t) (past : ∀ b ∈ prior, b.time < e.time)
    (ord : Order e.before (nominal G A.c e.trace) (e.before.arrivals 0) x l)
    (path : Chain e.trace a l a) (dst : A.Endpoint initial h F s) :
    dst.profile = chainProfile x l e.trace a := by
  induction run generalizing rest with
  | start => simp [tracker] at split
  | @fly _ t d h _ _ prev _ first _ _ =>
    have le := prev.history.past e (by rw [split]; simp)
    exact ((le.trans_lt (lt_add_of_pos_right t first.pos)).ne time).elim
  | @replace _ t h _ F _ s p prev hp rule _ ih =>
    rw [prev.profile_replace hp rule (prev.endpoint initial) dst]
    obtain ⟨g,new,_,rfl,rfl⟩ := rule
    let last : Ticket := ⟨t,F,p,h.entries,g,new⟩
    change h.log ++ [last] = prior ++ e :: rest at split
    cases rest using List.reverseRecOn with
    | nil =>
      have eq : last = e ∧ h.log = prior := by simpa using congrArg List.reverse split
      obtain ⟨rfl,rfl⟩ := eq
      have hs := prev.forget.pending
      change Order F (nominal G A.c h.entries) (F.arrivals 0) x l at ord
      rw [prev.arrivals_of_past hp past] at ord
      exact (prev.endpoint initial).order.chainProfile_agree hs (prev.endpoint initial).chain
        ord path fun nil => by
          have mem := (hs.incoming p hp).left
          simp [← ord.labels, nil] at mem
    | append_singleton rest b =>
      rw [← List.cons_append, ← List.append_assoc] at split
      have prevSplit : h.log = prior ++ e :: rest := by
        simpa only [List.dropLast_concat] using congrArg List.dropLast split
      exact ih prevSplit time (prev.endpoint initial)

/-- Apply the group identity directly to the moving word from a chosen
departure. The first ticket identifies the landing scene and entries.
No relation between the departure and destination cuts is assumed. -/
theorem Chosen.profile_landing {i : ℕ} {u : ℝ} {e : Ticket} {rest : List Ticket}
    (depart : A.Chosen γ i u h F ∅) (tune : A.tracker.Tuned h F v)
    (first : (F.withSpeeds v).First d) (run : A.Chosen γ n (u+d) k H s)
    (split : k.log = h.log ++ e :: rest) (time : e.time = u+d)
    (before : e.before = (F.withSpeeds v).move d) (trace : e.trace = h.entries)
    (src : A.Endpoint initial h F ∅) (dst : A.Endpoint initial k H s) :
    dst.profile = chainProfile (fun j => src.lift j + v j * d) src.word h.entries src.cut := by
  have past (b : Ticket) (hb : b ∈ h.log) : b.time < e.time := by
    rw [time]
    exact (depart.history.past b hb).trans_lt (lt_add_of_pos_right _ first.pos)
  have order : Order e.before (nominal G A.c e.trace) (e.before.arrivals 0)
      (fun j => src.lift j + v j * d) src.word := by
    rw [before, trace, arrivals_move]
    exact (src.fly tune first).order
  have path : Chain e.trace src.cut src.word src.cut := by
    rw [trace]
    exact src.chain
  rw [run.profile_group split time past order path dst, trace]

end Clock

end Cycle
end PeriodicEuler
end
end
