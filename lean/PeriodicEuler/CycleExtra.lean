-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleRay
public import PeriodicEuler.CycleMass

@[expose] public section
noncomputable section
open Set Metric
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Ticket

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m}
    {F : Scene ℕ} {x z : Memory} {e : Ticket} {n i j k f : ℕ} {t : ℝ} {s : Pending}

/-- The two named entries fix all the data of the binary meeting. -/
theorem Ticket.PairRead.unique {a b : FirstStep.Pair A.D A.ε}
    (ha : PairRead A e a) (hb : PairRead A e b) : a = b := by
  have l := ha.left.symm.trans hb.left
  have r := ha.right.symm.trans hb.right
  cases a
  cases b
  simp only [Entry.mk.injEq, Option.some.injEq] at l r
  obtain ⟨rfl, rfl, rfl⟩ := l
  obtain ⟨_, rfl, rfl⟩ := r
  rfl

/-- The two extra domain checks needed to read the actual states in the
mixed box. A binary solver with no residual still gets its two endpoints. -/
structure ExtraInside (A : Clock m) (x : Memory) : Prop where
  physical : ∀ e ∈ steps x, ∀ a, PairRead A e a →
    a.point A.θ ∈ closedBall base A.B.d ∧ a.right ∈ closedBall base A.B.d
  mixed : ∀ e ∈ Ticket.mixed x, (e.trace e.pair.2).right ∈ closedBall base A.B.d

theorem ExtraInside.of_tape (a : Tape A x)
    (physical : ∀ i, ∀ hi : i < x.size, (a.meeting i hi).point A.θ ∈ closedBall base A.B.d ∧
      (a.meeting i hi).right ∈ closedBall base A.B.d)
    (extra : ∀ e ∈ Ticket.mixed x, (e.trace e.pair.2).right ∈ closedBall base A.B.d) :
    ExtraInside A x := by
  refine ⟨?_, extra⟩
  intro e he b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  rw [hb.unique (a.pair hi)]
  exact physical i hi

private theorem ExtraInside.prev (h : ExtraInside A z) (log : z.log = x.log ++ [e]) :
    ExtraInside A x := by
  have keep {p : Ticket → Bool} {a : Ticket} (ha : a ∈ x.log.filter p) :
      a ∈ z.log.filter p := by
    rw [log, List.filter_append]
    exact List.mem_append_left _ ha
  exact ⟨fun a ha => h.physical a (keep ha), fun a ha => h.mixed a (keep ha)⟩

/-- The mixed indices refer to the entire prefix, in order of processing. -/
structure ExtraTrack (A : Clock m) where
  trace : MixedFront.Track A.B
  index : ℕ → ℕ

namespace ExtraTrack

variable {U P T R : State} {w : ExtraTrack A} {y : Family × ℝ}

def fresh (hU : U ∈ closedBall base A.B.d) (hP : P ∈ closedBall base A.B.d) :
    ExtraTrack A where
  trace := {
    last := 0
    left := fun _ => U
    right := fun _ => P
    wave := fun _ => (.contact, 0)
    inside := fun _ _ => ⟨hU, hP⟩
    incoming := by simp
    outgoing := by simp }
  index := fun _ => 0

def push (w : ExtraTrack A) (j : ℕ) (y : Family × ℝ)
    (hT : T ∈ closedBall base A.B.d) (hR : R ∈ closedBall base A.B.d)
    (hin : MixedFront.Physical m y.1 y.2 (w.trace.right w.trace.last) R)
    (hout : MixedFront.Physical m y.1 y.2 (w.trace.left w.trace.last) T) :
    ExtraTrack A where
  trace := {
    last := w.trace.last + 1
    left := fun k => if k ≤ w.trace.last then w.trace.left k else T
    right := fun k => if k ≤ w.trace.last then w.trace.right k else R
    wave := fun k => if k < w.trace.last then w.trace.wave k else y
    inside := by
      intro k _
      by_cases h : k ≤ w.trace.last
      · simpa only [ite_eq_left h] using w.trace.inside k h
      · simp only [ite_eq_right h]
        exact ⟨hT, hR⟩
    incoming := by
      intro k hk
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | lt
      · simpa using hin
      · simp only [ite_eq_left lt, ite_eq_left lt.le, ite_eq_left (Nat.succ_le_of_lt lt)]
        exact w.trace.incoming k lt
    outgoing := by
      intro k hk
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | lt
      · simpa using hout
      · simp only [ite_eq_left lt, ite_eq_left lt.le, ite_eq_left (Nat.succ_le_of_lt lt)]
        exact w.trace.outgoing k lt }
  index k := if k < w.trace.last then w.index k else j

/-- Both sides of the visit are read from the ticket itself. -/
structure Hit (e : Ticket) (y : Family × ℝ) (U P T R : State) : Prop where
  wave : (e.trace e.pair.2).kind = some y
  before : e.trace e.pair.1 = ⟨U, P, none⟩
  after : e.packet (Mixed.first e.before + 1) = ⟨T, R, none⟩

structure Reads (w : ExtraTrack A) (x : Memory) (f : ℕ) : Prop where
  valid : ∀ k < w.trace.last, w.index k < (mixed x).length
  birth : ∀ k, ∀ hk : k < w.trace.last, mixedTag x ((mixed x)[w.index k]'(valid k hk)) = f
  hit : ∀ k, ∀ hk : k < w.trace.last, Hit ((mixed x)[w.index k]'(valid k hk)) (w.trace.wave k)
    (w.trace.left k) (w.trace.right k) (w.trace.left (k+1)) (w.trace.right (k+1))
  ordered : ∀ j k, j < k → k < w.trace.last → w.index j < w.index k

theorem Reads.once (r : w.Reads x f) (hj : j < w.trace.last) (hk : k < w.trace.last)
    (eq : w.index j = w.index k) : j = k := by
  rcases lt_trichotomy j k with lt | same | gt
  · exact ((r.ordered j k lt hk).ne eq).elim
  · exact same
  exact ((r.ordered k j gt hj).ne eq.symm).elim

end ExtraTrack

/-- A previous mixed index has the same ticket and the same prior log
after one more edit, even within a group of simultaneous edits. -/
private theorem same_tag {H : Scene ℕ} {q : Pending}
    (old : History A t x F s) (new : History A t z H q)
    (log : z.log = x.log ++ [e]) (a : Ticket) (ha : a ∈ mixed x) :
    mixedTag z a = mixedTag x a := by
  obtain ⟨l, split⟩ := split_prior old ha
  have eq : z.log = prior x a ++ a :: (l ++ [e]) := by
    rw [log, split, List.append_assoc, List.cons_append]
  rw [mixedTag, prior_eq new eq]
  rfl

namespace ExtraTrack
variable {w : ExtraTrack A} {T R : State} {y : Family × ℝ}

private theorem Reads.keep (r : w.Reads x f) {l : List Ticket}
    (eq : mixed z = mixed x ++ l)
    (same : ∀ a ∈ mixed x, mixedTag z a = mixedTag x a) : w.Reads z f := by
  refine ⟨fun k hk => ?_, ?_, ?_, r.ordered⟩
  · rw [eq, List.length_append]
    exact (r.valid k hk).trans_le (Nat.le_add_right _ _)
  · intro k hk
    have h := r.valid k hk
    simp only [eq, List.getElem_append_left h]
    exact (same _ (List.getElem_mem h)).trans (r.birth k hk)
  intro k hk
  simp only [eq, List.getElem_append_left (r.valid k hk)]
  exact r.hit k hk

private theorem Reads.push (r : w.Reads x f)
    (eq : mixed z = mixed x ++ [e])
    (same : ∀ a ∈ mixed x, mixedTag z a = mixedTag x a)
    (tag : mixedTag z e = f)
    (hT : T ∈ closedBall base A.B.d) (hR : R ∈ closedBall base A.B.d)
    (hin : MixedFront.Physical m y.1 y.2 (w.trace.right w.trace.last) R)
    (hout : MixedFront.Physical m y.1 y.2 (w.trace.left w.trace.last) T)
    (hit : Hit e y (w.trace.left w.trace.last) (w.trace.right w.trace.last) T R) :
    (w.push (mixed x).length y hT hR hin hout).Reads z f := by
  have old := r.keep eq same
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | lt
    · simp [ExtraTrack.push, eq]
    · simpa only [ExtraTrack.push, ite_eq_left lt] using old.valid k lt
  · intro k hk
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | lt
    · simpa [ExtraTrack.push, eq] using tag
    · simpa only [ExtraTrack.push, ite_eq_left lt] using old.birth k lt
  · intro k hk
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | lt
    · simpa [ExtraTrack.push, eq] using hit
    · simpa only [ExtraTrack.push, ite_eq_left lt, ite_eq_left lt.le,
        ite_eq_left (Nat.succ_le_of_lt lt)] using old.hit k lt
  intro j k lt hk
  have hj := lt.trans_le (Nat.le_of_lt_succ hk)
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | h
  · simpa [ExtraTrack.push, hj] using r.valid j hj
  · simpa only [ExtraTrack.push, ite_eq_left hj, ite_eq_left h] using r.ordered j k lt h

end ExtraTrack

/-- One path per physical ticket. Only the values below `x.size` are
used. Coverage and strict index order account for all mixed tickets. -/
structure ExtraTraces (A : Clock m) (x : Memory) (F : Scene ℕ) where
  tracks : ℕ → ExtraTrack A
  start : ∀ f, ∀ hf : f < x.size, ∀ a, PairRead A (x.atStep f hf) a →
    (tracks f).trace.left 0 = a.point A.θ ∧ (tracks f).trace.right 0 = a.right
  reads : ∀ f < x.size, (tracks f).Reads x f
  cover : ∀ j < (mixed x).length, ∃ f < x.size, ∃ k < (tracks f).trace.last,
    (tracks f).index k = j
  current : ∀ i, Residual F x.entries i →
    let w := (tracks (tag x.log i)).trace
    w.left w.last = (x.entries i).left ∧ w.right w.last = (x.entries i).right

namespace ExtraTraces

variable (r : ExtraTraces A x F)

def trace (f : ℕ) := (r.tracks f).trace
def index (f : ℕ) := (r.tracks f).index

/-- The list is indexed by the physical subsequence, including exact solves. -/
def list : List (MixedFront.Track A.B) := (List.range x.size).map r.trace

@[simp] theorem length_list : r.list.length = x.size := by simp [list]

theorem get_list (hf : f < x.size) : r.list[f]'(by rwa [r.length_list]) = r.trace f := by
  simp [list]

/-- The associated sublist of indices in the mixed subsequence. -/
def indices (f : ℕ) := (List.range (r.trace f).last).map (r.index f)

@[simp] theorem length_indices (f : ℕ) : (r.indices f).length = (r.trace f).last := by
  simp [indices]

theorem get_indices (hk : k < (r.trace f).last) :
    (r.indices f)[k]'(by rwa [r.length_indices]) = r.index f k := by
  simp [indices]

theorem left (p : A.tracker.Prefix 1 n t x F s) (i : ℕ) (hi : i < x.size) :
    (r.trace i).left 0 = ((Clock.tape p).meeting i hi).point A.θ :=
  (r.start i hi _ ((Clock.tape p).pair hi)).1

theorem right (p : A.tracker.Prefix 1 n t x F s) (i : ℕ) (hi : i < x.size) :
    (r.trace i).right 0 = ((Clock.tape p).meeting i hi).right :=
  (r.start i hi _ ((Clock.tape p).pair hi)).2

theorem valid (hf : f < x.size) (k : ℕ) (hk : k < (r.trace f).last) :
    r.index f k < (mixed x).length := (r.reads f hf).valid k hk

theorem birth (hf : f < x.size) (k : ℕ) (hk : k < (r.trace f).last) :
    mixedTag x ((mixed x)[r.index f k]'(r.valid hf k hk)) = f :=
  (r.reads f hf).birth k hk

theorem wave (hf : f < x.size) (k : ℕ) (hk : k < (r.trace f).last) :
    let e := (mixed x)[r.index f k]'(r.valid hf k hk)
    (e.trace e.pair.2).kind = some ((r.trace f).wave k) :=
  ((r.reads f hf).hit k hk).wave

theorem once (hf : f < x.size) (j : ℕ) (hj : j < (r.trace f).last)
    (k : ℕ) (hk : k < (r.trace f).last) (eq : r.index f j = r.index f k) : j = k :=
  (r.reads f hf).once hj hk eq

theorem distinct {g : ℕ} (hf : f < x.size) (hg : g < x.size)
    (hj : j < (r.trace f).last) (hk : k < (r.trace g).last)
    (eq : r.index f j = r.index g k) : f = g ∧ j = k := by
  have same := r.birth hf j hj
  simp only [eq] at same
  have fg := same.symm.trans (r.birth hg k hk)
  subst g
  exact ⟨rfl, r.once hf j hj k hk eq⟩

/-- Recover the unique local visit of any mixed ticket from its birth tag. -/
theorem unique_visit (hj : j < (mixed x).length) :
    let b := mixedTag x (mixed x)[j]
    ∃! k, k < (r.trace b).last ∧ r.index b k = j := by
  obtain ⟨f, hf, k, hk, eq⟩ := r.cover j hj
  have tag := r.birth hf k hk
  change r.index f k = j at eq
  simp only [eq] at tag
  simp only [tag]
  exact ⟨k, ⟨hk, eq⟩, fun l hl => r.once hf l hl.1 k hk (hl.2.trans eq.symm)⟩

/-- A ticket with no emitted jump has no mixed visits. -/
theorem no_visits (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (hf : f < x.size) (none : ¬ (x.atStep f hf).Birth) : (r.trace f).last = 0 := by
  by_contra! nz
  have pos := Nat.pos_of_ne_zero nz
  have origin := Clock.mixed_origin p init (List.getElem_mem (r.valid hf 0 pos))
  rw [r.birth hf 0 pos] at origin
  exact none origin.birth

/-- The unused path is a single state pair with equal endpoints, including
when the simplified solver happens to leave no jump. -/
theorem no_residual (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (hf : f < x.size) (absent : ¬ (x.atStep f hf).Birth) :
    (r.trace f).last = 0 ∧ (r.trace f).left 0 = (r.trace f).right 0 := by
  refine ⟨r.no_visits p init hf absent, ?_⟩
  rw [r.left p f hf, r.right p f hf]
  apply ((Clock.tape p).pair hf).result.roster.no_extra.mp
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨mem, kind⟩ := List.mem_filter.mp ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
  exact absent ⟨((Clock.tape p).valid_at hf).2, i, hi, by simpa using kind⟩

def error (f : ℕ) := (r.trace f).path

/-- The last path size equals the actual jump of the live label. -/
theorem final (i : ℕ) (hi : Residual F x.entries i) :
    (r.error (tag x.log i)).size (r.error (tag x.log i)).last =
      dist (x.entries i).left (x.entries i).right := by
  obtain ⟨l, h⟩ := r.current i hi
  unfold error trace MixedFront.Track.path
  dsimp only
  rw [l, h]

/-- Any book using these paths admits the map at the terminal scene.
The witness for its size bound is the final state of the very same path. -/
def errorMap (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (b : Finiteness.Book) (count : b.n = x.size)
    (paths : ∀ f < x.size, b.error f = r.error f) : ErrorMap F x.entries b := by
  have rays := Clock.prefix_rays p init
  refine ⟨tag x.log, ?_, ?_⟩
  · intro i hi j hj eq
    exact rays.injective (Finset.mem_filter.mp hi) (Finset.mem_filter.mp hj) eq
  intro i hi
  have live : Residual F x.entries i := Finset.mem_filter.mp hi
  have lt : tag x.log i < x.size := (rays.read i live).choose
  rw [count, paths _ lt]
  exact ⟨lt, _, le_rfl, (r.final i live).symm.le⟩

end ExtraTraces

private structure ExtraEdit (A : Clock m) (x z : Memory) (e : Ticket) : Prop where
  valid : e.Valid A
  before : e.trace = x.entries
  after : z.entries = e.next
  log : z.log = x.log ++ [e]
  link : (e.trace e.pair.1).right = (e.trace e.pair.2).left
  rays : Rays A.c e.time x.log e.before x.entries
  same : ∀ a ∈ mixed x, mixedTag z a = mixedTag x a
  last : mixedTag z e = tag x.log e.pair.1
  inside : ExtraInside A z

namespace ExtraEdit

private theorem kept (h : ExtraEdit A x z e) (hi : Residual e.before e.trace i)
    (one : i ≠ e.pair.1) (two : i ≠ e.pair.2) :
    Residual e.before x.entries i ∧ tag z.log i = tag x.log i ∧
      z.entries i = x.entries i := by
  obtain ⟨_, _, pack⟩ := h.valid.solver.packet
  have old := pack.old hi.1
  refine ⟨h.before ▸ hi, ?_, ?_⟩
  · rw [h.log]
    exact (h.valid.retained hi one two).2.2
  rw [h.after, next, splice, ite_eq_right old, h.before]

private theorem binary (h : ExtraEdit A x z e) (r : ExtraTraces A x e.before)
    (hp : e.physical = true) :
    Nonempty (ExtraTraces A z (e.after A)) := by
  have ps : steps z = steps x ++ [e] := by simp [steps, h.log, List.filter_append, hp]
  have ms : mixed z = mixed x := by simp [mixed, h.log, List.filter_append, hp]
  have size : z.size = x.size + 1 := by simp [Memory.size, ps]
  obtain ⟨a, read⟩ := h.valid.pair hp
  have small := h.inside.physical e (by simp [ps]) a read
  let w := ExtraTrack.fresh (A := A) small.1 small.2
  let tracks := fun f => if f = x.size then w else r.tracks f
  refine ⟨⟨tracks, ?_, ?_, ?_, ?_⟩⟩
  · intro f hf b hb
    rw [size] at hf
    rcases (Nat.le_of_lt_succ hf).eq_or_lt with rfl | lt
    · simp only [Memory.atStep, List.get_eq_getElem, ps, Memory.size,
        List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hb
      rw [hb.unique read]
      simp [tracks, w, ExtraTrack.fresh]
    · simp only [Memory.atStep, List.get_eq_getElem, ps, List.getElem_append_left lt] at hb
      simp only [tracks, ite_eq_right lt.ne]
      exact r.start f lt b hb
  · intro f hf
    rw [size] at hf
    rcases (Nat.le_of_lt_succ hf).eq_or_lt with rfl | lt
    · simp only [tracks, ite_true]
      exact ⟨by simp [w, ExtraTrack.fresh], by simp [w, ExtraTrack.fresh],
        by simp [w, ExtraTrack.fresh], by simp [w, ExtraTrack.fresh]⟩
    · simp only [tracks, ite_eq_right lt.ne]
      exact (r.reads f lt).keep (l := []) (by simp [ms]) h.same
  · intro j hj
    rw [ms] at hj
    obtain ⟨f, hf, k, hk, eq⟩ := r.cover j hj
    refine ⟨f, by omega, k, ?_⟩
    simp only [tracks, ite_eq_right hf.ne]
    exact ⟨hk, eq⟩
  intro i hi
  rw [h.after] at hi
  rcases h.valid.source hi with add | ⟨live, one, two⟩
  · have out := (Birth.read ⟨hp, i, add⟩ read).2.2 i add
    have label : tag z.log i = x.size := by
      rw [h.log, tag_append, ite_eq_left add.1, ite_eq_left hp]
      rfl
    simp only [label, tracks, ite_true, w, ExtraTrack.fresh, h.after,
      next, splice, ite_eq_left add.1, out, and_self]
  obtain ⟨old, label, eq⟩ := h.kept live one two
  have lt : tag x.log i < x.size := (h.rays.read i old).choose
  simp only [label, tracks, ite_eq_right lt.ne, eq]
  exact r.current i old

/-- The incoming residual's tag selects the sole path that is extended.
Its old right endpoint is the left state of the physical participant. -/
private theorem crossing (h : ExtraEdit A x z e) (r : ExtraTraces A x e.before)
    (hp : e.physical = false) : Nonempty (ExtraTraces A z (e.after A)) := by
  have ps : steps z = steps x := by simp [steps, h.log, List.filter_append, hp]
  have ms : mixed z = mixed x ++ [e] := by simp [mixed, h.log, List.filter_append, hp]
  have size : z.size = x.size := congrArg List.length ps
  obtain ⟨y, jump, wave, _, packet, out⟩ := h.valid.extra hp
  have first : Residual e.before x.entries e.pair.1 :=
    ⟨h.valid.incoming.left, by rw [← h.before]; exact jump⟩
  let b := tag x.log e.pair.1
  have bound : b < x.size := (h.rays.read _ first).choose
  let w := r.tracks b
  let T := Mixed.point A.D (e.trace e.pair.1).left y
  let R := (e.trace e.pair.2).right
  have left : w.trace.left w.trace.last = (e.trace e.pair.1).left := by
    rw [h.before]
    exact (r.current _ first).1
  have right : w.trace.right w.trace.last = (e.trace e.pair.1).right := by
    rw [h.before]
    exact (r.current _ first).2
  have hR : R ∈ closedBall base A.B.d := h.inside.mixed e (by simp [ms])
  have hT : T ∈ closedBall base A.B.d := out.transmission.inside
  have hin : MixedFront.Physical m y.1 y.2 (w.trace.right w.trace.last) R := by
    rw [right, h.link]
    exact out.transmission.incoming
  have hout : MixedFront.Physical m y.1 y.2 (w.trace.left w.trace.last) T := by
    rw [left]
    exact out.transmission.outgoing
  have hit : ExtraTrack.Hit e y (w.trace.left w.trace.last) (w.trace.right w.trace.last) T R := by
    refine ⟨wave, ?_, ?_⟩
    · rw [left, right, ← jump]
    · rw [packet, Mixed.output, Mixed.residual]
  let step := w.push (mixed x).length y hT hR hin hout
  let tracks := fun f => if f = b then step else r.tracks f
  refine ⟨⟨tracks, ?_, ?_, ?_, ?_⟩⟩
  · intro f hf a read
    simp only [Memory.atStep, List.get_eq_getElem, ps] at read
    rw [size] at hf
    have start := r.start f hf a read
    by_cases eq : f = b
    · subst f
      simpa [tracks, step, ExtraTrack.push, w] using start
    simp only [tracks, ite_eq_right eq]
    exact start
  · intro f hf
    rw [size] at hf
    by_cases eq : f = b
    · subst f
      simp only [tracks, ite_true]
      exact (r.reads b bound).push ms h.same h.last hT hR hin hout hit
    simp only [tracks, ite_eq_right eq]
    exact (r.reads f hf).keep ms h.same
  · intro j hj
    rw [ms, List.length_append, List.length_singleton] at hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | lt
    · refine ⟨b, by rwa [size], w.trace.last, ?_⟩
      simp [tracks, step, ExtraTrack.push]
    obtain ⟨f, hf, k, hk, eq⟩ := r.cover j lt
    refine ⟨f, by rwa [size], k, ?_⟩
    by_cases same : f = b
    · subst f
      change k < w.trace.last at hk
      change w.index k = j at eq
      simp only [tracks, ite_true, step, ExtraTrack.push, ite_eq_left hk]
      exact ⟨Nat.lt_succ_of_lt hk, eq⟩
    simp only [tracks, ite_eq_right same]
    exact ⟨hk, eq⟩
  intro i hi
  rw [h.after] at hi
  rcases h.valid.source hi with add | ⟨live, one, two⟩
  · have label : tag z.log i = b := by
      rw [h.log, tag_append, ite_eq_left add.1, hp]
      rfl
    have outEq : z.entries i = ⟨T, R, none⟩ := by
      rw [h.after, next, splice, ite_eq_left add.1, (h.valid.mixed_emit hp).mp add]
      exact hit.after
    simp [label, tracks, step, ExtraTrack.push, outEq]
  obtain ⟨old, label, eq⟩ := h.kept live one two
  have apart : tag x.log i ≠ b := fun same => one (h.rays.injective old first same)
  simp only [label, tracks, ite_eq_right apart, eq]
  exact r.current i old

end ExtraEdit

/-- A flight preserves the complete family. A physical edit creates a new
path, possibly of zero size. A mixed edit appends one visit to one path. -/
theorem Clock.prefix_traces (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (inside : ExtraInside A x) : Nonempty (ExtraTraces A x F) := by
  induction p with
  | start =>
    have small := mem_closedBall_self (x := base) A.B.pos.le
    change Nonempty (ExtraTraces A ⟨A.entries, []⟩ A.scene)
    refine ⟨⟨fun _ => ExtraTrack.fresh (A := A) small small, ?_, ?_, ?_, ?_⟩⟩
    · simp [Memory.size, steps]
    · simp [Memory.size, steps]
    · simp [mixed]
    exact fun i hi => (init i hi.1 hi.2).elim
  | fly _ _ _ _ ih =>
    obtain ⟨r⟩ := ih inside
    exact ⟨⟨r.tracks, r.start, r.reads, r.cover, r.current⟩⟩
  | @replace n t x z F H s pair prev hp rule loc ih =>
    have hist := prefix_history (prev.replace hp rule loc)
    obtain ⟨g, names, sol, rfl, rfl⟩ := rule
    let e : Ticket := ⟨t, F, pair, x.entries, g, names⟩
    let y := x.append t F pair g names
    have log : y.log = x.log ++ [e] := rfl
    obtain ⟨r⟩ := ih (inside.prev log)
    obtain ⟨_, row⟩ := (invariant prev).2.2
    have edit : ExtraEdit A x y e :=
      ⟨hist.valid e (List.mem_append_right _ List.mem_cons_self), rfl, rfl, log,
       row.cyclic.middle prev.pending hp, prefix_rays prev init,
       same_tag (prefix_history prev) hist log,
       by rw [mixedTag, prior_eq hist (l := x.log) (r := []) log], inside⟩
    cases kind : e.physical with
    | false => exact edit.crossing r kind
    | true => exact edit.binary r kind

/-- Read the tracks using just the endpoint checks on this prefix's tape. -/
def Clock.extraTraces (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (physical : ∀ i, ∀ hi : i < x.size,
      ((tape p).meeting i hi).point A.θ ∈ closedBall base A.B.d ∧
      ((tape p).meeting i hi).right ∈ closedBall base A.B.d)
    (extra : ∀ e ∈ mixed x, (e.trace e.pair.2).right ∈ closedBall base A.B.d) :
    ExtraTraces A x F :=
  Classical.choice (prefix_traces p init (.of_tape (tape p) physical extra))

end Cycle
end PeriodicEuler
end
end
