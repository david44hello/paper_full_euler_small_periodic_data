-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleExtra
public import PeriodicEuler.CycleExtrema

@[expose] public section
noncomputable section
open Metric
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Ticket

set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {A : Clock m}
    {F H : Scene ℕ} {x y : Memory} {e : Ticket} {n i j k f : ℕ} {t R D : ℝ}
    {s q : Pending} {book : Memory → Finiteness.Book}

namespace Clock

/-- The right input of an earlier solver belongs to the live row immediately
before its ticket. The running radius also covers that entire earlier row. -/
theorem ticket_right (p : A.tracker.Prefix 1 n t x F s) (he : e ∈ x.log) :
    (e.trace e.pair.2).right ∈ closedBall base (A.radius x) := by
  obtain ⟨l, r, split⟩ := List.append_of_mem he
  obtain ⟨_, _, prev, hp⟩ := prefix_at_ticket p split
  have sub : A.radius ⟨e.trace, l⟩ ≤ A.radius x := by
    apply radius_mono
    rw [split]
    exact List.subset_append_left _ _
  exact closedBall_subset_closedBall sub
    (inside_radius prev _ (prev.pending.incoming _ hp).right).2

/-- Both states at a physical birth are controlled even if the solver
emits no extra label. In that case the two states are equal. -/
theorem extraInside (p : A.tracker.Prefix 1 n t x F s)
    (small : A.radius x ≤ R) (domain : R ≤ Mixed.radius A.D A.B) : ExtraInside A x := by
  have sub : closedBall base (A.radius x) ⊆ closedBall base A.B.d :=
    (closedBall_subset_closedBall (small.trans (domain.trans (min_le_right _ _)))).trans
      A.B.subset
  refine ⟨?_, fun _ he => sub (ticket_right p (List.mem_filter.mp he).1)⟩
  intro e he a read
  have mem := (List.mem_filter.mp he).1
  have right := sub (ticket_right p mem)
  rw [read.right] at right
  refine ⟨?_, right⟩
  by_cases eq : a.point A.θ = a.right
  · exact eq.symm ▸ right
  have hit : (⟨a.point A.θ, a.right, none⟩ : Entry) ∈ Physical.extras e.packet e.names := by
    rw [read.result.roster.extra, Physical.residual, ite_eq_right eq]
    exact List.mem_singleton_self _
  obtain ⟨i, hi, out⟩ := List.mem_map.mp (List.mem_filter.mp hit).1
  have states := (radius_le.mp (le_refl (A.radius x))).2 e mem i hi
  rw [out] at states
  exact sub states.1

theorem extraInside_safe (p : A.tracker.Prefix 1 n t x F s)
    (safe : (A.extrema book).Safe R A.ε x) (domain : R ≤ Mixed.radius A.D A.B) :
    ExtraInside A x :=
  extraInside p safe.1 domain

end Clock

namespace Ticket

/-- All mixed tickets charged to the same physical ticket, in log order. -/
def visits (x : Memory) (f : ℕ) : List Ticket :=
  (mixed x).filter fun e => decide (mixedTag x e = f)

private theorem visits_append (old : History A t x F s) (new : History A t y H q)
    (log : y.log = x.log ++ [e]) (f : ℕ) :
    visits y f = visits x f ++
      (if e.physical then [] else if mixedTag y e = f then [e] else []) := by
  have keep : (mixed x).filter (fun a => decide (mixedTag y a = f)) = visits x f := by
    apply List.filter_congr
    intro a ha
    obtain ⟨l, split⟩ := split_prior old ha
    have eq : y.log = prior x a ++ a :: (l ++ [e]) := by
      rw [log, split, List.append_assoc, List.cons_append]
    have same : mixedTag y a = mixedTag x a := by rw [mixedTag, prior_eq new eq]; rfl
    rw [same]
  have ms : mixed y = mixed x ++ (if e.physical then [] else [e]) := by
    cases hp : e.physical <;> simp [mixed, log, List.filter_append, hp]
  rw [visits, ms, List.filter_append, keep]
  cases hp : e.physical <;> simp [List.filter_cons]

/-- A physical slot is present even for an exact solve, where its
starting size is zero. -/
def initialError (x : Memory) (f : ℕ) : ℝ :=
  if h : f < x.size then
    Physical.extraStrength (x.atStep f h).packet (x.atStep f h).names
  else 0

/-- Each mixed ticket supplies the size after that crossing and the signed
physical strength for its growth factor. Unused entries are padded by zero. -/
def errorPath (K start : ℝ) (l : List Ticket) : Finiteness.Path where
  last := l.length
  size
    | 0 => start
    | k+1 => if h : k < l.length then
        (l[k].packet (Mixed.first l[k].before + 1)).strength else 0
  factor k := if h : k < l.length then K * |(l[k].trace l[k].pair.2).strength| else 0

end Ticket

/-- A total book field computed solely from the tickets and the fixed
mixed coefficient. It is defined also on the first uncontrolled prefix. -/
def Clock.err (A : Clock m) (x : Memory) (f : ℕ) : Finiteness.Path :=
  errorPath A.B.K (initialError x f) (visits x f)

namespace ExtraTraces

variable (r : ExtraTraces A x F)

/-- Coverage and strict chronology identify a track's visits with the
filtered log, including crossings in a simultaneous group. -/
theorem visits_eq (p : A.tracker.Prefix 1 n t x F s) (hf : f < x.size) :
    visits x f = List.ofFn (fun k : Fin (r.trace f).last =>
      (mixed x)[r.index f k]'(r.valid hf k k.isLt)) := by
  classical
  have nd : (mixed x).Nodup :=
    ((Clock.prefix_history p).order.filter _).imp fun h eq => h.2 (congrArg Ticket.point eq)
  let lt := fun a b : Ticket => (mixed x).idxOf a < (mixed x).idxOf b
  have ord : (mixed x).Pairwise lt := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    simp only [lt, nd.idxOf_getElem, hij]
  let l := List.ofFn fun k : Fin (r.trace f).last =>
    (mixed x)[r.index f k]'(r.valid hf k k.isLt)
  have strict : l.Pairwise lt := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    have hj' : j < (r.trace f).last := by simpa [l] using hj
    simp only [l, List.getElem_ofFn, lt, nd.idxOf_getElem]
    exact (r.reads f hf).ordered i j hij hj'
  have unique : l.Nodup := strict.imp fun h eq => (ne_of_lt h) (congrArg (fun a => (mixed x).idxOf a) eq)
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h g => (lt_asymm h g).elim)
    (ord.filter _) strict ((List.perm_ext_iff_of_nodup (nd.filter _) unique).mpr ?_)
  intro a
  rw [List.mem_filter, decide_eq_true_eq, List.mem_ofFn]
  constructor
  · rintro ⟨mem, tag⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨k, ⟨hk, eq⟩, _⟩ := r.unique_visit hj
    simp only [tag] at hk eq
    exact ⟨⟨k,hk⟩, nd.getElem_inj_iff.mpr eq⟩
  rintro ⟨k, rfl⟩
  exact ⟨List.getElem_mem _, r.birth hf k k.isLt⟩

end ExtraTraces

/-- Only in-range values are prescribed by an extra track. Beyond the
last recorded pair, use equal states and a wave of strength zero. -/
def ExtraTrack.pad (w : ExtraTrack A) : ExtraTrack A where
  trace := {
    last := w.trace.last
    left := w.trace.left
    right := fun k => if k ≤ w.trace.last then w.trace.right k else w.trace.left k
    wave := fun k => if k < w.trace.last then w.trace.wave k else (.contact, 0)
    inside := by
      intro k hk
      simpa only [ite_eq_left hk] using w.trace.inside k hk
    incoming := by
      intro k hk
      simpa only [ite_eq_left hk, ite_eq_left hk.le, ite_eq_left (Nat.succ_le_of_lt hk)]
        using w.trace.incoming k hk
    outgoing := by
      intro k hk
      simpa only [ite_eq_left hk] using w.trace.outgoing k hk }
  index := w.index

namespace ExtraTraces
variable (r : ExtraTraces A x F)

/-- Normalize the free tails of the total functions without changing
any visited state, crossing, or index. -/
def pad : ExtraTraces A x F where
  tracks f := (r.tracks f).pad
  start := by
    intro f hf a read
    simpa only [ExtraTrack.pad, ite_eq_left (Nat.zero_le _)] using r.start f hf a read
  reads := by
    intro f hf
    have old := r.reads f hf
    refine ⟨old.valid, old.birth, ?_, old.ordered⟩
    intro k hk
    change k < (r.tracks f).trace.last at hk
    simpa only [ExtraTrack.pad, ite_eq_left hk, ite_eq_left hk.le,
      ite_eq_left (Nat.succ_le_of_lt hk)] using old.hit k hk
  cover := r.cover
  current := by
    intro i hi
    simpa only [ExtraTrack.pad, ite_eq_left le_rfl] using r.current i hi

/-- Equality as total paths, including both function fields. -/
theorem err_eq (p : A.tracker.Prefix 1 n t x F s) (hf : f < x.size) :
    A.err x f = r.pad.error f := by
  have start : initialError x f = dist ((r.trace f).left 0) ((r.trace f).right 0) := by
    rw [initialError, dite_eq_left hf, r.left p f hf, r.right p f hf]
    exact ((Clock.tape p).pair hf).result.roster.extra_eq
  rw [Clock.err, r.visits_eq p hf]
  unfold errorPath error trace pad ExtraTrack.pad MixedFront.Track.path
  simp only [List.length_ofFn, Finiteness.Path.mk.injEq]
  refine ⟨trivial, funext ?_, funext ?_⟩
  · rintro (_|k)
    · simpa [trace] using start
    by_cases hk : k < (r.tracks f).trace.last
    · have hit := ((r.reads f hf).hit k hk).after
      simp only [dite_eq_left hk, List.getElem_ofFn, index, hit, Entry.strength,
        ite_eq_left (Nat.succ_le_of_lt hk)]
    simp only [dite_eq_right hk, ite_eq_right (show ¬ k+1 ≤ (r.tracks f).trace.last from hk),
      dist_self]
  intro k
  by_cases hk : k < (r.tracks f).trace.last
  · simp only [dite_eq_left hk, List.getElem_ofFn, Entry.strength, r.wave hf k hk,
      ite_eq_left hk, trace]
  simp only [dite_eq_right hk, ite_eq_right hk, abs_zero, mul_zero]

end ExtraTraces

/-- A trace witness whose path field is the same function used in the book. -/
theorem Clock.prefix_errors (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (inside : ExtraInside A x) :
    ∃ r : ExtraTraces A x F, ∀ f < x.size, A.err x f = r.error f := by
  obtain ⟨r⟩ := prefix_traces p init inside
  exact ⟨r.pad, fun _ hf => r.err_eq p hf⟩

namespace Clock

theorem safe_errors (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual)
    (safe : (A.extrema book).Safe R A.ε x) (domain : R ≤ Mixed.radius A.D A.B) :
    ∃ r : ExtraTraces A x F, ∀ f < x.size, A.err x f = r.error f :=
  prefix_errors p init (extraInside_safe p safe domain)

/-- The local product only needs the event of the new diagram. Neither
the order of generation tags nor a bound on the new book is needed. -/
theorem book_product {h : BornTags.History} {z : BornTags.Extras}
    {a : FirstStep.Pair A.D A.ε} (event : h.d.event i = a.choose A.θ) :
    ((h.book n z).event i).product = a.product := by
  have solver := (A.D.p.resolve a.initial.left a.initial.middle a.initial.right
    (a.reads A.θ)).solver A.D.p.scale le_rfl
  change ((h.tags i).pair (h.gen i) (h.d.event i)).product = _
  rw [event, LocalGeneration.Tags.product _ _ (((a.binary A.θ).live solver).pattern solver),
    a.threshold]

private theorem initial_keep {l : List Ticket} (ps : steps y = steps x ++ l)
    (hf : f < x.size) : initialError y f = initialError x f := by
  have hy : f < y.size := by
    rw [Memory.size, ps, List.length_append]
    exact hf.trans_le (Nat.le_add_right _ _)
  simp only [initialError, dite_eq_left hf, dite_eq_left hy, Memory.atStep,
    List.get_eq_getElem, ps, List.getElem_append_left hf]

private theorem errorPath_keep (K start : ℝ) (l : List Ticket) (e : Ticket) :
    ∀ k ≤ l.length, (errorPath K start (l ++ [e])).size k = (errorPath K start l).size k := by
  rintro (_|k) hk
  · rfl
  have lt : k < l.length := hk
  have lt' : k < (l ++ [e]).length := by simp; omega
  simp only [errorPath, dite_eq_left lt, dite_eq_left lt', List.getElem_append_left lt]

private theorem visits_next (p : A.tracker.Prefix 1 n t x F s) (init : A.NoResidual) :
    visits x x.size = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨mem, eq⟩ := List.mem_filter.mp ha
  exact (mixed_origin p init mem).bound.ne (of_decide_eq_true eq)

/-- A mixed edit introduces just one new right input. The other new
state is already certified by the transmission in the solver. -/
private theorem inside_mixed (old : ExtraInside A x) (log : y.log = x.log ++ [e])
    (hp : e.physical = false) (right : (e.trace e.pair.2).right ∈ closedBall base A.B.d) :
    ExtraInside A y := by
  have ps : steps y = steps x := by simp [steps, log, List.filter_append, hp]
  have ms : mixed y = mixed x ++ [e] := by simp [mixed, log, List.filter_append, hp]
  constructor
  · rw [ps]
    exact old.physical
  rw [ms, List.forall_mem_append, List.forall_mem_singleton]
  exact ⟨old.mixed, right⟩

/-- The book transition uses only the source radius. At a physical edit
the new packet supplies the birth size directly, without constructing a
track for the new pair. At a mixed edit the source bounds suffice to read
the extended track. -/
theorem edit_of_err {b c : Finiteness.Book} (step : PrefixBook.Replaces A.tracker n x y)
    (init : A.NoResidual) (small : A.radius x ≤ Mixed.radius A.D A.B)
    (coeff : A.D.u.K ≤ D) (before : b.n = x.size) (after : c.n = y.size)
    (old : ∀ i < x.size, b.error i = A.err x i)
    (new : ∀ i < y.size, c.error i = A.err y i)
    (product : ∀ h : x.size < y.size, ∀ a, PairRead A (y.atStep x.size h) a →
      (c.event x.size).product = a.product) :
    PathLedger.Edit A.D.p b c D A.ε A.θ := by
  obtain ⟨t, F, s, pair, H, prev, hp, rule, loc⟩ := step
  have next := prev.replace hp rule loc
  obtain ⟨g, names, _, eq, _⟩ := rule
  let e : Ticket := ⟨t, F, pair, x.entries, g, names⟩
  have log : y.log = x.log ++ [e] := by rw [eq]; rfl
  have append := visits_append (prefix_history prev) (prefix_history next) log
  have keep {l : List Ticket} (ps : steps y = steps x ++ l) (i : ℕ) (hi : i < b.n)
      (same : visits y i = visits x i) : c.error i = b.error i := by
    rw [before] at hi
    have hy : i < y.size := by
      rw [Memory.size, ps, List.length_append]
      exact hi.trans_le (Nat.le_add_right _ _)
    rw [new i hy, old i hi, err, err, same, initial_keep ps hi]
  cases kind : e.physical with
  | true =>
    have ps : steps y = steps x ++ [e] := by simp [steps, log, List.filter_append, kind]
    have size : y.size = x.size + 1 := by simp [Memory.size, ps]
    have hf : x.size < y.size := size.symm ▸ Nat.lt_succ_self _
    have same (i : ℕ) : visits y i = visits x i := by simp [append, kind]
    have read := (tape next).pair hf
    refine .physical ((tape next).meeting x.size hf) coeff (fun i hi => keep ps i hi (same i))
      (by rw [before, after, size]) ?_ ?_ ?_
    · rw [before]
      exact product hf _ read
    · rw [before, new _ hf, err, same, visits_next prev init]
      rfl
    rw [before, new _ hf]
    change initialError y x.size = _
    rw [initialError, dite_eq_left hf]
    exact read.result.roster.extra_eq
  | false =>
    have ps : steps y = steps x ++ [] := by simp [steps, log, List.filter_append, kind]
    have size : y.size = x.size := by simp [Memory.size, ps]
    let f := mixedTag y e
    have hy : f < y.size :=
      (mixed_origin next init (e := e) (by simp [mixed, log, kind])).bound
    have hx : f < x.size := hy.trans_eq size
    have right : (e.trace e.pair.2).right ∈ closedBall base A.B.d :=
      A.B.subset (closedBall_subset_closedBall (small.trans (min_le_right _ _))
        (inside_radius prev _ (prev.pending.incoming _ hp).right).2)
    obtain ⟨r, paths⟩ := prefix_errors next init
      (inside_mixed (extraInside prev small le_rfl) log kind right)
    have path : c.error f = (r.trace f).path := (new f hy).trans (paths f hy)
    have update : visits y f = visits x f ++ [e] := by simp [append, kind, f]
    refine .mixed (f := f) (r.trace f) (by rw [before, after, size])
      (hx.trans_eq before.symm) ?_ path ?_ ?_
    · intro i hi ne
      apply keep ps i hi
      have different : mixedTag y e ≠ i := ne.symm
      simp [append, kind, different]
    · change (r.trace f).path.last = _
      rw [← path, new f hy, old f hx, err, err, update]
      simp [errorPath]
    rw [← path, new f hy, old f hx, err, err, update, initial_keep ps hx]
    exact errorPath_keep _ _ _ _

/-- The error component of `PathLedger.Script.step` for a fixed book
function. Only the new physical event needs a product identification. -/
theorem edit_step (init : A.NoResidual) (domain : R ≤ Mixed.radius A.D A.B)
    (coeff : A.D.u.K ≤ D)
    (count : ∀ z, (book z).n = z.size)
    (paths : ∀ z, ∀ i < z.size, (book z).error i = A.err z i)
    (step : PrefixBook.Replaces A.tracker n x y) (safe : (A.extrema book).Safe R A.ε x)
    (product : ∀ h : x.size < y.size, ∀ a, PairRead A (y.atStep x.size h) a →
      ((book y).event x.size).product = a.product) :
    PathLedger.Edit A.D.p (book x) (book y) D A.ε A.θ :=
  edit_of_err step init (safe.1.trans domain) coeff (count x) (count y)
    (paths x) (paths y) product

end Clock

end Cycle
end PeriodicEuler
end
end
