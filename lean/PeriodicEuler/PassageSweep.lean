-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageWindow
public import PeriodicEuler.LocalAtoms
public import PeriodicEuler.FlightIndex
public import PeriodicEuler.WindowSelect

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Classical Topology
namespace PeriodicEuler
namespace PassageWindow
open PrefixLink.CrossingGeometry Family Diagram Crossings
open PassageCap

def family (w : Bool) : Family := if w then fast else slow

/-- One speed floor for the whole sequence of approximations. The
last flight starts from the last stage, even if its duration is zero.
The two signed rows are read from these very flights. -/
structure Flights (d : Diagram) (n : ℕ) (s v C : ℝ) (p : ℝ → RunInput.Row) : Prop where
  terminal : ∀ w, Same (d.stage n (family w)) (d.start n (family w))
  right : ∀ i ≤ n, 0 < span d n i → ∀ f ∈ d.paths i fast, Moves v C (span d n i) f
  left : ∀ i ≤ n, 0 < span d n i → ∀ f ∈ d.paths i slow, Moves (-C) (-v) (span d n i) f
  read : ∀ i ≤ n, ∀ u ∈ Ioo 0 (span d n i), ∀ w,
    Same ((p (s+d.time i+u)).signedFronts w) ((d.paths i (family w)).map (snapshot u))

variable {d : Diagram} {i j n : ℕ} {s v C a u T : ℝ} {p : ℝ → RunInput.Row}
  {q : Test} {w : Bool}

theorem Flights.travel (h : Flights d n s v C p) (hv : 0 < v) : Travel d n C := by
  refine ⟨?_,fun i hi hu => ⟨v,hv,h.right i hi hu,h.left i hi hu⟩⟩
  rintro _ _ (rfl|rfl)
  · exact h.terminal true
  exact h.terminal false

theorem Flights.relative (h : Flights d n s v C p) (hv : v = q.v)
    (lay : d.Layout n) (hi : i ≤ n) {f : Track} (hf : f ∈ d.paths i (family w)) :
    (hits (span d n i) q.m f).Finite ∧
      Relative q.v C (span d n i) (fun z => q.side w z f) := by
  subst v
  refine ⟨(h.travel q.speed).finite lay hi q.m (List.mem_append.mpr ?_),?_⟩
  · cases w
    · exact .inr hf
    exact .inl hf
  rcases (clock lay hi).2.1.eq_or_lt with he|ht
  · rw [← he]
    exact ⟨by rw [Icc_self]; apply continuousOn_singleton,
      fun _ _ ha hb hc => ((ha.trans_lt hb).not_ge hc).elim⟩
  have stop : Moves 0 0 (span d n i) (post q.m) := Moves.stationary fun _ _ => rfl
  cases w
  · exact stop.relative (h.left i hi ht f hf) (by simp) (by simp)
  exact (h.right i hi ht f hf).relative stop (by simp) (by simp)

namespace Test

def score (q : Test) (w : Bool) (a : ℝ) (l : List Front) :=
  (l.map fun g => q.sign w a g.x * |g.σ|).sum

def seen (q : Test) (z : ℝ) (l : List Front) := (l.map (q.observed z)).sum

theorem score_same (q : Test) (w : Bool) (a : ℝ) {l r : List Front} (h : Same l r) :
    q.score w a l = q.score w a r := by
  have eq (fs : List Front) : q.score w a (fs.map Front.rep) = q.score w a fs := by
    simp only [score,List.map_map,Function.comp_def,Front.rep,sign_rep]
  rw [← eq l,← eq r]
  exact (List.Perm.map _ h).sum_eq

theorem seen_same (q : Test) (z : ℝ) {l r : List Front} (h : Same l r) :
    q.seen z l = q.seen z r := by
  have rep (x : ℝ) : ((Int.fract x : ℝ) : Circle) = (x : Circle) := by
    apply QuotientAddGroup.eq.mpr
    apply AddSubgroup.mem_zmultiples_iff.mpr
    refine ⟨⌊x⌋,?_⟩
    simp only [Int.fract,zsmul_eq_mul,mul_one]
    ring
  have eq (fs : List Front) : q.seen z (fs.map Front.rep) = q.seen z fs := by
    unfold seen
    rw [List.map_map]
    have eq : q.observed z ∘ Front.rep = q.observed z := by
      funext g
      simp only [Function.comp_apply,observed,Front.rep,rep]
    rw [eq]
  rw [← eq l,← eq r]
  exact (List.Perm.map _ h).sum_eq

theorem packet_score (q : Test) (w : Bool) (a x : ℝ) (l : List ℝ) (rest : List Front) :
    q.score w a (packet x l ++ rest) = q.sign w a x * strength l + q.score w a rest := by
  simp only [score,List.map_append,List.sum_append,packet,List.map_map,Function.comp_def,
    strength,List.sum_map_mul_left]

theorem edit (q : Test) (w : Bool) (a x : ℝ) (e : Change) :
    q.score w a (e.before x) ≤ q.score w a (e.after x) +
      (if a ∈ q.window then difference e else 0) := by
  rw [Change.before,Change.after,packet_score,packet_score,← sub_le_iff_le_add',
    add_sub_add_right_eq_sub,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_sub_comm]
  refine (mul_le_mul_of_nonneg_right (q.sign_bound w a x) (abs_nonneg _)).trans ?_
  simp only [difference,ite_mul,one_mul,zero_mul,le_refl]

def payList (q : Test) (a T : ℝ) (l : List Track) := (l.map (q.payment a T)).sum

theorem flight (q : Test) (w : Bool) {l : List Track} (ht : 0 ≤ T) (a : ℝ)
    (go : ∀ f ∈ l, (hits T q.m f).Finite ∧ Relative q.v C T (fun z => q.side w z f)) :
    q.score w a (l.map (snapshot 0)) ≤
      q.score w (a+T) (l.map (snapshot T)) + 2*q.payList a T l := by
  have step (f : Track) (hf : f ∈ l) := single (go f hf).1 (go f hf).2 ht a
  simpa only [score,List.map_map,Function.comp_def,snapshot,List.sum_map_add,
    List.sum_map_mul_left,List.sum_map_mul_right,payList] using List.sum_le_sum step

theorem flight_observed (q : Test) (w : Bool) {l : List Track} (hu : u ∈ Ioo 0 T)
    (time : q.t = a+u) (z : ℝ)
    (go : ∀ f ∈ l, (hits T q.m f).Finite ∧ Relative q.v C T (fun z => q.side w z f)) :
    q.score w a (l.map (snapshot 0)) + q.seen z (l.map (snapshot u)) ≤
      q.score w (a+T) (l.map (snapshot T)) + 2*q.payList a T l := by
  have step (f : Track) (hf : f ∈ l) :=
    single_observed (go f hf).1 (go f hf).2 hu time z
  simpa only [score,seen,List.map_map,Function.comp_def,snapshot,List.sum_map_add,
    List.sum_map_mul_left,List.sum_map_mul_right,payList] using List.sum_le_sum step


def stage (q : Test) (d : Diagram) (s : ℝ) (n : ℕ) (w : Bool) (i : ℕ) : ℝ :=
  if i ≤ n then q.score w (s+d.time i) (d.stage i (family w)) else 0

def paid (q : Test) (d : Diagram) (s : ℝ) (n : ℕ) (w : Bool) (i : ℕ) :=
  q.payList (s+d.time i) (span d n i) (d.paths i (family w))

def penalty (q : Test) (d : Diagram) (s : ℝ) (n : ℕ) (w : Bool) (i : ℕ) :=
  if i < n then
    if s+d.time (i+1) ∈ q.window then difference (d.change i (family w)) else 0
  else 0

theorem depart (lay : d.Layout n) (h : Flights d n s q.v C p) (hi : i ≤ n) (w : Bool) :
    q.stage d s n w i = q.score w (s+d.time i) (d.start i (family w)) := by
  rw [stage,ite_eq_left hi]
  apply score_same
  rcases hi.eq_or_lt with rfl|hlt
  · exact h.terminal w
  exact (lay.launch i hlt _).same

theorem arrive (lay : d.Layout n) (hi : i ≤ n)
    (endTime : q.t+q.B*q.ρ < s+1) (w : Bool) :
    q.score w (s+d.time i+span d n i) ((d.paths i (family w)).map (snapshot (span d n i))) ≤
      q.stage d s n w (i+1) + q.penalty d s n w i := by
  rcases hi.eq_or_lt with rfl|hlt
  · rw [span,ite_eq_left rfl,show s+d.time i+(1-d.time i) = s+1 by ring]
    simp [stage,penalty,score,fun x => q.sign_end w x endTime,Function.comp_def]
  have he : s + d.time i + span d n i = s + d.time (i+1) := by
    rw [span,ite_eq_right hlt.ne,dt]; ring
  rw [he,span,ite_eq_right hlt.ne,stage,ite_eq_left (show i+1 ≤ n from hlt),penalty,ite_eq_left hlt]
  change q.score w _ (d.finish i (family w)) ≤ _
  rw [score_same _ _ _ (d.before i (family w)),← score_same _ _ _ (lay.after hlt (family w))]
  exact q.edit _ _ _ _

theorem step (lay : d.Layout n) (h : Flights d n s q.v C p)
    (endTime : q.t+q.B*q.ρ < s+1) (w : Bool) (z : ℝ) (hi : i ≤ n)
    (hu : u ∈ Ioo 0 (span d n j)) (time : q.t = s+d.time j+u) :
    q.stage d s n w i - q.stage d s n w (i+1) +
      (if i = j then Limits.tv ((p q.t).lift z w) (Ioo (q.m-q.ρ) (q.m+q.ρ)) else 0) ≤
      2 * q.paid d s n w i + q.penalty d s n w i := by
  have done := arrive lay hi endTime w
  have go := fun f hf => h.relative (q := q) (w := w) rfl lay hi (f := f) hf
  rw [depart lay h hi w,paid,Diagram.start]
  by_cases same : i = j
  · subst j
    rw [ite_eq_left rfl]
    have atTime : Same ((p q.t).signedFronts w)
        ((d.paths i (family w)).map (snapshot u)) := by
      rw [time]; exact h.read i hi _ hu w
    have bound : Limits.tv ((p q.t).lift z w) (Ioo (q.m-q.ρ) (q.m+q.ρ)) ≤
        q.seen z ((d.paths i (family w)).map (snapshot u)) := by
      rw [← q.seen_same z atTime]
      refine ((p q.t).local_atoms w z (Ioo (q.m-q.ρ) (q.m+q.ρ)) measurableSet_Ioo).trans_eq ?_
      apply congrArg List.sum
      refine List.map_congr_left fun g _ => ?_
      unfold observed
      split_ifs <;> rfl
    linarith only [done,bound,q.flight_observed w hu time z go]
  rw [ite_eq_right same]
  linarith only [done,q.flight w (clock lay hi).2.1 (s+d.time i) go]

theorem sweep (lay : d.Layout n) (h : Flights d n s q.v C p)
    (startTime : s < q.t-q.B*q.ρ) (endTime : q.t+q.B*q.ρ < s+1)
    (w : Bool) (z : ℝ) (hj : j ≤ n)
    (hu : u ∈ Ioo 0 (span d n j)) (time : q.t = s+d.time j+u) :
    Limits.tv ((p q.t).lift z w) (Ioo (q.m-q.ρ) (q.m+q.ρ)) ≤
      2 * (∑ i ∈ Finset.range (n+1), q.paid d s n w i) +
      ∑ i ∈ Finset.range n, if s+d.time (i+1) ∈ q.window then difference (d.change i (family w)) else 0 := by
  have sum := Finset.sum_le_sum (s := Finset.range (n+1)) fun i hi =>
    step lay h endTime w z (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hu time
  have first : q.stage d s n w 0 = 0 := by
    simp [stage,lay.zero,score,fun x => q.sign_start w x startTime]
  have last : q.stage d s n w (n+1) = 0 := by simp [stage]
  rw [Finset.sum_add_distrib,Finset.sum_range_sub',first,last,sub_zero,zero_add,
    Finset.sum_ite_eq',ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_succ (q.penalty d s n w)] at sum
  have hh : q.penalty d s n w n = 0 := by simp [penalty]
  rw [hh,add_zero] at sum
  exact sum.trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun i hi =>
    ite_eq_left (Finset.mem_range.mp hi)))



/-- Each replacement enters just once, with the absolute change of the
total incoming and outgoing magnitudes in that family. Every visit to a
fixed cut counts at the strength on arrival. -/
theorem local_bound (lay : d.Layout n) (h : Flights d n s q.v C p)
    (startTime : s < q.t-q.B*q.ρ) (endTime : q.t+q.B*q.ρ < s+1)
    (avoid : q.t ∉ events d n s) (hB : 2 ≤ q.B) (z : ℝ) :
    Limits.V ((p q.t).lift z) (Ioo (q.m-q.ρ) (q.m+q.ρ)) ≤
      q.B * (((crossing d n s q.m).map Subtype.val : Measure ℝ).real q.window +
        ((changes d n s).map Subtype.val : Measure ℝ).real q.window) := by
  have hp := mul_nonneg (zero_le_one.trans q.scale) q.radius.le
  obtain ⟨j,hj,u,hu,time⟩ := flight_at lay (show q.t ∈ Ioo s (s+1) from
    ⟨by linarith,by linarith⟩) avoid
  have paired := add_le_add (sweep lay h startTime endTime true z hj hu time)
    (sweep lay h startTime endTime false z hj hu time)
  rw [add_add_add_comm,← mul_add,← Finset.sum_add_distrib,← Finset.sum_add_distrib] at paired
  have one : (∑ i ∈ Finset.range (n+1), (q.paid d s n true i + q.paid d s n false i)) =
      ((crossing d n s q.m).map Subtype.val : Measure ℝ).real q.window := by
    rw [crossing_apply (h.travel q.speed) lay s q.m (show MeasurableSet q.window from measurableSet_Icc)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.map_append,List.sum_append]
    rfl
  have two : (∑ i ∈ Finset.range n,
      ((if s+d.time (i+1) ∈ q.window then difference (d.change i (family true)) else 0) +
       (if s+d.time (i+1) ∈ q.window then difference (d.change i (family false)) else 0))) =
      ((changes d n s).map Subtype.val : Measure ℝ).real q.window := by
    rw [changes_apply lay s (show MeasurableSet q.window from measurableSet_Icc)]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp [charge,family]
  rw [one,two] at paired
  rw [mul_add q.B]
  exact paired.trans (add_le_add (mul_le_mul_of_nonneg_right hB measureReal_nonneg)
    (le_mul_of_one_le_left measureReal_nonneg q.scale))

end Test

/-- Select all fixed-cut estimates from the finite motions. No
assumption about the descendants of a front or a small-window
mass bound is needed. -/
theorem select {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {R : ℕ → OneStep.Run} {err : ℕ → ℝ} {D : ℕ → Diagram}
    {a k b l c δ L : ℝ} {row : ℕ → ℝ → RunInput.Row}
    (h : PrefixLink.Tracking R err a k b l c Ω δ L C)
    (ha : a ≤ b) (hk : k ≤ l) (hv : 0 < v)
    (runs : ∀ᶠ r in atTop, (D r).Execution (R r) Ω δ L C b l ∧
      Flights (D r) (R r).last s v C (row r))
    (f : ℕ → Limits.Frozen) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ t : ℝ, t ∈ Icc s (s+1) →
      ∀ z ∈ Ioo (0:ℝ) 1, ∀ j, ∀ m ∈ ((f j).clamp z).cuts,
        Limits.TrackingAt (fun n => (row (σ n) t).lift z) t m := by
  let B := max 2 v⁻¹
  have hB : 2 ≤ B := le_max_left _ _
  have htB : 0 < B := by linarith
  have room : 1 ≤ v*B := (mul_inv_cancel₀ hv.ne').ge.trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hv.le)
  apply window_select (D := D) h ha hk (runs.mono fun _ g => ⟨g.1,g.2.travel hv⟩) htB f
  intro t ht avoid z m
  have van : Tendsto (fun ρ : ℝ => B*ρ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_mul B
  filter_upwards [self_mem_nhdsWithin,van.eventually_lt_const (sub_pos.mpr ht.1),
    van.eventually_lt_const (sub_pos.mpr ht.2)] with ρ hρ hl hr
  let q : Test := ⟨t,m,ρ,v,B,hv,hρ,by linarith,room⟩
  filter_upwards [runs] with r gr
  exact Test.local_bound (q := q) gr.1.layout gr.2
    (by change s < t-B*ρ; linarith only [hl])
    (by change t+B*ρ < s+1; linarith only [hr]) (avoid r) hB z

end PassageWindow
end PeriodicEuler
end
end
