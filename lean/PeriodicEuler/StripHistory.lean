-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.AssignedStrips
public import PeriodicEuler.Interaction
public import PeriodicEuler.Finiteness
public import PeriodicEuler.ShortLink

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace PeriodicEuler
namespace StripHistory

open EntropyStep (Jump Factors)
open AssignedStrips (Segment Event Estimates Joins)

set_option autoImplicit false

/-! Lemma 4.8, at a time away from interactions. One chronological list
updates the stationary contacts and supplies both lists of strip items.
Only the two endpoint traces of entropy are needed. -/

variable {J ε W : ℝ} {k : Factors} {D E : AssignedStrips.Run}
  {σ : Segment D → ℝ} {τ : Segment E → ℝ}

/-- The signed coefficient may depend on the state and the family. -/
def Shock (J x d : ℝ) : Prop :=
  ∃ a : ℝ, |a| ≤ J ∧ d = Interaction.shock x ^ 3 * a

theorem Shock.of_cubic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {δ L x : ℝ} {U : X} (g : Interaction.Cubic Ω δ L)
    (hx : |x| ≤ δ) (hu : U ∈ Ω) (hL : L ≤ J) : Shock J x (g.jump x U) :=
  ⟨g.factor (Interaction.shock x, U), (g.bound _
    ⟨⟨(Interaction.shock_bounds x).1, (Interaction.shock_bounds x).2.trans hx⟩, hu⟩).trans hL, rfl⟩

/-- A slice carrying the cubic estimate on negative strengths already
provides the required coefficient, without recording its state chart. -/
theorem Shock.of_bound {x d : ℝ} (hx : x < 0) (hd : |d| ≤ J * |x| ^ 3) : Shock J x d := by
  have hp : 0 < |x| ^ 3 := pow_pos (abs_pos.mpr hx.ne) _
  refine ⟨d / |x| ^ 3, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr hd
  · rw [Interaction.shock, max_eq_left (neg_nonneg.mpr hx.le), ← abs_of_neg hx,
      mul_div_cancel₀ _ hp.ne']

theorem Shock.bound {x d : ℝ} (h : Shock J x d) : |d| ≤ J * |x| ^ 3 := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨hn, hl⟩ := Interaction.shock_bounds x
  rw [abs_mul, abs_pow, abs_of_nonneg hn, mul_comm]
  exact mul_le_mul ha (pow_le_pow_left₀ hn hl _) (pow_nonneg hn _) ((abs_nonneg a).trans ha)

/-- Identify the incoming slots of the binary solver with the actual
incident segments. Either sound can occupy the first slot in a crossing. -/
def Matches (u : UnitInteractions.Event) : EntropyStep.Interaction → Prop
  | .contact a b => u.k = a ∧ u.x = b ∧ u.y = 0 ∧ u.z = 0
  | .opposite a b => u.k = 0 ∧ u.y = 0 ∧
      ((u.x = a ∧ u.z = b) ∨ (u.x = b ∧ u.z = a))
  | .same a b => u.k = 0 ∧ u.z = 0 ∧ u.x = a ∧ u.y = b

private def cost (u : UnitInteractions.Event) :=
  EntropyStep.crossing u.k u.x + |u.x * u.z| * (u.x ^ 2 + u.z ^ 2) + Merges.cost u.x u.y

private theorem Matches.cost_eq {u : UnitInteractions.Event} {e : EntropyStep.Interaction}
    (h : Matches u e) : cost u = e.cost := by
  cases e with
  | contact a b =>
    obtain ⟨hk, hx, hy, hz⟩ := h
    simp [cost, EntropyStep.Interaction.cost, Merges.cost, hk, hx, hy, hz]
  | opposite a b =>
    obtain ⟨hk, hy, ⟨hx, hz⟩ | ⟨hx, hz⟩⟩ := h <;>
      simp [cost, EntropyStep.Interaction.cost, EntropyStep.crossing, Merges.cost,
        hk, hx, hy, hz, mul_comm, add_comm]
  | same a b =>
    obtain ⟨hk, hz, hx, hy⟩ := h
    simp [cost, EntropyStep.Interaction.cost, EntropyStep.crossing, hk, hx, hy, hz]

/-- Keep the separate cubic and quartic estimates of the solver. In
particular the change of an existing contact costs |k| times a cube. -/
theorem contact_change {u : UnitInteractions.Event} {e : EntropyStep.Interaction}
    (sol : UnitInteractions.Event.Solver J u) (h : Matches u e) :
    |u.l - u.k| ≤ J * e.cost := by
  rw [← h.cost_eq]
  cases sol with
  | contact hy hz _ hk =>
    simpa [cost, EntropyStep.crossing, Merges.cost, hy, hz, mul_assoc] using hk
  | different hy hk hs =>
    have hl := (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hs
    simpa [cost, EntropyStep.crossing, Merges.cost, hy, hk, mul_assoc] using hl
  | same hz hk hs =>
    have hl := (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hs
    simpa [cost, EntropyStep.crossing, Merges.cost, hz, hk, mul_assoc] using hl

/-- A missing incoming or outgoing contact has strength zero. -/
def live (p a : ℝ) : List Jump := if a = 0 then [] else [⟨p, a⟩]

/-- Local replacements, with the same bystanders and the same position
on the two sides. A birth, a death or an unchanged contact is allowed. -/
inductive Contacts (J : ℝ) (σ : Segment D → ℝ) (τ : Segment E → ℝ) :
    List Jump → List (Jump × Event D E) → List Jump → Prop
  | nil (c) : Contacts J σ τ c [] c
  | step {c m r rest : List Jump} {L : List (Jump × Event D E)}
      {p : ℝ} {a : Event D E} {u : UnitInteractions.Event}
      (sol : UnitInteractions.Event.Solver J u) (matchIn : Matches u (a.interaction σ τ))
      (before : c.Perm (live p u.k ++ rest)) (after : m.Perm (live p u.l ++ rest))
      (tail : Contacts J σ τ m L r) :
      Contacts J σ τ c ((⟨p, u.l - u.k⟩, a) :: L) r

private theorem trace_append (l r : List Jump) (x : ℝ) :
    Jump.trace (l ++ r) x = Jump.trace l x + Jump.trace r x := by simp [Jump.trace]

private theorem trace_live {c rest : List Jump} {p a : ℝ}
    (h : c.Perm (live p a ++ rest)) (x : ℝ) :
    Jump.trace c x = (if p ≤ x then a else 0) + Jump.trace rest x := by
  have he : Jump.trace c x = Jump.trace (live p a ++ rest) x :=
    (h.map (fun j : Jump => if j.pos ≤ x then j.change else 0)).sum_eq
  rw [he, trace_append]
  by_cases ha : a = 0 <;> simp [live, ha, Jump.trace]

variable {c r : List Jump} {L : List (Jump × Event D E)}

theorem Contacts.law (h : Contacts J σ τ c L r) :
    ∀ e ∈ AssignedStrips.changes σ τ L, |e.1.change| ≤ J * e.2.cost := by
  induction h with
  | nil => simp [AssignedStrips.changes]
  | step sol matchIn _ _ _ ih =>
    intro e he
    rcases List.mem_cons.mp (show e ∈ _ :: _ from he) with rfl | he
    · exact contact_change sol matchIn
    · exact ih e he

theorem Contacts.trace (h : Contacts J σ τ c L r) (x : ℝ) :
    Jump.trace r x = Jump.trace c x + Jump.trace (L.map Prod.fst) x := by
  induction h with
  | nil => simp [Jump.trace]
  | @step _ _ _ _ _ p _ _ _ _ before after _ ih =>
    rw [ih, trace_live before, trace_live after]
    by_cases hp : p ≤ x <;> simp [Jump.trace, hp]
    ring

/-! Sampled data. Distinctness is on the circle within each family,
so the two shocks of a compound initial jump can use the same site. -/

private theorem sum_by_label {α β : Type} [DecidableEq β] (l : List α) (f : α → β)
    (v : α → ℝ) (b : β → ℝ) (hd : (l.map f).Nodup) (h : ∀ a ∈ l, v a ≤ b (f a)) :
    (l.map v).sum ≤ ∑ i ∈ (l.map f).toFinset, b i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.sum_cons, List.map_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using ha)]
    exact add_le_add (h a (by simp)) (ih hl fun c hc => h c (List.mem_cons_of_mem _ hc))

private def pointArc (q : Circle) : Arc where
  lift := {((AddCircle.equivIoc (1 : ℝ) 0 q) : ℝ)}
  connected := ordConnected_singleton
  short := by simp
  measurable := by simp

private theorem carrier_pointArc (q : Circle) : (pointArc q).carrier = {q} := by
  simp [Arc.carrier, pointArc, AddCircle.coe_equivIoc]

/-- Every finite set of sampled atoms qualifies at every threshold. -/
theorem atom_cubes (μ : SignedMeasure Circle) (A : Finset Circle) (B : ℝ) :
    ∑ q ∈ A, |μ {q}| ^ 3 ≤ concentration (Sampling.Part.variation.mass μ) B := by
  classical
  let X := Sampling.Part.variation.mass μ
  have inj : Function.Injective pointArc := by
    intro a b h
    simpa only [carrier_pointArc, singleton_eq_singleton_iff] using congrArg Arc.carrier h
  have dis : (↑(A.image pointArc) : Set Arc).PairwiseDisjoint Arc.carrier := by
    rw [Finset.coe_image]
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ h
    change Disjoint (pointArc a).carrier (pointArc b).carrier
    rw [carrier_pointArc, carrier_pointArc]
    exact disjoint_singleton.mpr fun he => h (congrArg pointArc he)
  have dense : ∀ i ∈ A.image pointArc, B * i.length ≤ WaveMass.amount X i := by
    intro i hi
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hi
    have hz : (pointArc q).length = 0 := by simp [pointArc, Arc.length, measureReal_def]
    rw [hz, mul_zero]
    exact measureReal_nonneg
  refine le_trans ?_ (sum_cubes_le_cubeConcentration (x := WaveMass.amount X)
    (fun _ => measureReal_nonneg) (ShortLink.sum_amount X) dis dense)
  rw [Finset.sum_image inj.injOn]
  refine Finset.sum_le_sum fun q _ => pow_le_pow_left₀ (abs_nonneg _) ?_ 3
  rw [WaveMass.amount, carrier_pointArc]
  exact μ.norm_le_totalVariation _

/-- The sign of the shock jump here is that of the initial profile. -/
structure Initial (J : ℝ) (μ : SignedMeasure Circle) where
  shocks : List (Jump × ℝ)
  distinct : (shocks.map fun e => (e.1.pos : Circle)).Nodup
  atom : ∀ e ∈ shocks, μ {(e.1.pos : Circle)} = e.2
  jump : ∀ e ∈ shocks, Shock J e.2 e.1.change

def subtractJumps (l : List (Jump × ℝ)) : List (Jump × ℝ) :=
  l.map fun e => (⟨e.1.pos, -e.1.change⟩, e.2)

theorem Initial.charged {μ : SignedMeasure Circle} (i : Initial J μ) (B : ℝ) :
    Jump.Charged (subtractJumps i.shocks) (fun a => |a| ^ 3) J
      (concentration (Sampling.Part.variation.mass μ) B) := by
  classical
  constructor
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    simpa only [abs_neg] using (i.jump a ha).bound
  · rw [subtractJumps, List.map_map]
    refine (sum_by_label i.shocks (fun e => (e.1.pos : Circle)) (fun e => |e.2| ^ 3)
      (fun q => |μ {q}| ^ 3) i.distinct ?_).trans (atom_cubes μ _ B)
    intro e he
    rw [i.atom e he]

private theorem trace_subtract (l : List (Jump × ℝ)) (x : ℝ) :
    Jump.trace ((subtractJumps l).map Prod.fst) x = -Jump.trace (l.map Prod.fst) x := by
  induction l with
  | nil => simp [Jump.trace, subtractJumps]
  | cons a l ih =>
    simp only [Jump.trace, subtractJumps, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split <;> ring

/-- A terminal shock at level zero is present in the last trace of
its own strip. The diagram supplies its strength and strip ownership. -/
structure Final {h : Joins D} {items : List (AssignedStrips.Item D)}
    (w : Estimates h σ items k ε W) where
  shocks : List (Jump × Segment D)
  distinct : (shocks.map fun e => e.2.top).Nodup
  final : ∀ e ∈ shocks, e.2.i.val = 0 ∧ σ e.2 ≤ 0
  present : ∀ e ∈ shocks, ∀ P : AssignedStrips.Index D, P.val = e.2.top → σ e.2 ∈ w.last P
  jump : ∀ e ∈ shocks, Shock k.jump (σ e.2) e.1.change

theorem Final.charged {h : Joins D} {items : List (AssignedStrips.Item D)}
    {w : Estimates h σ items k ε W} (f : Final w) :
    Jump.Charged (AssignedStrips.finalJumps σ f.shocks) (fun a => |a| ^ 3) k.jump
      w.family.shocks :=
  w.final_shocks f.shocks f.distinct f.final f.present (fun e he => (f.jump e he).bound)

theorem charged_append {l r : List (Jump × ℝ)} {a b : ℝ}
    (hl : Jump.Charged l (fun x => |x| ^ 3) J a) (hr : Jump.Charged r (fun x => |x| ^ 3) J b) :
    Jump.Charged (l ++ r) (fun x => |x| ^ 3) J (a + b) where
  each e he := (List.mem_append.mp he).elim (hl.each e) (hr.each e)
  assigned := by rw [List.map_append, List.sum_append]; exact add_le_add hl.assigned hr.assigned

/-! Only nonphysical fronts active at the observation time contribute.
The sampled initial row contains physical Riemann problems only. -/

structure Extra where
  pos : ℝ
  left : State
  right : State

def Extra.size (a : Extra) := dist a.left a.right

def Extra.jump (a : Extra) : Jump := ⟨a.pos, entropy a.right - entropy a.left⟩

theorem Extra.bound (a : Extra) : |a.jump.change| ≤ a.size := by
  rw [Extra.size, dist_comm, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  exact (le_max_right _ _).trans (le_max_right _ _)

structure Active (cap : ℝ) where
  fronts : List Extra
  budget : (fronts.map Extra.size).sum ≤ cap

variable {cap : ℝ}

def Active.noise (a : Active cap) : List Jump := a.fronts.map Extra.jump

theorem Active.bound (a : Active cap) : Jump.total a.noise ≤ cap := by
  rw [Jump.total, noise, List.map_map]
  exact (List.sum_le_sum fun f _ => f.bound).trans a.budget

/-- Restrict the sum of lifetime peaks to the active birth labels,
each used at most once. The position along each path may differ. -/
def Active.of_book (b : Finiteness.Book) (l : List (ℕ × Extra))
    (hd : (l.map Prod.fst).Nodup)
    (ha : ∀ e ∈ l, e.1 < b.n ∧ ∃ j ≤ (b.error e.1).last, e.2.size ≤ (b.error e.1).size j)
    (hn : ∀ i < b.n, 0 ≤ (b.error i).size 0)
    (hb : b.nonphysical ≤ cap) : Active cap where
  fronts := l.map Prod.snd
  budget := by
    have peak (i j : ℕ) (hj : j ≤ (b.error i).last) :
        (b.error i).size j ≤ (b.error i).peak :=
      Finset.le_sup' (b.error i).size (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    rw [List.map_map]
    refine (sum_by_label l Prod.fst (fun e => e.2.size) (fun i => (b.error i).peak)
      hd ?_).trans (le_trans ?_ hb)
    · intro e he
      obtain ⟨j, hj, hs⟩ := (ha e he).2
      exact hs.trans (peak _ _ hj)
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
        exact Finset.mem_range.mpr (ha e he).1
      · exact fun i hi _ => (hn i (Finset.mem_range.mp hi)).trans (peak _ 0 (Nat.zero_le _))

/-- Two geometric diagrams over one event list. Their orientations may
differ. In the endpoint traces every position is taken in the physical
coordinate, with the seam jump at 1. -/
structure Data (k : Factors) (ε W : ℝ) (μ : ShortLink.Sounds) (S T : ℝ → ℝ) where
  D : AssignedStrips.Run
  E : AssignedStrips.Run
  wJoins : Joins D
  zJoins : Joins E
  σ : Segment D → ℝ
  τ : Segment E → ℝ
  events : List (Jump × Event D E)
  w : Estimates wJoins σ (AssignedStrips.wItems τ events) k ε W
  z : Estimates zJoins τ (AssignedStrips.zItems σ events) k ε W
  initialW : Initial k.jump μ.w
  initialZ : Initial k.jump μ.z
  finalW : Final w
  finalZ : Final z
  first : List Jump
  last : List Jump
  contacts : Contacts k.jump σ τ first events last
  active : Active (k.defect * ε)
  start : ∀ x ∈ Icc (0 : ℝ) 1, S x = S 0 + Jump.trace
    (initialW.shocks.map Prod.fst ++ initialZ.shocks.map Prod.fst ++ first) x
  finish : ∀ x ∈ Icc (0 : ℝ) 1, T x = T 0 + Jump.trace
    (finalW.shocks.map Prod.fst ++ finalZ.shocks.map Prod.fst ++ last ++ active.noise) x

namespace Data

variable {μ : ShortLink.Sounds} {S T : ℝ → ℝ} (d : Data k ε W μ S T)

def initial := subtractJumps d.initialW.shocks ++ subtractJumps d.initialZ.shocks

def final := AssignedStrips.finalJumps d.σ d.finalW.shocks ++
  AssignedStrips.finalJumps d.τ d.finalZ.shocks

/-- Subtract the initial shock jumps, telescope the contact replacements
and retain just the active nonphysical jumps. -/
theorem decomposition (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (T - S) x = T 0 - S 0 + Jump.trace
      (d.initial.map Prod.fst ++ d.final.map Prod.fst ++
        (AssignedStrips.changes d.σ d.τ d.events).map Prod.fst ++ d.active.noise) x := by
  rw [Pi.sub_apply, d.finish x hx, d.start x hx]
  simp only [initial, final, List.map_append, trace_append, trace_subtract, d.contacts.trace]
  simp only [AssignedStrips.finalJumps, AssignedStrips.changes, List.map_map, Function.comp_def]
  ring

/-- The sampled concentration is evaluated on the same signed measures
as the initial shocks. The two families share ε and W, and the total
allocated cost is exactly their combined creation cost. -/
def run (B : ℝ) : EntropyStep.Run k ε W (μ.waves.clusters (2 * B)) (T - S) where
  w := d.w.family
  z := d.z.family
  initial := d.initial
  final := d.final
  changes := AssignedStrips.changes d.σ d.τ d.events
  noise := d.active.noise
  sampled := charged_append (d.initialW.charged (2 * B)) (d.initialZ.charged (2 * B))
  terminal := charged_append d.finalW.charged d.finalZ.charged
  changeLaw := d.contacts.law
  assignment := (AssignedStrips.assignment d.events d.w d.z).le
  nonphysical := d.active.bound
  decomposition := ⟨T 0 - S 0, d.decomposition⟩

end Data

/-- The last argument of `ShortRuns.ofStrips`, with no uniform choice
of observation times or strip diagrams required. -/
theorem runs {s θ B : ℝ} {μ : Profile → ShortLink.Sounds} {V : ℕ → Flow}
    {ι : ℕ → Type*} {u : ∀ n, Dense.Run (ι n)}
    (histories : ∀ᵐ t : ℝ, t ∈ Ioo s (s + θ) → ∀ᶠ n in atTop,
      Nonempty (Data k (u n).ε (u n).W (μ (V n s)) (field (V n) entropy s)
        (field (V n) entropy t))) :
    ∀ᵐ t : ℝ, t ∈ Ioo s (s + θ) → ∀ᶠ n in atTop,
      Nonempty (EntropyStep.Run k (u n).ε (u n).W ((μ (V n s)).waves.clusters (2 * B))
        (field (V n) entropy t - field (V n) entropy s)) := by
  filter_upwards [histories] with t ht
  intro hi
  filter_upwards [ht hi] with n hn
  exact hn.map fun d => d.run B

end StripHistory
end PeriodicEuler
end
end
