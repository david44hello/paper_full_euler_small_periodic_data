-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.PassageCap
public import PeriodicEuler.ContactRoster
public import PeriodicEuler.StripIncidence

@[expose] public section
noncomputable section
namespace PeriodicEuler
set_option autoImplicit false

/-! Section 3 in the orientation of a z-strip. Reflect the lifts and reverse
the spatial order within each family. The event clock, the local solver
and every signed strength stay the same. -/

namespace Crossings

def Front.mirror (f : Front) : Front := ⟨-f.x, f.σ⟩

def Track.mirror (f : Track) : Track := ⟨fun t => -f.x t, f.σ⟩

def mirrorFronts (s : List Front) := (s.map Front.mirror).reverse

def mirrorTracks (s : List Track) := (s.map Track.mirror).reverse

@[simp] theorem mirrorFronts_twice (s : List Front) :
    mirrorFronts (mirrorFronts s) = s := by
  simp [mirrorFronts, List.map_map, Function.comp_def, Front.mirror]

@[simp] theorem mirrorTracks_twice (s : List Track) :
    mirrorTracks (mirrorTracks s) = s := by
  simp [mirrorTracks, List.map_map, Function.comp_def, Track.mirror]

theorem mirrorTracks_mem {f : Track} {s : List Track} :
    f ∈ mirrorTracks s ↔ ∃ g ∈ s, g.mirror = f := by
  rw [mirrorTracks, List.mem_reverse, List.mem_map]

theorem mirrorTracks_snapshot (s : List Track) (t : ℝ) :
    (mirrorTracks s).map (snapshot t) = mirrorFronts (s.map (snapshot t)) := by
  simp only [mirrorTracks, mirrorFronts, List.map_reverse, List.map_map]
  rfl

/-- Reproject after negating a representative, also at integer lifts. -/
theorem mirrorFronts_rep (s : List Front) :
    (mirrorFronts s).map Front.rep =
      ((s.map Front.rep).map (Front.rep ∘ Front.mirror)).reverse := by
  have eq (x : ℝ) : Int.fract (-Int.fract x) = Int.fract (-x) := by
    simpa only [zero_sub] using Int.fract_sub_fract (0 : ℝ) x
  simp only [mirrorFronts, List.map_reverse, List.map_map, Function.comp_def,
    Front.rep, Front.mirror, eq]

theorem Same.mirror {s t : List Front} (h : Same s t) :
    Same (mirrorFronts s) (mirrorFronts t) := by
  rw [Same, mirrorFronts_rep, mirrorFronts_rep]
  exact (List.reverse_perm _).trans
    ((List.Perm.map _ h).trans (List.reverse_perm _).symm)

theorem Speeds.mirror {v C T : ℝ} {s t : List Track} (h : Speeds v C T s t) :
    Speeds v C T (mirrorTracks t) (mirrorTracks s) := by
  intro g hg f hf
  obtain ⟨g, hg', rfl⟩ := mirrorTracks_mem.mp hg
  obtain ⟨f, hf', rfl⟩ := mirrorTracks_mem.mp hf
  have eq : gap g.mirror f.mirror = gap f g := by
    funext a
    exact neg_sub_neg _ _
  rw [eq]
  exact h f hf' g hg'

end Crossings

namespace PrefixLink.CrossingGeometry

open Crossings Family

def Family.mirror : Family → Family
  | fast => slow
  | contact => contact
  | slow => fast

@[simp] theorem Family.mirror_mirror (p : Family) : p.mirror.mirror = p := by
  cases p <;> rfl

/-- Reflection reverses both cyclic words, including the cut between
the last and first entries. Independent integer lifts are allowed. -/
theorem Cyclic.mirror {s t : List Front} (h : Cyclic s t) :
    Cyclic (mirrorFronts s) (mirrorFronts t) := by
  rw [Cyclic, mirrorFronts_rep, mirrorFronts_rep]
  exact (List.IsRotated.map h (Front.rep ∘ Front.mirror)).reverse

theorem mirror_fract_eq (x y : ℝ) :
    Int.fract (-x) = Int.fract (-y) ↔ Int.fract x = Int.fract y := by
  rw [Int.fract_eq_fract, neg_sub_neg, ← Int.fract_eq_fract]
  exact eq_comm

theorem atSite_mirror (x : ℝ) (f : Front) :
    atSite (-x) f.mirror = atSite x f := by
  simp only [atSite, Front.mirror, mirror_fract_eq]

theorem away_mirror (x : ℝ) (s : List Front) :
    away (-x) (mirrorFronts s) = mirrorFronts (away x s) := by
  simp only [away, mirrorFronts, List.filter_reverse, List.filter_map,
    Function.comp_def, atSite_mirror]

theorem localSigns_mirror (x : ℝ) (s : List Front) :
    localSigns (-x) (mirrorFronts s) = (localSigns x s).reverse := by
  simp only [localSigns, mirrorFronts, List.filter_reverse, List.filter_map,
    List.map_reverse, List.map_map, Function.comp_def, atSite_mirror]
  rfl

theorem roster_mirror (s : List Front) : roster (mirrorFronts s) = roster s := by
  simp only [roster, mirrorFronts, List.map_reverse, List.map_map, Multiset.coe_reverse]
  rfl

theorem mass_mirror (s : List Front) : mass (mirrorFronts s) = mass s := by
  rw [← mass_roster, roster_mirror, mass_roster]

namespace Diagram

def mirror (d : Diagram) : Diagram where
  time := d.time
  site i := -d.site i
  stage i p := mirrorFronts (d.stage i p.mirror)
  paths i p := mirrorTracks (d.paths i p.mirror)
  event := d.event
  primaryFast i := !d.primaryFast i

variable (d : Diagram) (i : ℕ) (p : Family)

@[simp] theorem mirror_time : d.mirror.time = d.time := rfl
@[simp] theorem mirror_dt : d.mirror.dt i = d.dt i := rfl
@[simp] theorem mirror_span (n : ℕ) :
    PassageCap.span d.mirror n i = PassageCap.span d n i := rfl
@[simp] theorem mirror_site : d.mirror.site i = -d.site i := rfl
@[simp] theorem mirror_event : d.mirror.event = d.event := rfl
@[simp] theorem mirror_primaryFast : d.mirror.primaryFast i = (!d.primaryFast i) := rfl

theorem mirror_stage : d.mirror.stage i p = mirrorFronts (d.stage i p.mirror) := rfl
theorem mirror_paths : d.mirror.paths i p = mirrorTracks (d.paths i p.mirror) := rfl

@[simp] theorem mirror_mirror : d.mirror.mirror = d := by
  simp [mirror]

theorem mirror_snapshot (t : ℝ) :
    (d.mirror.paths i p).map (snapshot t) =
      mirrorFronts ((d.paths i p.mirror).map (snapshot t)) :=
  mirrorTracks_snapshot _ _

theorem mirror_start : d.mirror.start i p = mirrorFronts (d.start i p.mirror) :=
  d.mirror_snapshot i p 0

theorem mirror_finish : d.mirror.finish i p = mirrorFronts (d.finish i p.mirror) :=
  d.mirror_snapshot i p (d.dt i)

theorem mirror_input : d.mirror.input i p = d.input i p.mirror := by
  simp only [input, change, mirror_site, mirror_finish, localSigns_mirror, Multiset.coe_reverse]

theorem mirror_output : d.mirror.output i p = d.output i p.mirror := by
  simp only [output, change, mirror_site, mirror_stage, localSigns_mirror, Multiset.coe_reverse]

theorem mirror_primary : d.mirror.primary i = (d.primary i).mirror := by
  cases h : d.primaryFast i <;> simp [primary, h, Family.mirror]

theorem mirror_secondary : d.mirror.secondary i = (d.secondary i).mirror := by
  cases h : d.primaryFast i <;> simp [secondary, h, Family.mirror]

theorem mirror_roster : roster (d.mirror.stage i p) = roster (d.stage i p.mirror) :=
  roster_mirror _

theorem mirror_mass : mass (d.mirror.stage i p) = mass (d.stage i p.mirror) :=
  mass_mirror _

@[simp] theorem mirror_sounds : d.mirror.history.sounds i = d.history.sounds i := by
  simp only [history, mirror_roster, Family.mirror, add_comm]

@[simp] theorem mirror_contacts : d.mirror.history.contacts i = d.history.contacts i :=
  roster_mirror _

variable {d i} {n : ℕ} {v C : ℝ}

theorem mirror_stage_same {s : List Front} (h : Same (d.stage i p.mirror) s) :
    Same (d.mirror.stage i p) (mirrorFronts s) :=
  h.mirror

/-- In particular, the fast row now starts with the original z fan pieces. -/
theorem mirror_initial {row : Family → List Front} (h : d.stage 0 = row) :
    d.mirror.stage 0 = fun p => mirrorFronts (row p.mirror) := by
  funext p
  rw [mirror_stage, h]

/-- The last row may be followed by a residual flight, even with no events. -/
theorem mirror_terminal (h : ∀ p, Cyclic (d.stage n p) (d.start n p)) :
    ∀ p, Cyclic (d.mirror.stage n p) (d.mirror.start n p) := by
  intro p
  rw [mirror_stage, mirror_start]
  exact (h p.mirror).mirror

/-- The same live identifiers and signed labels give both endpoint rows
of a strip. No matching of occurrences by strength is necessary. -/
theorem mirror_endpoint_labels {first last : Finset ℕ} {σ τ : ℕ → ℝ}
    (start : first.val.map σ = d.history.sounds 0)
    (finish : last.val.map τ = d.history.sounds n) :
    first.val.map σ = d.mirror.history.sounds 0 ∧
      last.val.map τ = d.mirror.history.sounds n := by
  rw [mirror_sounds, mirror_sounds]
  exact ⟨start, finish⟩

theorem Layout.mirror (h : d.Layout n) : d.mirror.Layout n := by
  refine ⟨h.zero, h.forward, h.later, h.horizon, ?_, ?_, ?_⟩
  · intro i hi j hj eq
    have ht := congrArg Prod.fst eq
    have hx := congrArg Prod.snd eq
    exact h.distinct i hi j hj (Prod.ext ht ((mirror_fract_eq (d.site i) (d.site j)).mp hx))
  · intro i hi p
    rw [mirror_stage, mirror_start]
    exact (h.launch i hi p.mirror).mirror
  · intro i hi p
    rw [mirror_site, mirror_finish, mirror_stage, away_mirror, away_mirror]
    exact (h.unchanged i hi p.mirror).mirror

theorem Labels.mirror (h : d.Labels i) : d.mirror.Labels i := by
  constructor <;> simp only [mirror_input, mirror_output, mirror_primary, mirror_secondary,
    Family.mirror_mirror, mirror_event]
  · exact h.xy
  · exact h.z
  · exact h.k
  · exact h.u
  · exact h.v
  · exact h.l

theorem Motion.mirror (h : d.Motion v C i) : d.mirror.Motion v C i :=
  ⟨h.left.mirror, h.right.mirror, h.both.mirror⟩

theorem Moves.mirror {lo hi T : ℝ} {f : Track} (h : Moves lo hi T f) :
    Moves (-hi) (-lo) T f.mirror := by
  refine ⟨h.continuous.neg, ?_⟩
  intro s t hs hst ht
  obtain ⟨hl, hr⟩ := h.speed s t hs hst ht
  simp only [Track.mirror, neg_mul, neg_sub_neg]
  exact ⟨by simpa only [neg_sub] using neg_le_neg hr,
    by simpa only [neg_sub] using neg_le_neg hl⟩

/-- The actual output law in a strip record, including the chosen mesh
for the secondary fan. It need only be supplied in the original orientation. -/
theorem mirror_output_law {ε : ℝ}
    (law : ∀ i < n, d.output i (d.primary i) = UnitInteractions.front (d.event i).u ∧
      d.output i (d.secondary i) = InitialFans.outgoing ε |(d.event i).z| (d.event i).v) :
    ∀ i < n, d.mirror.output i (d.mirror.primary i) =
        UnitInteractions.front (d.mirror.event i).u ∧
      d.mirror.output i (d.mirror.secondary i) =
        InitialFans.outgoing ε |(d.mirror.event i).z| (d.mirror.event i).v := by
  simpa only [mirror_output, mirror_primary, mirror_secondary, Family.mirror_mirror,
    mirror_event] using law

end Diagram
end PrefixLink.CrossingGeometry

open PrefixLink.CrossingGeometry Family Crossings

variable {d : Diagram} {n : ℕ} {A K v C : ℝ}

theorem StripProduct.Control.mirror (h : StripProduct.Control d n A K v C) :
    StripProduct.Control d.mirror n A K v C := by
  refine ⟨h.layout.mirror, fun i hi => (h.labels i hi).mirror, fun i hi =>
    (h.motion i hi).mirror, ?_, h.solver, h.positive, h.speed, h.one, h.small⟩
  intro i hi
  rw [Diagram.mirror_mass, Diagram.mirror_mass, Diagram.mirror_mass, add_comm]
  exact h.caps i hi

theorem PassageCap.Travel.mirror (h : PassageCap.Travel d n C) :
    PassageCap.Travel d.mirror n C := by
  constructor
  · intro ht p hp
    rw [Diagram.mirror_stage, Diagram.mirror_start]
    apply Same.mirror
    apply h.terminal ht
    rcases hp with rfl | rfl
    · exact .inr rfl
    · exact .inl rfl
  · intro i hi ht
    obtain ⟨u, hu, right, left⟩ := h.speed i hi ht
    refine ⟨u, hu, ?_, ?_⟩
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := mirrorTracks_mem.mp hf
      simpa only [neg_neg, Diagram.mirror_span] using (left g hg).mirror
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := mirrorTracks_mem.mp hf
      exact (right g hg).mirror

theorem ContactRoster.Fixed.mirror (h : ContactRoster.Fixed d n) :
    ContactRoster.Fixed d.mirror n := by
  intro i hi f hf
  obtain ⟨g, hg, rfl⟩ := mirrorTracks_mem.mp hf
  exact congrArg Neg.neg (h i hi g hg)

end PeriodicEuler
end
end
