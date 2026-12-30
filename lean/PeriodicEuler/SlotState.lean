-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.StripBreaks
public import PeriodicEuler.SlabRegular
public import PeriodicEuler.SlabUnique
public import PeriodicEuler.SlotSorted
public import PeriodicEuler.GasUnit

@[expose] public section
noncomputable section
open Set
namespace PeriodicEuler
open Localize
set_option autoImplicit false

namespace Backward

/-- The scan stops at the rightmost front at or below the observation. -/
private theorem Diagram.sound_predecessor {c T t X : ℝ} {fs : List Front}
    (h : Diagram c T fs) (ht : t ∈ Icc 0 T)
    (below : ∃ g ∈ fs, g.pos t ≤ X) :
    ∃ g ∈ fs, g.pos t ≤ X ∧ (∀ f ∈ fs, f.pos t ≤ X → f.pos t ≤ g.pos t) ∧
      sound c fs t X = g.right := by
  induction fs with
  | nil => simp at below
  | cons f fs ih =>
    rw [sound]
    split
    · rename_i lt
      obtain ⟨g,hg,le⟩ := below
      have tail : g ∈ fs := (List.mem_cons.mp hg).resolve_left (fun e => lt.not_ge (e ▸ le))
      obtain ⟨a,ha,low,last,eq⟩ := ih h.tail ⟨g,tail,le⟩
      refine ⟨a,List.mem_cons_of_mem _ ha,low,?_,eq⟩
      intro b hb hbX
      exact last b ((List.mem_cons.mp hb).resolve_left (fun e => lt.not_ge (e ▸ hbX))) hbX
    · rename_i ge
      refine ⟨f,List.mem_cons_self,le_of_not_gt ge,?_,rfl⟩
      intro g hg _
      rcases List.mem_cons.mp hg with rfl | hg
      · exact le_rfl
      exact (h.separation hg ht).1

end Backward

namespace LocalFans

/-- Reflection turns the last oriented lift below X into the first
physical lift strictly above -X. -/
private theorem InGaps.oriented {row : RunInput.Row} {U : Profile} {w : Bool} {X : ℝ}
    (gaps : InGaps row 0 U) (a : Lift row)
    (lt : (if w then pos row a 0 else -pos row a 0) < X)
    (last : ∀ b : Lift row, (if w then pos row b 0 else -pos row b 0) ≤ X →
      (if w then pos row b 0 else -pos row b 0) ≤ (if w then pos row a 0 else -pos row a 0)) :
    U (if w then X else -X) = if w then (row.front a.1).right else (row.front a.1).left := by
  cases w
  · simp only [Bool.false_eq_true,ite_false] at lt last ⊢
    refine gaps.left a _ (by linarith only [lt]) ?_
    intro b hb
    exact neg_le_neg_iff.mp (last b (by linarith only [hb]))
  exact gaps.right a _ lt.le last

end LocalFans

namespace Cycle.Driver.End
open Backward FreeFlight
open LocalFans (pos)

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {n : ℕ} {d : Driver m p n} {z : d.End}
    {b l r v X : ℝ} {w : Bool} {c : Cell z l r} {row : RunInput.Row}

namespace Cell

variable (labels : GapRow ((c.f.F.withSpeeds c.f.v).move (v-c.f.u)) c.f.x.entries row)

include labels in
/-- The actual profile at an interior time reads the gaps of any row
with these labels and positions. -/
theorem inGaps_of_labels (hv : v ∈ Ioo l r) (t : ℝ) :
    LocalFans.InGaps row 0 ((z.physicalRun t).profile (t+v)) := by
  let f := c.f.atTime (r := v) (sub_pos.mpr (c.left.trans_lt hv.1))
    (sub_lt_iff_lt_add'.mpr (hv.2.trans_le c.right))
  let F := (f.F.withSpeeds f.v).move (v-f.u)
  have clear := f.clear _ f.lt
  have safe := d.script.safe d.scale f.depart.forget
  have live := (Clock.tight f.depart.forget safe).fly_clear f.tune.adjustment f.pos.le clear
  have distinct : InjOn (fun i => F.site i 0) (F.labels : Set ℕ) := by
    simp only [F,Scene.move_site_zero]
    exact f.tune.adjustment.regular.separated.injective (clear _ ⟨f.pos,le_rfl⟩)
  have profile : (z.physicalRun t).profile (t+v) = gapProfile F f.x.entries z.fallback :=
    f.timeline_eq t z.fallback (fun s => z.specialFlow (s-t))
  rw [profile]
  exact labels.gaps live.cyclic distinct z.fallback

namespace Lift
variable (Q : c.Lift w)

/-- The extra period at the lower edge of the window contains a
predecessor even at the left endpoint of the normalized interval. -/
private theorem nearby (hv : v ∈ Icc l r) (hX : X ∈ Icc (-m.J) (1+m.J))
    (ne : c.cut.word ≠ []) :
    ∃ g ∈ Q.slab.fs, g.pos (r-v) ∈ Ioc (X-1) X := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
  let y := if w then c.coord i v else -c.coord i v
  let k := ⌊X-y⌋
  have place : ((c.front w i).offset k).pos (r-v) ∈ Ioc (X-1) X := by
    rw [c.position]
    change y + (⌊X-y⌋ : ℝ) ∈ Ioc (X-1) X
    exact ⟨by linarith only [Int.lt_floor_add_one (X-y)],
      by linarith only [Int.floor_le (X-y)]⟩
  exact ⟨_,Q.cover i ((c.live i).mp hi) k v hv
    ⟨(sub_le_sub_right hX.1 1).trans place.1.le,place.2.trans (by linarith only [hX.2])⟩,place⟩

include labels in
private theorem row_at_front {g : Front} (hg : g ∈ Q.slab.fs) :
    ∃ a : LocalFans.Lift row, (if w then pos row a 0 else -pos row a 0) = g.pos (r-v) ∧
      g.right = G.soundSpeed (if w then (row.front a.1).right else (row.front a.1).left) := by
  obtain ⟨i,hi,k,rfl⟩ := Q.origin g hg
  obtain ⟨a,lab,eq⟩ := coord_row_pos (c := c) labels hi (if w then k else -k)
  refine ⟨a,?_,?_⟩
  · rw [eq,c.position]
    cases w <;> simp [add_comm]
  · rw [labels.right,labels.left,lab]
    rfl

include labels in
/-- Every intervening row lift lies inside the enlarged window, so
the predecessor in the finite list is also last among all row lifts. -/
private theorem last_in_row (hv : v ∈ Icc l r) (hX : X ∈ Icc (-m.J) (1+m.J))
    {Y : ℝ} (near : X-1 < Y)
    (last : ∀ g ∈ Q.slab.fs, g.pos (r-v) ≤ X → g.pos (r-v) ≤ Y)
    (a : LocalFans.Lift row) (le : (if w then pos row a 0 else -pos row a 0) ≤ X) :
    (if w then pos row a 0 else -pos row a 0) ≤ Y := by
  obtain ⟨k,eq⟩ := row_pos_position (c := c) labels w a
  rw [← eq] at le ⊢
  by_contra! gt
  have mem := Q.cover _ (labels.label a.1).property k v hv
    ⟨(sub_le_sub_right hX.1 1).trans (near.trans gt).le,le.trans (by linarith only [hX.2])⟩
  exact gt.not_ge (last _ mem le)

include labels in
/-- Read the finite backward diagram in any labelling of the moving
scene. In the absence of fronts the cut state fills the whole cell. -/
theorem gap_sound_of_labels (t : ℝ) (hv : v ∈ Ioo l r) (hX : X ∈ Icc (-m.J) (1+m.J))
    (miss : ∀ g ∈ Q.slab.fs, g.pos (r-v) ≠ X) :
    Backward.sound Q.slab.c Q.slab.fs (r-v) X =
      G.soundSpeed ((z.physicalRun t).profile (t+v) (if w then X else -X)) := by
  have closed := Ioo_subset_Icc_self hv
  by_cases empty : c.cut.word = []
  · rw [Q.empty_word empty,Backward.sound,Q.speed,c.profile t v closed,empty,chainProfile_nil]
  obtain ⟨f,hf,near,below⟩ := Q.nearby closed hX empty
  have time : r-v ∈ Icc 0 Q.slab.T := by
    rw [Q.length]
    exact ⟨sub_nonneg.mpr closed.2,sub_le_sub_left closed.1 _⟩
  obtain ⟨g,hg,le,last,speed⟩ :=
    Q.slab.diagram.sound_predecessor time ⟨f,hf,below⟩
  obtain ⟨a,place,right⟩ := Q.row_at_front labels hg
  have gaps := inGaps_of_labels (c := c) labels hv t
  rw [speed,right,gaps.oriented (w := w) a (place.trans_lt (le.lt_of_ne (miss g hg)))]
  intro b hb
  rw [place]
  exact Q.last_in_row labels closed hX (near.trans_le (last f hf below)) last b hb

end Lift
end Cell

namespace Division

variable (q : Division z 0 b) (w : Bool) (j : Fin q.grid.size)

/-- Agreement at every point of the normalized window off the slab
fronts, with either choice of orientation and arbitrary time origin. -/
theorem gap_sound (t : ℝ) (hv : v ∈ q.grid.cell j) (hX : X ∈ Icc (-m.J) (1+m.J))
    (miss : ∀ g ∈ (q.lifts j w).slab.fs, g.pos (q.grid.cut (j.val+1)-v) ≠ X) :
    Backward.sound (q.lifts j w).slab.c (q.lifts j w).slab.fs (q.grid.cut (j.val+1)-v) X =
      G.soundSpeed ((z.physicalRun t).profile (t+v) (if w then X else -X)) :=
  (q.lifts j w).gap_sound_of_labels (trackedLabels G d.A.c _ _) t hv hX miss

/-- For the physical row the same test also rules out a hit by any
integer translate of a row front. -/
theorem physical_gap_sound {L : LineSolver G base} (t : ℝ) (fans : LineModels L)
    (hv : v ∈ q.grid.cell j) (hX : X ∈ Icc (-m.J) (1+m.J))
    (miss : ∀ g ∈ (q.lifts j w).slab.fs, g.pos (q.grid.cut (j.val+1)-v) ≠ X) :
    (∀ a : LocalFans.Lift (z.physicalRows t fans (t+v)),
      pos _ a 0 ≠ (if w then X else -X)) ∧
    Backward.sound (q.lifts j w).slab.c (q.lifts j w).slab.fs (q.grid.cut (j.val+1)-v) X =
      G.soundSpeed ((z.physicalRun t).profile (t+v) (if w then X else -X)) := by
  let labels := (q.cell j).physicalGapLabels hv t fans
  refine ⟨?_,(q.lifts j w).gap_sound_of_labels labels t hv hX miss⟩
  intro a hit
  obtain ⟨k,mem,eq⟩ := (q.lifts j w).cover_row labels (Ioo_subset_Icc_self hv) a hX (by
    rw [hit]
    cases w <;> simp)
  exact miss _ mem eq

end Division
end Cycle.Driver.End
end PeriodicEuler
end
end
