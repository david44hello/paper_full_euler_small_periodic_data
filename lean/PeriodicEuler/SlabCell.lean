-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabOrigin
public import PeriodicEuler.SlabTiling
public import PeriodicEuler.ShortActual
public import PeriodicEuler.CutGrid

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End
open Width
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {l r a b : ℝ}

/-- All motions are in the time coordinate of the execution. Each
interval uses the open flight through its midpoint, while the two
endpoint profiles are the actual closed group profiles. -/
structure Cell (z : d.End) (l r : ℝ) where
  time : l < r
  start : 0 ≤ l
  finish : r ≤ 1
  clear : ∀ v ∈ Ioo l r, v ∉ z.ticketTimes
  f : z.FlightAt ((l+r)/2)
  left : f.u ≤ l
  right : r ≤ f.u + f.Δ

namespace Cell

def of_clear (z : d.End) (hl : 0 ≤ l) (lt : l < r) (hr : r ≤ 1)
    (clear : ∀ v ∈ Ioo l r, v ∉ z.ticketTimes) : Cell z l r := by
  have mid : (l+r)/2 ∈ Ioo l r := ⟨by linarith,by linarith⟩
  have ok : z.OrdinaryTime ((l+r)/2) :=
    ⟨⟨hl.trans_lt mid.1,mid.2.trans_le hr⟩,clear _ mid⟩
  let f := ok.flight.some
  have cut : 0 + f.u ≤ l ∧ r ≤ 0 + (f.u + f.Δ) := by
    have cover : ∀ t, ∀ g : z.FlightAt t, t ∈ Ioo l r → g.u ≤ l ∧ r ≤ g.u + g.Δ := by
      intro t g ht
      have first : g.u = 0 ∨ g.u ∈ z.ticketTimes :=
        group_time g.depart g.land.prefix
      have last : g.u + g.Δ = 1 ∨ g.u + g.Δ ∈ z.ticketTimes := by
        rcases g.land with ⟨e,rest,eq,time,_⟩|⟨_,eq,_⟩
        · exact .inr (z.mem_ticketTimes.mpr ⟨e,by simp [eq],time⟩)
        exact .inl eq
      constructor
      · exact le_of_not_gt fun h => clear _ ⟨h,(sub_pos.mp g.pos).trans ht.2⟩
          (first.resolve_left (hl.trans_lt h).ne')
      exact le_of_not_gt fun h => clear _ ⟨by linarith only [g.lt,ht.1],h⟩
        (last.resolve_left (h.trans_le hr).ne)
    simpa only [zero_add] using cover _ f mid
  rw [zero_add,zero_add] at cut
  exact ⟨lt,hl,hr,clear,f,cut.1,cut.2⟩

variable (q : Cell z l r)

abbrev cut := q.f.depart.endpoint (u ((p.grid j).grid.cut 0))

def coord (i : ℕ) (v : ℝ) := q.cut.lift i + q.f.v i * (v-q.f.u)

def front (w : Bool) (i : ℕ) :=
  (q.f.x.entries i).backward G w (q.coord i r) (q.f.v i)

theorem position (w : Bool) (i : ℕ) (v : ℝ) (k : ℤ) :
    ((q.front w i).offset k).pos (r-v) = (if w then q.coord i v else -q.coord i v) + k := by
  cases w <;> simp [front,Entry.backward,Backward.Front.offset,Backward.Front.pos,coord] <;> ring

theorem live (i : ℕ) : i ∈ q.cut.word ↔ i ∈ q.f.F.labels := by
  rw [← q.cut.order.labels,List.mem_toFinset]

theorem profile (s v : ℝ) (hv : v ∈ Icc l r) :
    (z.physicalRun s).profile (s+v) =
      chainProfile (fun i => q.coord i v) q.cut.word q.f.x.entries q.cut.cut := by
  have h := q.f.timeline_closed s q.cut
    (show v-q.f.u ∈ Icc 0 q.f.Δ from ⟨sub_nonneg.mpr (q.left.trans hv.1),
      sub_le_iff_le_add'.mpr (hv.2.trans q.right)⟩)
  rw [add_sub_cancel] at h
  exact h

/-- A physical finite lift. All included fronts come from the actual
word and every integer copy reaching the overlap is included. -/
structure Lift (q : Cell z l r) (w : Bool) where
  slab : Backward.Slab
  length : slab.T = r-l
  speed : slab.c = G.soundSpeed q.cut.cut
  window : Backward.Window slab (-m.J-1) (m.J+2) m.J
  origin : ∀ f ∈ slab.fs, ∃ i ∈ q.f.F.labels, ∃ k : ℤ, f = (q.front w i).offset k
  central : ∀ i ∈ q.f.F.labels, q.front w i ∈ slab.fs
  cover : ∀ i ∈ q.f.F.labels, ∀ k : ℤ, ∀ v ∈ Icc l r,
    ((q.front w i).offset k).pos (r-v) ∈ Icc (-m.J-1) (m.J+2) → (q.front w i).offset k ∈ slab.fs

theorem tiled (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (w : Bool) : Nonempty (q.Lift w) := by
  have lt := sub_lt_sub_right q.time q.f.u
  have he : r-q.f.u-(l-q.f.u) = r-l := by ring
  have wordData := q.f.wordData q.cut start w (sub_nonneg.mpr q.left) lt
    (sub_le_iff_le_add'.mpr q.right)
  dsimp only at wordData
  rw [he] at wordData
  obtain ⟨dg,bd,far,sep⟩ := wordData
  obtain ⟨s,T,c,win,orig,all,cover⟩ :=
    Backward.tile (sub_pos.mpr q.time) dg bd far sep (-m.J-1) (m.J+2)
  have mem (i : ℕ) (hi : i ∈ q.f.F.labels) :
      q.front w i ∈ q.f.period q.cut w (r-q.f.u) :=
    mem_word.mpr ⟨i,(q.live i).mpr hi,rfl⟩
  refine ⟨⟨s,T,c,win,?_,fun _ hi => all _ (mem _ hi),?_⟩⟩
  · intro g hg
    obtain ⟨h,hh,k,eq⟩ := orig g hg
    obtain ⟨i,hi,rfl⟩ := mem_word.mp hh
    exact ⟨i,(q.live i).mp hi,k,eq⟩
  intro i hi k v hv
  exact cover _ (mem i hi) k _ ⟨sub_nonneg.mpr hv.2,sub_le_sub_left hv.1 _⟩

end Cell

/-- One common time grid for both characteristic families. Interior
cuts are exactly ticket times, without repeating simultaneous edits. -/
structure Division (z : d.End) (a b : ℝ) where
  grid : Grid a b
  cell : ∀ i : Fin grid.size, Cell z (grid.cut i) (grid.cut (i.val+1))
  hit : ∀ i < grid.size, i ≠ 0 → grid.cut i ∈ z.ticketTimes
  lifts : ∀ i w, (cell i).Lift w

theorem divide (z : d.End) (start : u ((p.grid j).grid.cut 0) ∈ closedBall base d.R)
    (ha : 0 ≤ a) (ht : a < b) (hb : b ≤ 1) : Nonempty (z.Division a b) := by
  obtain ⟨grid,strict,clear,hit⟩ := Grid.refine ht z.ticketTimes.finite_toSet
  let cells (i : Fin grid.size) :=
    Cell.of_clear z (ha.trans (grid.first.ge.trans (grid.mono (Nat.zero_le i.val))))
      (strict _ i.isLt) (((grid.mono i.isLt).trans grid.last.le).trans hb) (clear _ i.isLt)
  exact ⟨⟨grid,cells,hit,fun i w => ((cells i).tiled start w).some⟩⟩

end Cycle.Driver.End

end PeriodicEuler
end
end
