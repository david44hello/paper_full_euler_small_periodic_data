-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.SlabCell
public import PeriodicEuler.SlabPropagation

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.Driver.End
open FreeFlight PrefixLink.CrossingGeometry
set_option autoImplicit false

variable {G : Gas} {base : State} {m : GasSolver G base} {u : Profile}
    {p : Sampling.Plan m.F u} {j : ℕ} {d : Driver m p j} {z : d.End}
    {l r a b y : ℝ} {w : Bool} {i : ℕ}

namespace Cell

variable {q : Cell z l r}

/-- Return from an oriented copy to its physical site. -/
def site (w : Bool) (x : ℝ) := Int.fract (if w then x else -x)

theorem site_copy (w : Bool) (y : ℝ) (k : ℤ) :
    site w ((if w then y else -y) + k) = Int.fract y := by
  cases w
  · simp only [site,Bool.false_eq_true,ite_false,neg_add_rev,neg_neg]
    rw [add_comm,← Int.cast_neg,Int.fract_add_intCast]
  exact Int.fract_add_intCast y k

theorem coord_site (hi : i ∈ q.f.F.labels) (v : ℝ) :
    Int.fract (q.coord i v) = (q.f.F.withSpeeds q.f.v).site i (v-q.f.u) := by
  have h := q.cut.order.site i ((q.live _).mpr hi)
  rw [Scene.site_zero] at h
  obtain ⟨k,hk⟩ := Int.fract_eq_fract.mp h
  change Int.fract (q.cut.lift i + q.f.v i * (v-q.f.u)) =
    Int.fract (q.f.F.x i + q.f.v i * (v-q.f.u))
  exact Int.fract_eq_fract.mpr ⟨k,by linarith only [hk]⟩

theorem wave (k : ℤ) : ((q.front w i).offset k).W ↔
    ∃ σ, (q.f.x.entries i).kind = some (PassageWindow.family w,σ) := by
  cases h : (q.f.x.entries i).kind with
  | none => simp [Backward.Front.W,Backward.Front.offset,front,Entry.backward,h]
  | some a =>
    obtain ⟨family,σ⟩ := a
    cases family <;> cases w <;> by_cases hn : σ < 0 <;>
      simp [Backward.Front.W,Backward.Front.offset,front,Entry.backward,h,hn,PassageWindow.family]

namespace Lift

variable (Q : q.Lift w) {g : Backward.Front}

theorem landed (finish : q.f.u + q.f.Δ = r) (hg : Q.slab.In y g) :
    ∃ i, AtSound ((q.f.F.withSpeeds q.f.v).move q.f.Δ) q.f.x.entries
      (PassageWindow.family w) (site w y) i ∧ ∃ k : ℤ, g = (q.front w i).offset k := by
  obtain ⟨mem,hw,eq⟩ := hg
  obtain ⟨i,hi,k,rfl⟩ := Q.origin g mem
  refine ⟨i,⟨hi,?_,(wave k).mp hw⟩,k,rfl⟩
  rw [← eq,Scene.move_site_zero]
  change _ = site w ((if w then q.coord i r else -q.coord i r) + k)
  rw [site_copy,coord_site hi,show r-q.f.u = q.f.Δ by linarith only [finish]]

theorem departed (start : q.f.u = l) (hg : Q.slab.Out y g) :
    ∃ i, AtSound q.f.F q.f.x.entries (PassageWindow.family w) (site w y) i ∧
      ∃ k : ℤ, g = (q.front w i).offset k := by
  obtain ⟨mem,hw,eq⟩ := hg
  obtain ⟨i,hi,k,rfl⟩ := Q.origin g mem
  refine ⟨i,⟨hi,?_,(wave k).mp hw⟩,k,rfl⟩
  rw [← eq,Q.length,q.position,site_copy,coord_site hi,show l-q.f.u = 0 by linarith only [start], Scene.site_zero, Scene.site_zero]
  rfl

/-- The local join rule on finite lifts is a consequence of the actual
post-group replacements at the common cut, including the residuals. -/
theorem joins {q' : Cell z r b} (Q' : q'.Lift w) (ticket : r ∈ z.ticketTimes) :
    Q'.slab.Joins Q.slab := by
  intro x f hf g h hg hh
  have left : r ∈ Ioc q.f.u (q.f.u+q.f.Δ) := ⟨q.left.trans_lt q.time,q.right⟩
  have right : r ∈ Ico q'.f.u (q'.f.u+q'.f.Δ) := ⟨q'.left,q'.time.trans_le q'.right⟩
  obtain ⟨finish,start,_⟩ := q.f.slab_landing q'.f ticket left right
  obtain ⟨i,arr,_⟩ := Q.landed finish hf
  obtain ⟨j,out,a,rfl⟩ := Q'.departed start hg
  obtain ⟨k,out',c,rfl⟩ := Q'.departed start hh
  have hk : PassageWindow.family w = .fast ∨ PassageWindow.family w = .slow := by
    cases w <;> simp [PassageWindow.family]
  have same := q.f.one_at q'.f ticket left right hk arr j k out out'
  subst k
  have loc := hg.2.2.trans hh.2.2.symm
  simp only [Backward.Front.pos,Backward.Front.offset,sub_left_inj,add_right_inj,
    Int.cast_inj] at loc
  rw [loc]

end Lift
end Cell

namespace Division
variable (q : z.Division a b)

theorem joint (w : Bool) (i k : Fin q.grid.size) (next : i.val = k.val + 1) :
    (q.lifts i w).slab.Joins (q.lifts k w).slab := by
  have ticket := q.hit i i.isLt (by omega)
  have eq := congrArg q.grid.cut next
  suffices ∀ {l r t v : ℝ}, r = t → t ∈ z.ticketTimes →
      ∀ f : z.Cell l r, ∀ g : z.Cell t v, ∀ p : f.Lift w, ∀ p' : g.Lift w, p'.slab.Joins p.slab from
    this eq.symm ticket _ _ (q.lifts k w) (q.lifts i w)
  rintro l r t v rfl hit f g p p'
  exact p.joins p' hit

end Division
end Cycle.Driver.End

end PeriodicEuler
end
end
