-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagPlan
public import PeriodicEuler.TagNode
public import PeriodicEuler.TagRead

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle.TagRows
open FreeFlight PrefixLink.CrossingGeometry Crossings
open Ticket

variable {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {x z y : Memory} {t δ : ℝ} {F : Scene ℕ} {s : Pending} {n i : ℕ}
    {e : Ticket} {l r : List Mark} {id : Label} {fam : Names} {f : Data}

theorem Static.sample_eq (F : Scene ℕ) (f : Data) (l : List ℕ) (id : Label) (t : ℝ) :
    sample t (Static (showRow F f l id)) = showRow F f l id := by
  simp only [sample,Static,List.map_map,Function.comp_def,snapshot,Front.rep]
  conv_rhs => rw [← List.map_id (showRow F f l id)]
  apply List.map_congr_left
  rintro ⟨q,w⟩ hw
  obtain ⟨_,_,_,_,_,pos⟩ := show_mem.mp hw
  simp [pos]
  rw [← pos]

theorem Static.bound {N : ℕ} (b : Band) (fam : Names)
    (limit : ∀ a ∈ l, a.1 < N) : Bound b fam N 0 (Static l) := by
  refine ⟨?_,?_⟩
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact limit _ hu
  intro a ha
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨continuousOn_const,fun s t hs st ht => (st.not_ge (ht.trans hs)).elim⟩

theorem Rot.filter (h : Rot l r) (p : Mark → Bool) : Rot (l.filter p) (r.filter p) := by
  obtain ⟨a,b,rfl,rfl⟩ := split_rotation h
  rw [List.filter_append,List.filter_append]
  exact List.isRotated_append

theorem Rot.projected (h : Rot l r) (fam : Names) (k : Family) :
    List.IsRotated (project l fam k) (project r fam k) :=
  List.IsRotated.map (h.filter _) _

theorem Rot.remove (h : Rot l r) (a : ℝ) : Rot (remove a l) (remove a r) := h.filter _

theorem Rot.packet (h : Rot l r) (a : ℝ) : packet a l = packet a r :=
  Multiset.coe_eq_coe.mpr ((List.IsRotated.perm (h.filter _)).map _)

theorem Live.located {l : List ℕ} (h : Live F f id fam) (labels : l.toFinset = F.labels) :
    Located f l id fam := by
  intro i hi
  exact h i (by rwa [← labels,List.mem_toFinset])

theorem prior_sub {τ : ℝ} {H : Scene ℕ} {q : Pending}
    (hist : History A τ z H q) (earlier : History A t x F s)
    (sub : x.log <+: z.log) (he : e ∈ mixed x) :
    prior z e = prior x e := by
  obtain ⟨r,eq⟩ := split_prior earlier he
  obtain ⟨l,h⟩ := sub
  exact prior_eq hist (r := r ++ l) (by rw [← h,eq,List.append_assoc,List.cons_append])

namespace Scheme

variable {g : Scheme A z} {q : Marking}
    {τ : ℝ} {H : Scene ℕ} {p : Pending} {N : ℕ}

theorem past (g : Scheme A z) (prev : A.tracker.Prefix 1 n t x F s)
    (sub : x.log <+: z.log) (hi : i ≤ x.size) : g.d.time i ≤ t := by
  cases i with
  | zero => exact (prev.clock zero_le_one).1
  | succ j =>
    have earlier := sub.filter physical
    have hm : j < x.size := hi
    have hz : j < z.size := hm.trans_le earlier.length_le
    change (g.reel.tape.diagram _ _).time (j+1) ≤ t
    rw [g.reel.tape.time hz]
    exact (congrArg Ticket.time (earlier.getElem hm)).symm.trans_le
      ((Clock.prefix_history prev).past _ (List.mem_filter.mp (List.getElem_mem hm)).1)

theorem earlier (g : Scheme A z) (final : A.tracker.Prefix 1 N τ z H p)
    (prev : A.tracker.Prefix 1 n t x F s) (sub : x.log <+: z.log)
    (he : e ∈ mixed x) :
    mixedRow z e ≤ x.size ∧
    (mixedRow z e = x.size → (rayStamp z e g.d).offset ∈ Icc 0 (t-g.d.time x.size)) := by
  have hist := Clock.prefix_history prev
  have endHist := Clock.prefix_history final
  have r : mixedRow z e = mixedRow x e := by
    rw [mixedRow,mixedRow,prior_sub endHist hist sub he]
  refine ⟨r.trans_le (row_le hist he),?_⟩
  intro eq
  have mem := (sub.filter (fun v => !v.physical)).subset he
  have fit := rayStamp_fits endHist mem g.reel.tape (g.reel.stages g.init) (fun _ _ => [])
  refine ⟨fit.1,?_⟩
  rw [rayStamp,eq]
  exact sub_le_sub (hist.past _ (List.mem_filter.mp he).1) le_rfl

def continueAt (q : Marking) (n : ℕ) (l : List Lane) : Marking :=
  {q with row := Function.update q.row n l}

/-- Extending the paths past the current clock leaves every earlier
reading, including all the mixed partners, exactly as before. -/
theorem Tables.fly (h : g.Tables q x t) (final : A.tracker.Prefix 1 N τ z H p)
    (prev : A.tracker.Prefix 1 n t x F ∅) (sub : x.log <+: z.log)
    {l : List Lane} (ext : Extends (t-g.d.time x.size) (q.row x.size) l)
    (bound : Bound g.band q.family (g.count x.size) (t+δ-g.d.time x.size) l) :
    g.Tables (continueAt q x.size l) x (t+δ) := by
  let q' := continueAt q x.size l
  have fixed (i : ℕ) (ne : i ≠ x.size) : q'.row i = q.row i :=
    Function.update_of_ne ne _ _
  have same (i : ℕ) (a : ℝ) (ok : i = x.size → a ∈ Icc 0 (t-g.d.time x.size)) :
      sample a (q'.row i) = sample a (q.row i) := by
    by_cases eq : i = x.size
    · subst i
      simpa only [q',continueAt,Function.update_self] using ext a (ok rfl)
    rw [fixed i eq]
  have zero (i : ℕ) := same i 0 fun _ => ⟨le_rfl,sub_nonneg.mpr (g.past prev sub le_rfl)⟩
  change g.Tables q' x (t+δ)
  refine ⟨by rw [zero,h.initial],?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl|lt
    · rw [TurnCount.span,ite_eq_left rfl]
      simpa only [q',continueAt,Function.update_self] using bound
    have b := h.bound i hi
    rw [TurnCount.span,ite_eq_right lt.ne] at b ⊢
    rw [fixed _ lt.ne]
    exact b
  · intro i hi k
    rw [zero]
    exact h.launch i hi k
  · intro i hi lt k
    rw [fixed _ lt.ne]
    exact h.arrive i hi lt k
  · intro i hi
    unfold onSite
    rw [fixed _ hi.ne,zero]
    exact h.sites i hi
  intro i hi
  dsimp only [witness,Ticket.rayStamp]
  have atTime := (g.earlier final prev sub (e := (Ticket.mixed x)[i]) (List.getElem_mem hi)).2
  dsimp only [Ticket.rayStamp] at atTime
  rw [same _ _ atTime]
  exact h.mixed i hi

end Scheme
end Cycle.TagRows

end PeriodicEuler
end
end
