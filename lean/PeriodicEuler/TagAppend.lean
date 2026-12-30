-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagPlan

@[expose] public section
noncomputable section
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight PrefixLink.CrossingGeometry Crossings
open Finiteness TransverseGeneration LocalGeneration

namespace TagRows

/-- Record one physical edit, retaining the indices of all mixed partners. -/
def push (q : Marking) (i : ℕ) (fam : Names) (parents : ℕ × ℕ) (output : List Lane) :
    Marking where
  family := fam
  parents := Function.update q.parents i parents
  row := Function.update q.row (i+1) output
  partner := q.partner

variable {d : Diagram} {ε : ℝ} {q r : Marking} {i j : ℕ}
    {fam : Names} {parents : ℕ × ℕ} {output : List Lane}

theorem push_row (hj : j ≤ i) : (push q i fam parents output).row j = q.row j :=
  Function.update_of_ne (Nat.lt_succ_of_le hj).ne _ _

theorem gen_succ (d : Diagram) (ε : ℝ) (q : Marking) (i : ℕ) :
    gen d ε q (i+1) = (tags d ε q i).assign (gen d ε q i) ε (d.event i) := by
  rw [gen, BornTags.History.gen]
  rfl

/-- The generation table before event i uses only earlier parent pairs. -/
theorem gen_congr (agree : ∀ j < i, q.parents j = r.parents j) :
    gen d ε q i = gen d ε r i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [gen_succ, gen_succ, ih (fun j hj => agree j (Nat.lt_succ_of_lt hj))]
    simp only [tags, agree i (Nat.lt_succ_self i)]

theorem gen_push (hj : j ≤ i) :
    gen d ε (push q i fam parents output) j = gen d ε q j :=
  gen_congr fun _ hk => Function.update_of_ne (hk.trans_le hj).ne _ _

private theorem onSite_push (hj : j < i) (site : onSite d q ε j) :
    onSite d (push q i fam parents output) ε j := by
  have eq : tags d ε (push q i fam parents output) j = tags d ε q j := by
    simp only [tags, push, Function.update_of_ne hj.ne]
  simpa only [onSite, push_row hj.le, push_row (Nat.succ_le_of_lt hj), eq, gen_push hj.le]
    using site

namespace Bound
variable {b : Band} {f : Names} {N M : ℕ} {T s : ℝ} {l : List Lane}

theorem sample_lt (h : Bound b f N T l) {a : Mark} (ha : a ∈ sample s l) : a.1 < N := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
  exact h.limit v hv

theorem project_congr (h : Bound b f N T l) (agree : ∀ j < N, fam j = f j) (s : ℝ)
    (k : Family) : project (sample s l) fam k = project (sample s l) f k := by
  unfold project
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  intro a ha
  rw [agree _ (h.sample_lt ha)]

private theorem extend (h : Bound b f N T l) (more : N ≤ M)
    (agree : ∀ j < N, fam j = f j) : Bound b fam M T l := by
  refine ⟨fun a ha => (h.limit a ha).trans_le more, ?_⟩
  intro a ha
  rw [agree _ (h.limit a ha)]
  exact h.moves a ha

end Bound

private theorem span_succ {t : ℝ} (clock : d.time (i+1) = t) (hj : j ≤ i) :
    TurnCount.span d (i+1) t j = TurnCount.span d i t j := by
  rw [TurnCount.span, ite_eq_right (Nat.lt_succ_of_le hj).ne, TurnCount.span]
  rcases hj.eq_or_lt with rfl | lt
  · rw [ite_eq_left rfl, Diagram.dt, clock]
  · rw [ite_eq_right lt.ne]

namespace Scheme

variable {G : Gas} {base : State} {m : GasSolver G base}
    {A : Clock m} {z x y : Memory} {g : Scheme A z} {t : ℝ}

/-- Close the current flight and open the next row at the same clock time.
Arrival uses the old family table. The label bound on the old rows also
keeps every earlier mixed witness valid under the new family table. -/
theorem Tables.append (h : g.Tables q x t)
    (count : y.size = x.size + 1) (mixedEq : Ticket.mixed y = Ticket.mixed x)
    (index : x.size < z.size) (clock : g.d.time (x.size+1) = t)
    (mixedRows : ∀ e ∈ Ticket.mixed x, Ticket.mixedRow z e ≤ x.size)
    (agree : ∀ j < g.count x.size, fam j = q.family j)
    (site : onSite g.d (push q x.size fam parents output) A.ε x.size)
    (bound : Bound g.band fam (g.count (x.size+1)) 0 output)
    (launch : ∀ k, List.IsRotated ((g.d.stage (x.size+1) k).map Front.rep)
      (project (sample 0 output) fam k))
    (arrive : ∀ k, List.IsRotated (project (sample (g.d.dt x.size) (q.row x.size)) q.family k)
      (((g.reel.cut x.size index).inputs k).map Front.rep)) :
    g.Tables (push q x.size fam parents output) y t := by
  let q' := push q x.size fam parents output
  have keep (j : ℕ) (hj : j ≤ x.size) : q'.row j = q.row j := push_row hj
  have proj (j : ℕ) (hj : j ≤ x.size) (s : ℝ) (k : Family) :
      project (sample s (q'.row j)) q'.family k = project (sample s (q.row j)) q.family k := by
    rw [keep j hj]
    exact (h.bound j hj).project_congr agree s k
  have more : g.count x.size ≤ g.count (x.size+1) := by
    unfold Scheme.count markCount
    rw [BornTags.History.pointer]
    exact Nat.le_add_right _ _
  change g.Tables q' y t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [keep 0 (Nat.zero_le _)]
    exact h.initial
  · rw [count]
    intro j hj
    rcases hj.eq_or_lt with rfl | lt
    · rw [TurnCount.span, ite_eq_left rfl, clock, sub_self]
      simpa only [q', push, Function.update_self] using bound
    · have le := Nat.le_of_lt_succ lt
      rw [keep j le, span_succ clock le]
      exact (h.bound j le).extend more agree
  · rw [count]
    intro j hj k
    rcases hj.eq_or_lt with rfl | lt
    · simpa only [q', push, Function.update_self] using launch k
    · have le := Nat.le_of_lt_succ lt
      rw [proj j le]
      exact h.launch j le k
  · intro j hj lt k
    rw [count] at lt
    have le := Nat.le_of_lt_succ lt
    rw [proj j le]
    rcases le.eq_or_lt with rfl | old
    · exact arrive k
    · exact h.arrive j hj old k
  · rw [count]
    intro j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | old
    · exact site
    · exact onSite_push old (h.sites j old)
  · rw [mixedEq]
    intro j hj
    have le : (Ticket.rayStamp z (Ticket.mixed x)[j] g.d).row ≤ x.size :=
      mixedRows _ (List.getElem_mem hj)
    obtain ⟨a, ha, partner, location, kind⟩ := h.mixed j hj
    refine ⟨a, ?_, partner, location, ?_⟩
    · rw [keep _ le]
      exact ha
    · simpa only [q', push, agree _ ((h.bound _ le).sample_lt ha)] using kind

end Scheme
end TagRows
end Cycle

end PeriodicEuler
end
end
