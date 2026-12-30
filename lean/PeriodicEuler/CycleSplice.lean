-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.CycleRotate

@[expose] public section
noncomputable section
open Set Metric
open scoped Classical
namespace PeriodicEuler
namespace Cycle
open FreeFlight

variable {G : Gas} {b : State} {c ε δ : ℝ} {F : Scene ℕ} {p : ℕ × ℕ}
  {g f : Data} {new rest : List ℕ} {x v : Speed} {s : Pending} {i j : ℕ}

theorem Entry.Legal.mono {e : Entry} (h : e.Legal G b ε) (le : ε ≤ δ) :
    e.Legal G b δ := by
  rcases e with ⟨l,r,_|⟨a,z⟩⟩
  · exact h
  change InitialFans.Edge G b (2*ε) l (a,z) r at h
  change InitialFans.Edge G b (2*δ) l (a,z) r
  cases h with
  | shock drop eq order jump => exact .shock drop eq order jump
  | rare pos size eq same integral =>
    exact .rare pos (size.trans (by linarith only [le])) eq same integral
  | stationary ne hv hp hs => exact .stationary ne hv hp hs

def insertAt (x : Speed) (p : ℕ × ℕ) (new : List ℕ) : Speed :=
  fun i => if i ∈ new then x p.1 else x i

theorem Chain.head {a z : State} (h : Chain f a (i::rest) z) :
    a = (f i).left ∧ Chain f (f i).right rest z := by
  cases h with
  | cons t => exact ⟨rfl,t⟩

namespace Packet

variable (h : Packet G b c δ F f p g new)
include h

theorem old (hi : i ∈ F.labels) : i ∉ new := fun hm => h.fresh i hm hi

theorem local_result (hit : F.Incoming p) :
    F.Local (result G c F p g new) (F.site p.1 0) := by
  constructor
  · intro i hi away
    have first : i ≠ p.1 := by rintro rfl; exact away rfl
    have second : i ≠ p.2 := by rintro rfl; exact away hit.same
    refine ⟨Finset.mem_union_left _ (Finset.mem_erase.mpr
      ⟨second,Finset.mem_erase.mpr ⟨first,hi⟩⟩),?_⟩
    simp [result,replace,h.old hi]
  · intro i hi away
    rcases Finset.mem_union.mp hi with orig | added
    · have mem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase orig)
      exact ⟨mem,by simp [result,replace,h.old mem]⟩
    exact (away (by simp [result,replace,List.mem_toFinset.mp added])).elim

theorem inserted (pending : F.Pending s) :
    new.Pairwise (Before (nominal G c (splice f g new)) (insertAt x p new) (s.erase p)) := by
  refine h.ordered.imp_of_mem ?_
  intro i j hi hj order
  have absent : (j,i) ∉ s.erase p := fun hm =>
    h.fresh j hj (pending.incoming _ (Finset.mem_of_mem_erase hm)).left
  have e : nominal G c (splice f g new) i < nominal G c (splice f g new) j := by
    simpa only [nominal,splice,ite_eq_left hi,ite_eq_left hj] using order
  refine ⟨?_,?_,fun _ => .inr ⟨absent,e⟩,?_⟩ <;> simp [insertAt,hi,hj]

variable (cut : Order F (nominal G c f) s x (p.1::p.2::rest))
include cut

omit h in
theorem remainder (hi : i ∈ rest) :
    i ∈ F.labels ∧ i ≠ p.1 ∧ i ≠ p.2 := by
  have nodup := cut.unique
  simp only [List.nodup_cons,List.mem_cons,not_or] at nodup
  exact ⟨by rw [← cut.labels,List.mem_toFinset]; simp [hi],
    fun eq => nodup.1.2 (eq ▸ hi),fun eq => nodup.2.1 (eq ▸ hi)⟩

theorem retained :
    rest.Pairwise (Before (nominal G c (splice f g new)) (insertAt x p new) (s.erase p)) := by
  have pairs := (List.pairwise_cons.mp (List.pairwise_cons.mp cut.pairs).2).2
  refine pairs.imp_of_mem ?_
  intro i j hi hj old
  obtain ⟨mem,ne,_⟩ := remainder cut hi
  obtain ⟨mem',ne',_⟩ := remainder cut hj
  have ij : (i,j) ≠ p := fun eq => ne (congrArg Prod.fst eq)
  have ji : (j,i) ≠ p := fun eq => ne' (congrArg Prod.fst eq)
  have hi' := h.old mem
  have hj' := h.old mem'
  have keep : Tied (nominal G c (splice f g new)) (s.erase p) i j ↔
      Tied (nominal G c f) s i j := by
    simp [Tied,Finset.mem_erase,ij,ji,nominal,splice,hi',hj']
  have rev : Tied (nominal G c (splice f g new)) (s.erase p) j i ↔
      Tied (nominal G c f) s j i := by
    simp [Tied,Finset.mem_erase,ij,ji,nominal,splice,hi',hj']
  constructor <;> simp only [insertAt,ite_eq_right hi',ite_eq_right hj',keep,rev]
  · exact old.left
  · exact old.right
  · exact old.tie
  exact old.seam

theorem between (hit : F.Incoming p) (hi : i ∈ new) (hj : j ∈ rest) :
    Before (nominal G c (splice f g new)) (insertAt x p new) (s.erase p) i j := by
  obtain ⟨mem,ne,ne'⟩ := remainder cut hj
  have neq : F.site j 0 ≠ F.site p.1 0 := fun eq => (hit.only _ mem eq).elim ne ne'
  have hz := cut.site j (by simp [hj])
  have hp := cut.site p.1 List.mem_cons_self
  have diff : Int.fract (x j) ≠ Int.fract (x p.1) := by rwa [hz,hp]
  have ord := (List.pairwise_cons.mp cut.pairs).1 j (by simp [hj])
  constructor <;> simp only [insertAt,ite_eq_left hi,ite_eq_right (h.old mem)]
  · exact ord.left
  · exact ord.right
  · exact fun eq => (diff (by rw [eq])).elim
  exact fun eq => (diff (by rw [eq,Int.fract_add_one])).elim

theorem spliceOrder (pending : F.Pending s) (hit : F.Incoming p) :
    Order (result G c F p g new) (nominal G c (splice f g new)) (s.erase p)
      (insertAt x p new) (new ++ rest) := by
  constructor
  · refine List.nodup_append.mpr ⟨h.unique,(List.nodup_cons.mp (List.nodup_cons.mp
      cut.unique).2).2,?_⟩
    intro i hi j hj he
    subst j
    exact h.old (remainder cut hj).1 hi
  · ext i
    rw [List.mem_toFinset,List.mem_append]
    simp only [result,replace,Finset.mem_union,Finset.mem_erase,List.mem_toFinset]
    have mem : i ∈ F.labels ↔ i = p.1 ∨ i = p.2 ∨ i ∈ rest := by
      rw [← cut.labels,List.mem_toFinset,List.mem_cons,List.mem_cons]
    have old : i ∈ rest ↔ i ≠ p.2 ∧ i ≠ p.1 ∧ i ∈ F.labels := by
      constructor
      · intro hi
        obtain ⟨m,e,e'⟩ := remainder cut hi
        exact ⟨e',e,m⟩
      rintro ⟨e,e',m⟩
      exact ((mem.mp m).resolve_left e').resolve_left e
    rw [old,or_comm]
  · intro i hi
    have old : Int.fract (x i) = F.site i 0 ∨ i ∈ new := by
      rcases List.mem_append.mp hi with hnew | hrest
      · exact .inr hnew
      exact .inl (cut.site _ (by simp [hrest]))
    by_cases isNew : i ∈ new
    · simpa only [insertAt,Scene.site_zero,result,replace,ite_eq_left isNew] using
        cut.site p.1 List.mem_cons_self
    simpa only [insertAt,Scene.site_zero,result,replace,ite_eq_right isNew] using old.resolve_right isNew
  exact List.pairwise_append.mpr ⟨h.inserted pending,h.retained cut,
    fun _ hi _ hj => h.between cut hit hi hj⟩


theorem spliceChain
    (chain : Chain f (f p.1).left (p.1::p.2::rest) (f p.1).left) :
    Chain (splice f g new) (f p.1).left (new ++ rest) (f p.1).left := by
  have second := chain.head.2.head.2
  exact (h.chain.congr (g := splice f g new) (fun i hi => ite_eq_left hi)).append
    (second.congr fun i hi => ite_eq_right (h.old (remainder cut hi).1))

theorem update (pending : F.Pending s) (hit : F.Incoming p)
    (chain : Chain f (f p.1).left (p.1::p.2::rest) (f p.1).left)
    (row : StateRow G b c ε F s f) (le : ε ≤ δ) :
    StateRow G b c δ (result G c F p g new) (s.erase p) (splice f g new) := by
  refine ⟨⟨_,_,_,h.spliceOrder cut pending hit,h.spliceChain cut chain⟩,?_,?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with old | add
    · have mem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase old)
      rw [splice,ite_eq_right (h.old mem)]
      exact (row.legal i mem).mono le
    have mem := List.mem_toFinset.mp add
    rw [splice,ite_eq_left mem]
    exact h.legal _ mem
  intro i hi
  rcases Finset.mem_union.mp hi with old | add
  · have mem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase old)
    simpa only [splice,result,replace,ite_eq_right (h.old mem)] using row.strength i mem
  simp only [result,replace,splice,ite_eq_left (List.mem_toFinset.mp add)]

omit cut in
theorem region {Ω : Set State} (inside : Inside Ω F f)
    (stay : ∀ i ∈ new, (g i).left ∈ Ω ∧ (g i).right ∈ Ω) :
    Inside Ω (result G c F p g new) (splice f g new) := by
  intro i hi
  rcases Finset.mem_union.mp hi with old | add
  · have mem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase old)
    rw [splice,ite_eq_right (h.old mem)]
    exact inside _ mem
  have mem := List.mem_toFinset.mp add
  rw [splice,ite_eq_left mem]
  exact stay _ mem



omit cut in
/-- A replacement may be performed at any one site of a simultaneous
group, without disturbing the other sites or their incoming order.
No cut at a distinguished position is required. -/
theorem at_site (pending : F.Pending s) (member : p ∈ s)
    (row : StateRow G b c ε F s f) (le : ε ≤ δ) :
    let H := result G c F p g new
    F.Local H (F.site p.1 0) ∧ H.Pending (s.erase p) ∧
      StateRow G b c δ H (s.erase p) (splice f g new) := by
  have hit := pending.incoming _ member
  obtain ⟨x,l,ord,_,chain⟩ := row.cyclic.cut pending member
  have loc := h.local_result hit
  exact ⟨loc,pending.erase member loc,h.update ord pending hit chain row le⟩


end Packet
end Cycle
end PeriodicEuler
end
end
