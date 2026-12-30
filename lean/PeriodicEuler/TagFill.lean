-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.TagRows

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

open PeriodicEuler.Cycle PeriodicEuler.Cycle.TagRows FreeFlight PrefixLink.CrossingGeometry
open Finiteness TransverseGeneration Crossings
open scoped Classical

private theorem tag_family_none {f : Data} {i : ℕ} {l : List ℕ}
    (hi : (f i).kind = none) (k : Family) :
    Cycle.Physical.family f (i :: l) k = Cycle.Physical.family f l k := by
  simp [Cycle.Physical.family, Cycle.Physical.waves, hi]

private theorem tag_family_some {f : Data} {i : ℕ} {l : List ℕ}
    {a : Family × ℝ} (hi : (f i).kind = some a) (k : Family) :
    Cycle.Physical.family f (i :: l) k =
      if a.1 = k then a.2 :: Cycle.Physical.family f l k
      else Cycle.Physical.family f l k := by
  by_cases hk : a.1 = k
  · subst k
    simp [Cycle.Physical.family, Cycle.Physical.waves, hi]
  · simp [Cycle.Physical.family, Cycle.Physical.waves, hi, hk]

private theorem tag_values_cons (r : Roster) (fam : ℕ → Family)
    (t : ℕ) (x : ℝ) (k : Family) :
    Roster.values ((Multiset.cons (t,x) r).filter (fun z => fam z.1 = k)) =
      if fam t = k then
        Multiset.cons x (Roster.values (r.filter (fun z => fam z.1 = k)))
      else Roster.values (r.filter (fun z => fam z.1 = k)) := by
  by_cases h : fam t = k <;>
    simp [Roster.values, h]

private theorem tag_cancel {x : ℝ} {s t : Multiset ℝ}
    (h : Multiset.cons x s = Multiset.cons x t) : s = t := by
  have h' : ({x} : Multiset ℝ) + s = ({x} : Multiset ℝ) + t := by
    simpa only [Multiset.singleton_add] using h
  exact add_left_cancel h'

private theorem tag_signed_agree {f : Data} {l : List ℕ} {u v : ℕ → ℕ}
    (h : ∀ j ∈ l, u j = v j) : Signed f l u = Signed f l v := by
  unfold Signed
  apply congrArg (fun xs : List (ℕ × ℝ) => (↑xs : Roster))
  induction l with
  | nil => rfl
  | cons i l ih =>
    have he := h i (by simp)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    simp only [List.filterMap_cons, he, ht]

private theorem tag_signed_cons {f : Data} {i : ℕ} {l : List ℕ}
    {a : Family × ℝ} (hi : (f i).kind = some a) (id : ℕ → ℕ) :
    Signed f (i :: l) id = Multiset.cons (id i,a.2) (Signed f l id) := by
  simp [Signed, hi]

theorem Cycle.TagRows.assign {f : Data} {l : List ℕ} (nd : l.Nodup) (r : Roster)
    (fam : ℕ → Family) (matchRow : ∀ k : Family,
      Roster.values (r.filter (fun z => fam z.1 = k)) = ↑(Cycle.Physical.family f l k)) :
    ∃ id : ℕ → ℕ, Located f l id fam ∧ Signed f l id = r := by
  induction l generalizing r with
  | nil =>
    refine ⟨fun _ => 0, by simp [Located], ?_⟩
    revert matchRow
    refine Multiset.induction_on r ?_ ?_
    · intro _
      rfl
    · intro z s _ h
      obtain ⟨t,x⟩ := z
      have hz := h (fam t)
      rw [tag_values_cons, ite_eq_left rfl] at hz
      simp [Cycle.Physical.family, Cycle.Physical.waves] at hz
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp nd
    cases he : (f i).kind with
    | none =>
      have hm : ∀ k : Family,
          Roster.values (r.filter (fun z => fam z.1 = k)) =
            ↑(Cycle.Physical.family f l k) := by
        intro k
        rw [matchRow k, tag_family_none he]
      obtain ⟨id,hloc,hs⟩ := ih hn r hm
      refine ⟨id,?_,?_⟩
      · intro j hj a ha
        rcases List.mem_cons.mp hj with hj | hj
        · subst j
          simp [he] at ha
        · exact hloc j hj a ha
      · simpa [Signed, he] using hs
    | some a =>
      have hm : a.2 ∈ Roster.values (r.filter (fun z => fam z.1 = a.1)) := by
        rw [matchRow a.1, tag_family_some he, ite_eq_left rfl]
        simp
      change a.2 ∈ (r.filter (fun z => fam z.1 = a.1)).map Prod.snd at hm
      obtain ⟨⟨t,x⟩,hz,hx⟩ := Multiset.mem_map.mp hm
      change x = a.2 at hx
      subst x
      obtain ⟨hr,ht⟩ := Multiset.mem_filter.mp hz
      change fam t = a.1 at ht
      obtain ⟨r',hr'⟩ := Multiset.exists_cons_of_mem hr
      subst r
      have hm' : ∀ k : Family,
          Roster.values (r'.filter (fun z => fam z.1 = k)) =
            ↑(Cycle.Physical.family f l k) := by
        intro k
        have h := matchRow k
        rw [tag_values_cons, ht, tag_family_some he] at h
        by_cases hk : a.1 = k
        · rw [ite_eq_left hk, ite_eq_left hk] at h
          apply tag_cancel (x := a.2)
          exact h
        · rwa [ite_eq_right hk, ite_eq_right hk] at h
      obtain ⟨id,hloc,hs⟩ := ih hn r' hm'
      have hu : ∀ j ∈ l, Function.update id i t j = id j := by
        intro j hj
        have hji : j ≠ i := by
          intro hji
          subst j
          exact hi hj
        rw [Function.update_of_ne hji]
      refine ⟨Function.update id i t,?_,?_⟩
      · intro j hj b hb
        rcases List.mem_cons.mp hj with hj | hj
        · subst j
          have hab : a = b := Option.some.inj (he.symm.trans hb)
          subst b
          rw [Function.update_self]
          exact ht
        · rw [hu j hj]
          exact hloc j hj b hb
      · rw [tag_signed_cons he, Function.update_self, tag_signed_agree hu, hs]

end PeriodicEuler
end
end
