-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.WindowIntegrals
public import PeriodicEuler.PeriodicSolution
public import PeriodicEuler.RestartTail

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace PeriodicEuler

variable {G : Gas} {U : Flow} {s t T : ℝ} {φ f q : ScalarField}

def Box (f : ScalarField) (T : ℝ) :=
  IntegrableOn (Function.uncurry f) (Icc 0 T ×ˢ Icc (0:ℝ) 1)

theorem Box.join (hs : 0 ≤ s) (ht : 0 ≤ t) (h : Box f s) (h' : Box (shift f s) t) :
    Box f (s+t) := by
  have hshift : IntegrableOn (Function.uncurry f) (Icc s (s+t) ×ˢ Icc (0:ℝ) 1) := by
    rw [← MeasurePreserving.integrableOn_comp_preimage
        (measurePreserving_add_left volume (s,(0:ℝ))) (Homeomorph.addLeft (s,(0:ℝ))).measurableEmbedding]
    have he : (fun x : ℝ × ℝ => (s,0) + x) ⁻¹' (Icc s (s+t) ×ˢ Icc (0:ℝ) 1) =
        Icc 0 t ×ˢ Icc (0:ℝ) 1 := by
      ext ⟨x,y⟩
      simp only [Set.mem_preimage,Set.mem_prod,Set.mem_Icc,Prod.fst_add,Prod.snd_add,zero_add,
        le_add_iff_nonneg_right,add_le_add_iff_left]
    rw [he]
    simpa only [Box,Function.comp_def,Function.uncurry,Prod.fst_add,Prod.snd_add,zero_add,shift]
      using! h'
  unfold Box
  rw [← Icc_union_Icc_eq_Icc hs (le_add_of_nonneg_right ht),union_prod]
  exact IntegrableOn.union h hshift

theorem LocalFields.join (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : LocalFields G U s) (h' : LocalFields G (shift U s) t) : LocalFields G U (s+t) := by
  intro g hg
  refine ⟨Box.join (f := field U g) hs ht (h g hg).1 (h' g hg).1, ?_⟩
  rintro r ⟨hr,hr'⟩
  rcases le_total r s with hle | hle
  · exact (h g hg).2 r ⟨hr,hle⟩
  · have hh := (h' g hg).2 (r-s) ⟨by linarith,by linarith⟩
    have he : field (shift U s) g (r-s) = field U g r := by funext x; simp [field,shift]
    rwa [he] at hh

theorem Test.shifted (h : Test φ) (s : ℝ) : Test (shift φ s) := by
  refine ⟨?_,fun t => h.2 _⟩
  have hs : ContDiff ℝ 1 (fun x : ℝ × ℝ => (s+x.1,x.2)) := by fun_prop
  exact h.1.comp hs

def weightedTime (f ψ : ScalarField) : ScalarField := fun r x => f r x * deriv (fun z => ψ z x) r
def weightedSpace (q ψ : ScalarField) : ScalarField := fun r x => q r x * deriv (ψ r) x

def iterated (g : ScalarField) (T : ℝ) := ∫ r in (0:ℝ)..T, ∫ x in (0:ℝ)..1, g r x

theorem Box.iterable (b : Box f T) (ht : 0 ≤ T) :
    IntervalIntegrable (fun r => ∫ x in (0:ℝ)..1, f r x) volume 0 T := by
  rw [Box, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at b
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact b.integral_prod_left

theorem iterated_eq (ht : 0 ≤ T) (b : Box f T) (h : Test φ) :
    weakIntegral f q φ T = iterated (weightedTime f φ) T + iterated (weightedSpace q φ) T := by
  have hw : Box (weightedTime f φ) T := (WeakPeriod.integrableOn_mul_derivs b h.1).1
  rw [Box, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hw
  unfold weakIntegral iterated weightedTime weightedSpace
  congr 1
  simp_rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  exact (integral_integral_swap hw).symm

theorem iterated_join (hs : 0 ≤ s) (ht : 0 ≤ t) (b : Box f (s+t)) :
    iterated f (s+t) = iterated f s + iterated (shift f s) t := by
  have hi := b.iterable (add_nonneg hs ht)
  have hst := le_add_of_nonneg_right (a := s) ht
  have h₁ := hi.mono_set (show uIcc 0 s ⊆ uIcc 0 (s+t) by
    rw [uIcc_of_le hs,uIcc_of_le (add_nonneg hs ht)]
    exact Icc_subset_Icc le_rfl hst)
  have h₂ := hi.mono_set (show uIcc s (s+t) ⊆ uIcc 0 (s+t) by
    rw [uIcc_of_le hst,uIcc_of_le (add_nonneg hs ht)]
    exact Icc_subset_Icc hs le_rfl)
  unfold iterated
  rw [←intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have hshift := intervalIntegral.integral_comp_add_left
    (a := (0:ℝ)) (b := t) (fun r => ∫ x in (0:ℝ)..1, f r x) s
  simp only [add_zero] at hshift
  exact congrArg (_ + ·) hshift.symm

theorem weak_join (hs : 0 ≤ s) (ht : 0 ≤ t) (b : Box f s) (b' : Box (shift f s) t)
    (hq : Box q (s+t)) (h : Test φ) :
    weakIntegral f q φ (s+t) = weakIntegral f q φ s +
      weakIntegral (shift f s) (shift q s) (shift φ s) t := by
  have hf := Box.join hs ht b b'
  have hb : Box (weightedTime f φ) (s+t) := (WeakPeriod.integrableOn_mul_derivs hf h.1).1
  have hq' : Box (weightedSpace q φ) (s+t) := (WeakPeriod.integrableOn_mul_derivs hq h.1).2
  have he : weightedTime (shift f s) (shift φ s) = shift (weightedTime f φ) s := by
    funext r x
    simp only [weightedTime,shift]
    rw [deriv_comp_const_add (fun z => φ z x) s r]
  rw [iterated_eq (add_nonneg hs ht) hf h, iterated_eq hs b h,
    iterated_eq ht b' (h.shifted s),iterated_join hs ht hb, iterated_join hs ht hq', he]
  exact add_add_add_comm _ _ _ _

theorem Conserves.join (hs : 0 ≤ s) (ht : 0 ≤ t) (b : Box f s) (b' : Box (shift f s) t)
    (hq : Box q (s+t)) (law : Conserves f q s) (law' : Conserves (shift f s) (shift q s) t) :
    Conserves f q (s+t) := by
  intro ψ hψ
  rw [weak_join hs ht b b' hq hψ, ←law ψ hψ, ←law' _ (hψ.shifted s)]
  simp only [pairing,shift,add_zero]
  ring


theorem RegularTime.join (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : RegularTime G U s) (h' : RegularTime G (shift U s) t) :
    RegularTime G U (s+t) := by
  have hi := LocalFields.join hs ht h.2.2.1 h'.2.2.1
  refine ⟨h'.1,h'.2.1,hi,?_⟩
  obtain ⟨hv,hu,he,hS⟩ := h.2.2.2
  obtain ⟨hv',hu',he',hS'⟩ := h'.2.2.2
  have vel : Box (field U velocity) (s+t) := (hi _ (by simp)).1
  have neg : Box (field U (fun z => -velocity z)) (s+t) := Integrable.neg vel
  refine ⟨Conserves.join hs ht (h.2.2.1 G.volumeAt (by simp)).1
      (h'.2.2.1 G.volumeAt (by simp)).1 neg hv hv',
    Conserves.join hs ht (h.2.2.1 velocity (by simp)).1
      (h'.2.2.1 velocity (by simp)).1 (hi pressure (by simp)).1 hu hu',
    Conserves.join hs ht (h.2.2.1 G.energyAt (by simp)).1
      (h'.2.2.1 G.energyAt (by simp)).1 (hi (fun z => pressure z * velocity z) (by simp)).1 he he',
    ?_⟩
  intro ψ hψ hn
  have h₁ := hS ψ hψ hn
  have h₂ := hS' (shift ψ s) (hψ.shifted s) (fun r => hn (s+r))
  rw [weak_join (f := field U entropy) (q := fun _ _ => 0) hs ht
    (h.2.2.1 entropy (by simp)).1 (h'.2.2.1 entropy (by simp)).1
    (show Box (fun _ _ => 0) (s+t) from integrable_zero _ _ _) hψ]
  apply (add_le_add h₁ h₂).trans
  simp only [pairing,field,shift,add_zero]
  exact le_of_eq (by ring)

end PeriodicEuler
end
end
