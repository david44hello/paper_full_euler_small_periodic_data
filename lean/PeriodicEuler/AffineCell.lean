-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Width

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace PeriodicEuler

private theorem affine_coefficients_unique {f : ℝ → ℝ} {x a v c w : ℝ}
    (h₁ : f =ᶠ[𝓝 x] (fun u => a + v * u))
    (h₂ : f =ᶠ[𝓝 x] (fun u => c + w * u)) :
    a = c ∧ v = w := by
  have h : {u : ℝ | a + v * u = c + w * u} ∈ 𝓝 x :=
    h₁.symm.trans h₂
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp h
  have hx : a + v * x = c + w * x := mem_of_mem_nhds h
  have hball : x + ε / 2 ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq,
      abs_of_pos (by linarith : 0 < x + ε / 2 - x)]
    linarith
  have hy : a + v * (x + ε / 2) = c + w * (x + ε / 2) :=
    hs hball
  have he : (v - w) * ε = 0 := by
    linear_combination 2 * hy - 2 * hx
  have hv : v = w :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hε.ne')
  rw [hv] at hx
  exact ⟨add_right_cancel hx, hv⟩

private def affineLocus (f : ℝ → ℝ) (a v : ℝ) : Set ℝ :=
  {x | f =ᶠ[𝓝 x] (fun u => a + v * u)}

private theorem affineLocus_open (f : ℝ → ℝ) (a v : ℝ) :
    IsOpen (affineLocus f a v) := by
  have he : affineLocus f a v = interior {u : ℝ | f u = a + v * u} := by
    apply Set.ext
    intro x
    exact mem_interior_iff_mem_nhds.symm
  rw [he]
  exact isOpen_interior

private theorem affine_on_open_cell {s b : ℝ} {f : ℝ → ℝ}
    (lt : s < b)
    (loc : ∀ t ∈ Ioo s b, ∃ a v : ℝ, f =ᶠ[𝓝 t] (fun u => a + v * u)) :
    ∃ a v : ℝ, EqOn f (fun u => a + v * u) (Ioo s b) := by
  obtain ⟨t, hst, htb⟩ := exists_between lt
  have ht : t ∈ Ioo s b := ⟨hst, htb⟩
  obtain ⟨a, v, hav⟩ := loc t ht
  have htU : t ∈ affineLocus f a v := hav
  have hcover :
      Ioo s b ⊆ affineLocus f a v ∪ interior (affineLocus f a v)ᶜ := by
    intro x hx
    by_cases hxU : x ∈ affineLocus f a v
    · exact Or.inl hxU
    · refine Or.inr (mem_interior_iff_mem_nhds.mpr ?_)
      obtain ⟨c, w, hcw⟩ := loc x hx
      have hxW : x ∈ affineLocus f c w := hcw
      refine Filter.mem_of_superset ((affineLocus_open f c w).mem_nhds hxW) ?_
      intro y hy
      show y ∉ affineLocus f a v
      intro hyU
      have hy₁ : f =ᶠ[𝓝 y] (fun u => c + w * u) := hy
      have hy₂ : f =ᶠ[𝓝 y] (fun u => a + v * u) := hyU
      obtain ⟨hc, hw⟩ := affine_coefficients_unique hy₁ hy₂
      rw [hc, hw] at hxW
      exact hxU hxW
  have hconn : IsPreconnected (Ioo s b) := isPreconnected_Ioo
  have hsub : Ioo s b ⊆ affineLocus f a v := by
    intro x hx
    by_contra hn
    have hxV : x ∈ interior (affineLocus f a v)ᶜ :=
      Or.resolve_left (hcover hx) hn
    obtain ⟨y, hy⟩ :=
      hconn (affineLocus f a v) (interior (affineLocus f a v)ᶜ)
        (affineLocus_open f a v) isOpen_interior hcover
        ⟨t, ht, htU⟩ ⟨x, hx, hxV⟩
    simp only [Set.mem_inter_iff] at hy
    have hyN : y ∉ affineLocus f a v := interior_subset hy.2.2
    exact hyN hy.2.1
  refine ⟨a, v, ?_⟩
  intro x hx
  have hlocal : f =ᶠ[𝓝 x] (fun u => a + v * u) := hsub hx
  exact hlocal.eq_of_nhds

theorem Width.affine_on_cell {s b : ℝ} {f : ℝ → ℝ}
    (lt : s < b) (cts : ContinuousOn f (Icc s b))
    (loc : ∀ t ∈ Ioo s b, ∃ a v : ℝ, f =ᶠ[𝓝 t] (fun u => a + v * u)) :
    ∃ a v : ℝ, EqOn f (fun u => a + v * u) (Icc s b) := by
  obtain ⟨a, v, hav⟩ := affine_on_open_cell lt loc
  refine ⟨a, v, ?_⟩
  intro x hx
  have hxcl : x ∈ closure (Ioo s b) := by
    rw [closure_Ioo lt.ne]
    exact hx
  have : NeBot (𝓝[Ioo s b] x) :=
    mem_closure_iff_nhdsWithin_neBot.mp hxcl
  have hfg : f =ᶠ[𝓝[Ioo s b] x] (fun u => a + v * u) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hav hy
  have hf : Tendsto f (𝓝[Ioo s b] x) (𝓝 (f x)) :=
    (cts x hx).mono (show Ioo s b ⊆ Icc s b from
      fun _ hy => ⟨hy.1.le, hy.2.le⟩)
  have hcont : Continuous (fun u : ℝ => a + v * u) := by
    fun_prop
  have hg : Tendsto (fun u : ℝ => a + v * u)
      (𝓝[Ioo s b] x) (𝓝 (a + v * x)) :=
    hcont.continuousWithinAt
  exact tendsto_nhds_unique (hf.congr' hfg) hg

end PeriodicEuler
end
end
