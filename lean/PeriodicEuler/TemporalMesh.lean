-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PeriodicEuler.Euler

@[expose] public section
open Filter
open scoped Topology
namespace PeriodicEuler
namespace RectBV

/-- Bisecting every subinterval repeatedly removes the quadratic error
from the bound on an additive increment. -/
theorem remove_quadratic {a b K D : ℝ} {Z : ℝ → ℝ → ℝ} (ab : a ≤ b)
    (add : ∀ x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ b → Z x y + Z y z = Z x z)
    (bound : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      |Z x y| ≤ K * (y - x) + D * (y - x) ^ 2) :
    |Z a b| ≤ K * (b - a) := by
  have mesh (n : ℕ) : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      |Z x y| ≤ K * (y - x) + D / 2 ^ n * (y - x) ^ 2 := by
    induction n with
    | zero => simpa only [pow_zero, div_one] using bound
    | succ n ih =>
      intro x y ax xy yb
      let m := (x + y) / 2
      have xm : x ≤ m := by dsimp [m]; linarith
      have my : m ≤ y := by dsimp [m]; linarith
      calc
        |Z x y| = |Z x m + Z m y| := by rw [add x m y ax xm my yb]
        _ ≤ |Z x m| + |Z m y| := abs_add_le _ _
        _ ≤ _ := add_le_add (ih x m ax xm (my.trans yb)) (ih m y (ax.trans xm) my yb)
        _ = K * (y - x) + D / 2 ^ (n + 1) * (y - x) ^ 2 := by
          dsimp [m]
          rw [pow_succ (2 : ℝ) n, ← div_div]
          ring
  have hD : Tendsto (fun n : ℕ => D / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hlim := (hD.mul_const ((b - a) ^ 2)).const_add (K * (b - a))
  rw [zero_mul, add_zero] at hlim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => mesh n a b le_rfl ab le_rfl

end RectBV
end PeriodicEuler
end
