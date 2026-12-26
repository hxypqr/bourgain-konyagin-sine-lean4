import Mathlib

noncomputable section
namespace Sine

def g (d : ℝ) := 1 - Real.cos d + (1 - Real.cos (2*d))/2

def h (d : ℝ) := Real.sin d * (1 - Real.cos d)

theorem g_nonneg (d : ℝ) : 0 ≤ g d := by
  unfold g
  linarith [Real.cos_le_one d,Real.cos_le_one (2*d)]

theorem g_le (d : ℝ) : g d ≤ 2*d^2 := by
  unfold g
  nlinarith [@Real.one_sub_sq_div_two_le_cos d, @Real.one_sub_sq_div_two_le_cos (2*d)]

theorem abs_h_le (d : ℝ) : |h d| ≤ g d := by
  unfold h g
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one d))]
  have h1 := mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one d)) (Real.abs_sin_le_one d)
  linarith [Real.cos_le_one (2*d)]
end Sine
