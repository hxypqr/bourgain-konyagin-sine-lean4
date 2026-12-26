import Sine.BalanceDef

/-! # From the dyadic tradeoff to the two-thirds exponent -/

noncomputable section
namespace Sine
open Real

lemma balance_cube {N D M c C r : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hd : D ≤ π*M)
    (h : c*N*exp (-C*r) ≤ M*sqrt D) :
    (c^2/π)^((1:ℝ)/3) * N^((2:ℝ)/3) * exp (-(2*C/3)*r) ≤ M := by
  have he : (exp (-(2*C/3)*r))^3 = (exp (-C*r))^2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h₁ : ((c^2/π)^((1:ℝ)/3))^3 = c^2/π := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h₂ : (N^((2:ℝ)/3))^3 = N^2 := by
    rw [← Real.rpow_mul_natCast hN]
    norm_num
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow M, sq_sqrt hD] at hs
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hM
  rw [mul_pow, mul_pow, he,h₁,h₂]
  calc
    _ = (c*N*exp (-C*r))^2/π := by ring
    _ ≤ (M^2*(π*M))/π := div_le_div_of_nonneg_right
      (hs.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))) pi_pos.le
    _ = _ := by field_simp

lemma balance_epsilon {N : ℕ} (hN : 1 ≤ N) {C k c r δ M : ℝ} (hc : 0 ≤ c)
    (hk : k*(N:ℝ)^(-δ) ≤ exp (-C*loss N))
    (h : c*(N:ℝ)^r*exp (-C*loss N) ≤ M) :
    c*k*(N:ℝ)^(r-δ) ≤ M := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  rw [sub_eq_add_neg,rpow_add hn]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hk
    (by positivity : 0 ≤ c*(N:ℝ)^r)).trans h)

end Sine
