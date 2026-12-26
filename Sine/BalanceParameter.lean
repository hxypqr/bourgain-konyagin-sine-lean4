import Sine.BalanceDef

/-! # A uniform admissible parameter for the master inequality

Choosing p = 1 / (D log²(2N)) avoids fixing a small constant in advance.
The cost is an extra factor of log(2N), absorbed by the exponential loss.
-/

noncomputable section
namespace Sine
open Real

lemma balance_parameter {N D C c L : ℝ}
    (hN : 0 < N) (hD : 1 ≤ D) (hDN : D ≤ N) (hC : 0 < C)
    (hL : 2 ≤ L) (hL₂ : L^2 ≤ N) (hlog : log N ≤ L) (hc : 6*C ≤ c*L) :
    ∃ p : ℝ, 1/N^2 ≤ p ∧ p ≤ 1/2 ∧ sqrt p * sqrt D * L = 1 ∧
      c/2 ≤ c - C*D*p*log (exp 1/p) := by
  let p := 1/(D*L^2)
  have hD' : 0 < D := by linarith
  have hL' : 0 < L := by linarith
  have hp : 0 < p := by unfold p; positivity
  have he : 1/N^2 ≤ p := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [sq N]
    exact mul_le_mul hDN hL₂ (sq_nonneg _) hN.le
  have hu : p ≤ 1/2 := by
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by nlinarith : (2:ℝ) ≤ L^2) (le_mul_of_one_le_left (sq_nonneg _) hD))
  have hs : sqrt p * sqrt D * L = 1 := by
    unfold p
    rw [Real.sqrt_div (by norm_num),sqrt_mul hD'.le, sqrt_sq hL'.le,sqrt_one]
    field_simp
  have hb : log (exp 1/p) ≤ 3*L := by
    have h := log_le_log (by positivity : 0 < 1/N^2) he
    rw [log_div one_ne_zero (by positivity),log_pow,log_one] at h
    rw [log_div (exp_ne_zero _) hp.ne',log_exp]
    norm_num at h
    linarith
  refine ⟨p,he,hu,hs,?_⟩
  have hc' : C*D*p*log (exp 1/p) ≤ c/2 := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C*D*p)).trans ?_
    rw [show C*D*p*(3*L) = 3*C/L by unfold p;field_simp]
    rw [div_le_iff₀ hL']
    linarith
  linarith

lemma balance_rearrange {N D C c L M r p : ℝ}
    (hN : 0 ≤ N) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hLr : L ≤ exp r)
    (hp : sqrt p * sqrt D * L = 1) (hc : c/2 ≤ c-C*D*p*log (exp 1/p))
    (h : N*sqrt p*(c-C*D*p*log (exp 1/p)) ≤ M*exp (C*r)) :
    c/2 * N * exp (-(C+1)*r) ≤ M * sqrt D := by
  have h₁ := (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ N*sqrt p)).trans h
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  calc
    _ = N*sqrt p*(c/2)*(sqrt D*L) := by
      linear_combination -(N*(c/2))*hp
    _ ≤ M*exp (C*r)*(sqrt D*L) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ M*exp (C*r)*(sqrt D*exp r) := by gcongr
    _ = _ := by rw [add_mul,one_mul,exp_add]; ring

end Sine
