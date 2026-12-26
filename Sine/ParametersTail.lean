import Mathlib

/-! # Estimates for the geometric truncation and exponential tail -/

noncomputable section
namespace Sine.Parameters
open Real

lemma depth_le {N L Y : ℝ} (hL : 10^25 ≤ L) (hL₂ : L^2 ≤ N)
    (h : Y ≤ 10^25 * sqrt L) : Y ≤ N := by
  have hl : 1 ≤ L := by linarith
  have hs : sqrt L ≤ L := Real.sqrt_le_iff.mpr
    ⟨by linarith,le_self_pow₀ hl (by decide : 2 ≠ 0)⟩
  exact h.trans ((mul_le_mul hL hs (sqrt_nonneg _) (by linarith)).trans
    (by rw [← sq]; exact hL₂))

private lemma tail_arithmetic {N X Z : ℝ} {r : ℕ} (hn : 10^84 ≤ N) (hr : 3 ≤ r)
    (hX : X ≤ (2*N)^2) (hz : (2*N)^r ≤ Z) : X/Z ≤ 1/(10:ℝ)^84 := by
  have hp : 1 ≤ 2*N := by linarith
  have hp' : 0 < N := by linarith
  have hz' : 0 < Z := lt_of_lt_of_le (by positivity) hz
  rw [div_le_div_iff₀ hz' (by norm_num),one_mul]
  calc
    _ ≤ (2*N)^2 * (2*N) :=
      mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = (2*N)^3 := by ring
    _ ≤ (2*N)^r := pow_le_pow_right₀ hp hr
    _ ≤ _ := hz

lemma truncation_tail {N A Y : ℝ} {m : ℕ} (hn : 10^84 ≤ N)
    (hm : (2*N)^5 ≤ (2:ℝ)^m) (hy : Y ≤ N) (ha : A ≤ N) (ha' : 0 ≤ A) :
    ((1:ℝ)/2)^m * (1+Y) * A ≤ 1/(10:ℝ)^84 := by
  rw [div_pow,one_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
  apply tail_arithmetic hn (by decide : 3 ≤ 5) _ hm
  rw [sq]
  exact mul_le_mul (by linarith) (by linarith) ha' (by linarith)

lemma exponential_tail {N : ℝ} (hn : 10^84 ≤ N) :
    N*N*exp (-(128*log (2*N))/16) ≤ 1/(10:ℝ)^84 := by
  have hp : 0 < N := by linarith
  rw [show -(128*log (2*N))/16 = -((8:ℕ)*log (2*N)) by push_cast;ring,
    Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by positivity),← div_eq_mul_inv]
  apply tail_arithmetic hn (by decide : 3 ≤ 8) _ le_rfl
  rw [sq]
  exact mul_le_mul (by linarith) (by linarith) hp.le (by positivity)

end Sine.Parameters
