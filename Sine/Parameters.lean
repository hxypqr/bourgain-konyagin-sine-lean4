import Sine.ParametersChoice
import Sine.ParametersBudget
import Sine.ParametersTail

/-! # Joint parameter choice for the ordered approximation -/

noncomputable section
namespace Sine
open Real Filter Parameters

theorem parameters : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ k m d : ℕ,
    let R := 128 * Real.log (2*N)
    let B := 10^10 * R^2 * (m:ℝ)^3
    let A := B * (8*((d:ℝ)*B))^(2^(k+1))
    1 ≤ R ∧ 1 ≤ m ∧ 1 ≤ d ∧ 2*N < 2^d ∧
    10^44*R ≤ (4:ℝ)^k ∧ (4:ℝ)^k ≤ 4*10^44*R ∧
    A ≤ Real.exp (C*loss N) ∧ A ≤ (N:ℝ) ∧
    ((1:ℝ)/2)^m * (1+(2:ℝ)^(k+1)) * A ≤ 1/(10:ℝ)^84 ∧
    (N:ℝ)*(N:ℝ)*Real.exp (-R/16) ≤ 1/(10:ℝ)^84 := by
  refine ⟨10^27,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (10^84),
    log_two_mul_tendsto.eventually_ge_atTop (10^25),
    log_two_mul_tendsto.eventually_ge_atTop (exp 1),
    eventually_log_square, eventually_exp_loss] with N hn hn' hL he hL₂ he'
  let L := log (2*(N:ℝ))
  have hL' : 10^25 ≤ L := hL
  have hR : 1 ≤ 128*L := by linarith
  obtain ⟨k,hk,hk'⟩ := depth hR
  obtain ⟨m,hm,hm₁,hm₂⟩ := cutoff (show 1001 ≤ L by linarith)
  obtain ⟨hd,ht⟩ := cutoff_power hn hm₁
  have hy := depth_size (by linarith) hk'
  have hy' : ((2^(k+1):ℕ):ℝ) ≤ 10^25 * sqrt L := by exact_mod_cast hy
  let B := 10^10 * (128*L)^2 * (m:ℝ)^3
  let A := B * (8*((m:ℝ)*B))^(2^(k+1))
  have ha : A ≤ exp (10^27 * loss N) := budget (by linarith) he hm₂ hy'
  have ha' : A ≤ (N:ℝ) := ha.trans he'
  have ha₀ : 0 ≤ A := by unfold A B; positivity
  exact ⟨k,m,m,hR,hm,hm,hd,hk,hk',ha,ha',
    truncation_tail hn' ht (depth_le hL hL₂ hy) ha' ha₀,exponential_tail hn'⟩

end Sine
