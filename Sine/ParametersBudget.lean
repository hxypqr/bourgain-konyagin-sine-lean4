import Sine.BalanceGrowth

/-! # Bounding the approximation budget in terms of the stated loss -/

noncomputable section
namespace Sine.Parameters
open Real Filter

lemma polynomial_budget {L m : ℝ} (hL : 10^10 ≤ L) (hm : 0 ≤ m) (hm' : m ≤ L^2) :
    let B := 10^10 * (128*L)^2 * m^3
    B ≤ L^11 ∧ 8*(m*B) ≤ L^14 := by
  have hl : 0 ≤ L := by linarith
  have hr : 128*L ≤ L^2 := by nlinarith
  let B := 10^10 * (128*L)^2 * m^3
  have hB : B ≤ L^11 := by
    calc
      _ ≤ L * (L^2)^2 * (L^2)^3 := by unfold B;gcongr
      _ = _ := by ring
  refine ⟨hB,?_⟩
  change 8*(m*B) ≤ _
  have h8 : 8 ≤ L := by linarith
  have hb : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ L*(L^2*L^11) := by gcongr
    _ = _ := by ring

lemma exponential_budget {L : ℝ} (hL : 1 ≤ L) (he : exp 1 ≤ L)
    {e : ℕ} (he' : (e:ℝ) ≤ 10^25 * sqrt L) :
    L^11 * (L^14)^e ≤ exp (10^27 * (sqrt L * log (2+L))) := by
  have hl : 0 < L := by linarith
  have h₁ : 1 ≤ sqrt L := (Real.le_sqrt zero_le_one hl.le).mpr (by simpa)
  have h₂ : 1 ≤ log L := (le_log_iff_exp_le hl).mpr he
  have h₃ : log L ≤ log (2+L) := log_le_log hl (by linarith)
  have h₄ : log L ≤ log (2+L) :=
    h₃
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]
  push_cast
  calc
    _ = (11+14*(e:ℝ))*log L := by ring
    _ ≤ (10^27 * sqrt L)*log (2+L) :=
      mul_le_mul (by linarith) h₄ (by linarith) (by positivity)
    _ = _ := by ring

lemma budget {N : ℕ} (hL : 10^10 ≤ log (2*(N:ℝ))) (he : exp 1 ≤ log (2*(N:ℝ)))
    {m e : ℕ} (hm : (m:ℝ) ≤ log (2*(N:ℝ))^2)
    (he' : (e:ℝ) ≤ 10^25 * sqrt (log (2*(N:ℝ)))) :
    let B := 10^10 * (128*log (2*(N:ℝ)))^2 * (m:ℝ)^3
    B * (8*((m:ℝ)*B))^e ≤ exp (10^27 * loss N) := by
  obtain ⟨hb,hb'⟩ := polynomial_budget hL (Nat.cast_nonneg _) hm
  refine le_trans ?_ (exponential_budget (by linarith) he he')
  exact mul_le_mul hb (pow_le_pow_left₀ (by positivity) hb' _) (by positivity) (by positivity)

lemma eventually_exp_loss : ∀ᶠ N : ℕ in atTop, exp (10^27 * loss N) ≤ N := by
  filter_upwards [eventually_ge_atTop 1,eventually_loss_le
    (by norm_num : (0:ℝ) < 1/10^27)] with N hn h
  rw [← le_log_iff_exp_le (by positivity)]
  linarith

end Sine.Parameters
