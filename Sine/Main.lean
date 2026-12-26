import Sine.Assembly
import Sine.Balance
import Sine.Extrema

/-! # Bourgain–Konyagin sine sums

The two named paper endpoints are followed by a form with an explicit
phase. The discrete proof gives a smaller logarithmic loss as well. -/
noncomputable section
namespace Sine
open Finset Real

theorem master : Master := master_of_ordered ordered_test

/-- Sharper loss from the finite noise process and squared Fejér damping. -/
theorem minimax_sharp_loss :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      c*(N:ℝ)^((2:ℝ)/3)*exp (-C*loss N) ≤ msin N :=
  minimax master

theorem tradeoff_sharp_loss :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      ∀ A : Finset ℕ, 0 ∉ A → A.card = N →
        c*N*exp (-C*loss N) ≤ maximum A * sqrt (dyadic A) :=
  tradeoff master

/-- The loss in the v3 statements. -/
def paperLoss (N : ℕ) :=
  sqrt (log (2*N)) * log (2+log (2*N))^((3:ℝ)/2)

lemma compare_loss {N : ℕ} (h : 1 ≤ N) :
    loss N ≤ 2 * paperLoss N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h
  let L := log (2*(N:ℝ))
  have hL : 0 ≤ L := log_nonneg (by linarith)
  have h₁ : 1/4 ≤ log (2+L) := by
    have ht := log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2 + L by linarith)
    linarith [Real.log_two_gt_d9]
  have h₂ : 1/2 ≤ sqrt (log (2+L)) :=
    (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  change sqrt L * log (2+L) ≤ 2 * (sqrt L * log (2+L)^((3:ℝ)/2))
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add (by linarith : 0 < log (2+L)),
    Real.rpow_one, ← sqrt_eq_rpow, mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sqrt_nonneg _)

/-- Theorem I.1.1, including the uniform quantification over all N. -/
theorem theorem_I_1_1 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      c*(N:ℝ)^((2:ℝ)/3)*exp (-C*paperLoss N) ≤ msin N := by
  obtain ⟨c,C,hc,hC,h⟩ := minimax_sharp_loss
  refine ⟨c,2*C,hc,by positivity,fun N hn => ?_⟩
  refine le_trans ?_ (h N hn)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  linarith [mul_le_mul_of_nonneg_left (compare_loss hn) hC.le]

/-- Theorem I.1.2, with the dyadic parameter on exactly the given set. -/
theorem theorem_I_1_2 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      ∀ A : Finset ℕ, 0 ∉ A → A.card = N →
        c*N*exp (-C*paperLoss N) ≤ maximum A * sqrt (dyadic A) := by
  obtain ⟨c,C,hc,hC,h⟩ := tradeoff_sharp_loss
  refine ⟨c,2*C,hc,by positivity,fun N hn A h₀ hN => ?_⟩
  refine le_trans ?_ (h N hn A h₀ hN)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  linarith [mul_le_mul_of_nonneg_left (compare_loss hn) hC.le]

theorem epsilon_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → c*(N:ℝ)^((2:ℝ)/3-δ) ≤ msin N :=
  minimax_epsilon master δ hδ

/-- A concrete maximizing phase. The statement uses no project definitions. -/
theorem exists_phase :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ A : Finset ℕ, 0 ∉ A → A.Nonempty →
        ∃ t ∈ Set.Icc (0:ℝ) 1,
          (∀ z : ℝ, |∑ a ∈ A, sin (2*π*a*z)| ≤ |∑ a ∈ A, sin (2*π*a*t)|) ∧
          c*(A.card:ℝ)^((2:ℝ)/3)*
            exp (-C*(sqrt (log (2*A.card)) * log (2+log (2*A.card)))) ≤
              |∑ a ∈ A, sin (2*π*a*t)| := by
  obtain ⟨c,C,hc,hC,h⟩ := minimax_sharp_loss
  refine ⟨c,C,hc,hC,fun A h0 hA => ?_⟩
  obtain ⟨t,ht,he⟩ := attained A
  exact ⟨t,ht,fun z => (signal_le A z).trans_eq he,
    ((h A.card (card_pos.mpr hA)).trans (msin_le h0 rfl)).trans_eq he⟩

end Sine
