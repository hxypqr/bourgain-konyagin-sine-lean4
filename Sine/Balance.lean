import Sine.BalanceTradeoff
import Sine.BalanceCube

/-! # Consequences of the master inequality for the sine maximum -/

noncomputable section
namespace Sine
open Real

theorem tradeoff_epsilon (h : Master) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N →
      ∀ A : Finset ℕ, 0 ∉ A → A.card = N →
        c*(N:ℝ)^(1-δ) ≤ maximum A * sqrt (dyadic A) := by
  obtain ⟨c,C,hc,hC,hh⟩ := tradeoff h
  obtain ⟨k,hk,ha⟩ := absorb_loss hC hδ
  refine ⟨c*k,by positivity,?_⟩
  intro N hn A h₀ hA
  exact balance_epsilon hn hc.le (ha N hn) (by simpa using hh N hn A h₀ hA)

theorem minimax (h : Master) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      c*(N:ℝ)^((2:ℝ)/3)*exp (-C*loss N) ≤ msin N := by
  obtain ⟨c,C,hc,hC,hh⟩ := tradeoff h
  refine ⟨(c^2/π)^((1:ℝ)/3),2*C/3,by positivity,by positivity,?_⟩
  intro N hn
  apply le_msin
  intro A h₀ hA
  exact balance_cube (Nat.cast_nonneg _) (Nat.cast_nonneg _) (maximum_nonneg A)
    hc.le (dyadic_max h₀) (hh N hn A h₀ hA)

theorem minimax_epsilon (h : Master) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → c*(N:ℝ)^((2:ℝ)/3-δ) ≤ msin N := by
  obtain ⟨c,C,hc,hC,hh⟩ := minimax h
  obtain ⟨k,hk,ha⟩ := absorb_loss hC hδ
  exact ⟨c*k, by positivity, fun N hn => balance_epsilon hn hc.le (ha N hn) (hh N hn)⟩

end Sine
