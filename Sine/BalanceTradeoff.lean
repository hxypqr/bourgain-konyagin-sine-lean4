import Sine.BalanceGrowth
import Sine.BalanceParameter

/-! # The dyadic tradeoff for every finite positive frequency set -/

noncomputable section
namespace Sine
open Real Filter Finset

lemma tradeoff_eventually (h : Master) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ A : Finset ℕ, 0 ∉ A → A.card = N →
        c*N*exp (-C*loss N) ≤ maximum A * sqrt (dyadic A) := by
  obtain ⟨C,c,hC,hc,hm⟩ := h
  refine ⟨c/2,C+1,by positivity,by positivity,?_⟩
  filter_upwards [hm, eventually_ge_atTop 1, eventually_log_square,
    log_two_mul_tendsto.eventually_ge_atTop 2,
    log_two_mul_tendsto.eventually_ge_atTop (exp 1),
    log_two_mul_tendsto.eventually_ge_atTop (6*C/c)] with N hmaster hn hL₂ hL he ht
  intro A h₀ hA
  have hne : A.Nonempty := card_pos.mp (by omega)
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  have hd : 1 ≤ (dyadic A:ℝ) := by exact_mod_cast (dyadic_bounds hne).1
  have hdn : (dyadic A:ℝ) ≤ N := by exact_mod_cast ((dyadic_bounds hne).2.trans_eq hA)
  have hlog : log (N:ℝ) ≤ log (2*(N:ℝ)) := log_le_log hN (by linarith)
  have hcl : 6*C ≤ c*log (2*(N:ℝ)) := (div_le_iff₀' hc).mp ht
  obtain ⟨p,hp,hu,hs,hb⟩ := balance_parameter hN hd hdn hC hL hL₂ hlog hcl
  exact balance_rearrange hN.le (by linarith : 0 ≤ log (2*(N:ℝ))) (maximum_nonneg A)
    (log_le_exp_loss he) hs hb (hmaster A h₀ hA p hp hu)

private lemma small_tradeoff {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    {N N₀ : ℕ} (hn : 1 ≤ N) (hs : N < N₀) (hsmall : c ≤ 1/(π*((N₀:ℝ)+1)))
    {A : Finset ℕ} (h₀ : 0 ∉ A) (hA : A.card = N) :
    c*N*exp (-C*loss N) ≤ maximum A * sqrt (dyadic A) := by
  have hne : A.Nonempty := card_pos.mp (by omega)
  have hd : 1 ≤ (dyadic A:ℝ) := by exact_mod_cast (dyadic_bounds hne).1
  have h₁ : 1 ≤ sqrt (dyadic A) :=
    (Real.le_sqrt zero_le_one (Nat.cast_nonneg _)).mpr (by rw [one_pow]; exact hd)
  have h₂ : 1/π ≤ maximum A := (div_le_iff₀' pi_pos).mpr (hd.trans (dyadic_max h₀))
  have h₃ : exp (-C*loss N) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (loss_nonneg hn))
  have hn' : (N:ℝ) < N₀ := by exact_mod_cast hs
  calc
    _ ≤ c*N := mul_le_of_le_one_right (by positivity) h₃
    _ ≤ (1/(π*((N₀:ℝ)+1)))*((N₀:ℝ)+1) :=
      mul_le_mul hsmall (by linarith) (Nat.cast_nonneg _) (by positivity)
    _ = 1/π := by field_simp
    _ ≤ maximum A := h₂
    _ ≤ _ := le_mul_of_one_le_right (maximum_nonneg A) h₁

/-- The tradeoff is uniform in the largest frequency, including small N. -/
theorem tradeoff (h : Master) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      ∀ A : Finset ℕ, 0 ∉ A → A.card = N →
        c*N*exp (-C*loss N) ≤ maximum A * sqrt (dyadic A) := by
  obtain ⟨c,C,hc,hC,hh⟩ := tradeoff_eventually h
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hh
  refine ⟨min c (1/(π*((N₀:ℝ)+1))),C,by positivity,hC,?_⟩
  intro N hn A h₀ hA
  rcases lt_or_ge N N₀ with hs|hs
  · exact small_tradeoff (by positivity) hC hn hs (min_le_right ..) h₀ hA
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
      (exp_pos _).le) (hN₀ N hs A h₀ hA)

end Sine
