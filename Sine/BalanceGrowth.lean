import Sine.BalanceDef

/-! # Size of the loss and absorption of powers of the logarithm -/

noncomputable section
namespace Sine
open Real Filter

lemma log_two_mul_tendsto : Tendsto (fun N : ℕ => log (2*(N:ℝ))) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))

lemma eventually_log_square : ∀ᶠ N : ℕ in atTop, (log (2*(N:ℝ)))^2 ≤ N := by
  have ht : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually
    ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).bound
      (by norm_num : (0:ℝ) < 1/2))] with N h
  simp only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log (2*(N:ℝ)))),
    abs_of_nonneg (by positivity : 0 ≤ 2*(N:ℝ))] at h
  linarith

lemma loss_nonneg {N : ℕ} (h : 1 ≤ N) : 0 ≤ loss N := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast h
  have hl : 0 ≤ log (2*(N:ℝ)) := log_nonneg (by linarith)
  have hll : 0 ≤ log (2+log (2*(N:ℝ))) := log_nonneg (by linarith)
  exact mul_nonneg (sqrt_nonneg _) hll

/-- This absorbs any single factor log(2N) into the stated loss. -/
lemma log_le_exp_loss {N : ℕ} (h : exp 1 ≤ log (2*(N:ℝ))) :
    log (2*(N:ℝ)) ≤ exp (loss N) := by
  let L := log (2*(N:ℝ))
  change L ≤ exp (sqrt L * log (2+L))
  have hL : 1 ≤ L := (one_le_exp_iff.mpr zero_le_one).trans h
  have hLl : 0 < L := by linarith
  have hs : 1 ≤ sqrt L := (Real.le_sqrt zero_le_one hLl.le).mpr (by simpa)
  have he : 1 ≤ log L := (le_log_iff_exp_le hLl).mpr h
  have hc : log L ≤ log (2+L) := log_le_log hLl (by linarith)
  rw [← log_le_iff_le_exp hLl]
  exact hc.trans (le_mul_of_one_le_left (by linarith) hs)

/-- The explicit loss is smaller than any fixed multiple of log N. -/
lemma eventually_loss_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, loss N ≤ δ * log N := by
  have ht : Tendsto (fun N : ℕ => 2+log (2*(N:ℝ))) atTop atTop :=
    tendsto_atTop_mono (fun N => le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))
      log_two_mul_tendsto
  filter_upwards [eventually_ge_atTop 2, log_two_mul_tendsto.eventually_ge_atTop 2,
      ht.eventually ((isLittleO_log_rpow_rpow_atTop (1:ℝ)
        (by norm_num : (0:ℝ) < 1/2)).bound (by positivity : 0 < δ/4))] with N hn hl he
  let L := log (2*(N:ℝ))
  have hn' : 2 ≤ (N:ℝ) := by exact_mod_cast hn
  have hN : (0:ℝ) < N := by linarith
  have hL : 2 ≤ L := hl
  have hl' : 0 ≤ L := by linarith
  have he' : log (2+L) ≤ δ/4 * sqrt (2+L) := by
    simp only [Real.rpow_one] at he
    change ‖log (2+L)‖ ≤ δ/4 * ‖(2+L)^((1:ℝ)/2)‖ at he
    rw [← sqrt_eq_rpow,Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_eq_abs] at he
    exact le_trans (le_abs_self _) he
  have h₁ : sqrt (2+L) ≤ 2*sqrt L := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by rw [mul_pow, sq_sqrt hl']; linarith⟩
  have h₂ : L ≤ 2 * log N := by
    unfold L
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_le_log (by norm_num : (0:ℝ)<2) hn']
  calc
    _ ≤ sqrt L * (δ/4 * (2*sqrt L)) :=
      mul_le_mul_of_nonneg_left (he'.trans (mul_le_mul_of_nonneg_left h₁
        (by positivity))) (sqrt_nonneg _)
    _ = δ/2 * (sqrt L)^2 := by ring
    _ = δ/2 * L := by rw [sq_sqrt hl']
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h₂ hδ.le]

/-- Extend subpower absorption to small N by a single positive constant. -/
lemma absorb_loss {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ ∀ N : ℕ, 1 ≤ N → k * (N:ℝ)^(-δ) ≤ exp (-C*loss N) := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (eventually_loss_le (div_pos hδ hC))
  let B := ∑ n ∈ Finset.range N₀, |C*loss n|
  have hb : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨exp (-B),exp_pos _,?_⟩
  intro N hN
  have h : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  rw [Real.rpow_def_of_pos (by linarith), ← exp_add, exp_le_exp]
  by_cases hn : N₀ ≤ N
  · have hc := mul_le_mul_of_nonneg_left (hN₀ N hn) hC.le
    rw [← mul_assoc,mul_div_cancel₀ _ hC.ne'] at hc
    linarith
  · have hc : C*loss N ≤ B := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun n => |C*loss n|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega)))
    linarith only [hc,mul_nonneg hδ.le (log_nonneg h)]

end Sine
