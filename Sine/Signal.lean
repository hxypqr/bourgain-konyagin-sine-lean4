import Sine.Atoms

noncomputable section
namespace Sine
open Real

lemma g_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : t^2/8 ≤ g t := by
  have h : t/2 ≤ sin t := by
    have h' := mul_le_mul_of_nonneg_right (show π ≤ 4 by linarith [pi_lt_four]) ht
    have hs := Real.mul_le_sin ht (by linarith [pi_gt_three])
    refine le_trans ?_ hs
    rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
    linarith
  unfold g
  nlinarith [@one_sub_sq_div_two_le_cos t, cos_le_one t, cos_two_mul t,
    sin_sq_add_cos_sq t, cos_le_one (2*t)]

lemma h_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : t^3/16 ≤ h t := by
  have h : t/2 ≤ sin t := by
    have h' := mul_le_mul_of_nonneg_right (show π ≤ 4 by linarith [pi_lt_four]) ht
    have hs := Real.mul_le_sin ht (by linarith [pi_gt_three])
    refine le_trans ?_ hs
    rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
    linarith
  have hc : t^2/8 ≤ 1 - cos t := by
    nlinarith [sin_sq_add_cos_sq t, sq_nonneg (1-cos t)]
  exact le_trans (by ring_nf; exact le_rfl : t^3/16 ≤ (t/2)*(t^2/8))
    (mul_le_mul h hc (by positivity) (by linarith))

lemma negative_part {r t ε : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ht : |t| ≤ r) (he : |t-r| ≤ ε) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    -(r*ε^2) ≤ h t * w := by
  have h₁ := abs_le.mp ht
  by_cases h₀ : 0 ≤ t
  · exact le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg
      (le_trans (by positivity) (h_lower h₀ (h₁.2.trans hr'))) hw)
  have h₂ : |t| ≤ ε := (show |t| ≤ |t-r| by
    rw [abs_of_neg (by linarith : t < 0),abs_of_neg (by linarith : t-r < 0)]; linarith).trans he
  have h₃ : 1 - cos t ≤ ε^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at h
    linarith [@one_sub_sq_div_two_le_cos t,sq_nonneg t]
  have h₄ : |h t| ≤ r*ε^2 := by
    rw [h, abs_mul, abs_of_nonneg (sub_nonneg.mpr (cos_le_one t))]
    exact mul_le_mul ((@abs_sin_le_abs t).trans ht) h₃ (by linarith [cos_le_one t]) hr
  exact (abs_le.mp (show |h t*w| ≤ r*ε^2 by
    rw [abs_mul, abs_of_nonneg hw]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw').trans h₄)).1

end Sine
