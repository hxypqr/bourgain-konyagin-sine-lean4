import Sine.NoiseBasic

/-! A pointwise entropy budget. At each fixed atom the costs telescope by
comparing its two neighbouring window masses. -/

noncomputable section
namespace Sine.Noise
open Finset Real
variable {E : Finset ℤ} {P : ℤ → ℝ}

private lemma binary_loss {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ((b-a)/(a+b)+1)^2 ≤ 4*(log (a+b)-log a) := by
  have ht : 0 < a+b := by positivity
  have hl := log_le_sub_one_of_pos (div_pos ha ht)
  rw [log_div ha.ne' ht.ne'] at hl
  have he : (b-a)/(a+b)+1 = 2*(1-a/(a+b)) := by field_simp; ring
  rw [he]
  have h₁ : a/(a+b) ≤ 1 := (div_le_one ht).mpr (by linarith)
  nlinarith [mul_nonneg (div_pos ha ht).le (sub_nonneg.mpr h₁)]

private def info (P : ℤ → ℝ) (j : ℕ) (x : ℤ) :=
  avg j (fun z => log (mass P j (x+z))) 0

private lemma info_le (hP : Law E P) (j : ℕ) (x : ℤ) : info P j x ≤ 0 := by
  apply le_trans (avg_mono j (g:=fun _ => (0:ℝ)) _
    (fun _ => log_nonpos (mass_nonneg hP _ _) (mass_le_one hP _ _)))
  rw [avg_const]

private lemma risk_bound (hP : Law E P) (j : ℕ) (x : ℤ) (hx : 0 < P x) :
    risk P j x ≤ 4 * (info P (j+1) x - info P j x) := by
  unfold risk info
  rw [avg_succ,avg_succ,← avg_sub,← avg_mul]
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro z hz
  rw [mem_range] at hz
  have hz' : (z:ℤ) < (2:ℤ)^j := by exact_mod_cast hz
  have hbit : bit j (z:ℤ) = -1 := if_pos hz'
  have hbit' : bit j (z+2^j) = 1 := if_neg (by omega)
  simp only [zero_add,hbit,hbit',score,mass_succ,← add_assoc x,add_sub_cancel_right]
  have ha := hx.trans_le (mass_at hP j x z hz)
  have hlow := binary_loss ha (mass_nonneg hP j (x+z-2^j))
  have hhigh := binary_loss ha (mass_nonneg hP j (x+z+2^j))
  rw [add_comm (mass P j (x+z)) (mass P j (x+z+2^j))] at hhigh
  rw [sub_div] at hhigh
  rw [sub_div (mass P j (x+z)) (mass P j (x+z+2^j))]
  simp only [sub_neg_eq_add]
  linarith

lemma cumulative_risk (hP : Law E P) (J : ℕ) (x : ℤ) (hx : 0 < P x) :
    (∑ j ∈ range J, risk P j x) ≤ 4 * (-log (P x)) := by
  apply le_trans (sum_le_sum (s:=range J) (fun j _ => risk_bound hP j x hx))
  rw [← mul_sum,sum_range_sub (fun j => info P j x)]
  have h0 : info P 0 x = log (P x) := by rw [info,avg_zero,add_zero,mass_zero]
  rw [h0]
  linarith [info_le hP J x]

lemma fidelity_point (hP : Law E P) (J : Finset ℕ) (x : ℤ) (hx : 0 < P x) :
    (∑ j ∈ J, (err P j x)^2) ≤ 32 * (-log (P x)) := by
  simp_rw [err_sq]
  rw [← mul_sum]
  let T := J.image Nat.succ
  have h : T ⊆ range (T.sup id + 1) := fun i hi => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun j => risk P j x) h
    (fun j _ _ => risk_nonneg _ _ _)
  unfold T at hs
  rw [sum_image Nat.succ_injective.injOn] at hs
  have hh := hs.trans (cumulative_risk hP _ x hx)
  simp only [Nat.succ_eq_add_one] at hh
  linarith

theorem fidelity (hP : Law E P) (J : Finset ℕ) :
    (∑ x ∈ E, P x * (∑ j ∈ J, (err P j x)^2)) ≤
      32 * (∑ x ∈ E, -(P x * Real.log (P x))) := by
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rcases (hP.nonneg x).eq_or_lt with h|h
  · rw [← h]; simp
  exact (mul_le_mul_of_nonneg_left (fidelity_point hP J x h) h.le).trans
    (le_of_eq (by ring))

end Sine.Noise
