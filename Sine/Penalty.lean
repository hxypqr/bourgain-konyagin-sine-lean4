import Sine.Scales
import Sine.Dyadic
import Sine.NoiseFidelity

/-! # Dyadic control of the total penalty -/

noncomputable section
namespace Sine
open Finset

private def w (i a : ℕ) : ℝ := if a ≤ 2^i then (a:ℝ)/2^i else 0

private lemma w_bound {A : Finset ℕ} (h0 : 0 ∉ A) (i : ℕ) :
    (∑ a ∈ A, w i a) ≤ 2*(dyadic A:ℝ) := by
  have hb (u : ℝ) (hu : 0 < u) :
      (∑ a ∈ A, if u ≤ (a:ℝ) ∧ (a:ℝ) ≤ 2*u then (1:ℝ) else 0) ≤ dyadic A := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast band_le (A := A) hu
  induction i with
  | zero =>
    refine le_trans (b := (dyadic A:ℝ)) (le_trans ?_ (hb 1 one_pos)) (by linarith [Nat.cast_nonneg (α:=ℝ) (dyadic A)])
    refine sum_le_sum fun a ha => ?_
    have h : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; exact h0 ha)
    by_cases ha' : a = 1
    · subst a; norm_num [w]
    · have h' : ¬ a ≤ 1 := by omega
      simp only [w, pow_zero, if_neg h']
      split_ifs <;> norm_num
  | succ i hi =>
    have h := add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num : 0 ≤ (1:ℝ)/2))
      (hb (2^i) (by positivity))
    rw [mul_sum, ← sum_add_distrib] at h
    refine le_trans (le_trans ?_ h) (by linarith)
    refine sum_le_sum fun a _ => ?_
    unfold w
    by_cases ha : a ≤ 2^i
    · have ha' : a ≤ 2^(i+1) := ha.trans (Nat.pow_le_pow_right (by decide) (by omega))
      rw [if_pos ha, if_pos ha', pow_succ (2:ℝ)]
      refine le_add_of_le_of_nonneg (le_of_eq (by ring)) ?_
      split_ifs <;> norm_num
    rw [if_neg ha, mul_zero, zero_add]
    by_cases ha' : a ≤ 2^(i+1)
    · have h₁ : (2:ℝ)^i ≤ (a:ℝ) := by exact_mod_cast (le_of_not_ge ha : 2^i ≤ a)
      have h₂ : (a:ℝ) ≤ (2:ℝ)^(i+1) := by exact_mod_cast ha'
      have h₃ : (a:ℝ) ≤ 2*2^i := by rw [pow_succ' (2:ℝ)] at h₂; exact h₂
      rw [if_pos ha', if_pos (And.intro h₁ h₃)]
      exact (div_le_one (by positivity)).mpr h₂
    · rw [if_neg ha']
      split_ifs <;> norm_num

lemma penalty_sum {A : Finset ℕ} (h0 : 0 ∉ A) (I : Finset ℕ) (e : ℕ → ℝ) :
    (∑ a ∈ A, penalty I a e) ≤ 4*(dyadic A:ℝ) * ∑ i ∈ I, (e i)^2 := by
  unfold penalty
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hb := (w_bound h0 i).trans (show 2*(dyadic A:ℝ) ≤ 4*(dyadic A:ℝ) by
    linarith [Nat.cast_nonneg (α:=ℝ) (dyadic A)])
  have h := mul_le_mul_of_nonneg_right hb (sq_nonneg (e i))
  simpa only [sum_mul,w,ite_mul,zero_mul] using h

theorem penalty_total {A : Finset ℕ} (h0 : 0 ∉ A) {E : Finset ℤ} {P : ℤ → ℝ}
    (hP : Noise.Law E P) (I : Finset ℕ) :
    ∑ a ∈ A, ∑ x ∈ E, P x * penalty I a (fun i => Noise.err P i x) ≤
      128 * dyadic A * (∑ x ∈ E, -(P x * Real.log (P x))) := by
  rw [sum_comm]
  have h := mul_le_mul_of_nonneg_left (Noise.fidelity hP I)
    (by positivity : 0 ≤ 4*(dyadic A:ℝ))
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (penalty_sum h0 I _) (hP.nonneg x)

end Sine
