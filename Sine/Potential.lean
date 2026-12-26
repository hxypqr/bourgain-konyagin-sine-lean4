import Sine.Phi

/-! A telescoping potential bounds the sum over every tail. -/
noncomputable section
namespace Sine
open Finset

lemma g_three (x : ℝ) : g x ≤ 3 := by
  unfold g
  linarith [Real.neg_one_le_cos x, Real.neg_one_le_cos (2*x)]

def charge (I : Finset ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  g (v i) / (1 + before I (fun j => g (v j)) i)^2

lemma charge_nonneg (I : Finset ℕ) (v : ℕ → ℝ) (i : ℕ) : 0 ≤ charge I v i :=
  div_nonneg (g_nonneg _) (sq_nonneg _)

lemma total_charge (v : ℕ → ℝ) (I : Finset ℕ) :
    ∑ i ∈ I, charge I v i ≤ 4 - 4/(1+∑ i ∈ I, g (v i)) := by
  induction I using Finset.induction_on_min with
  | empty => simp
  | @insert a s hs ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hs a h)
    let S := ∑ i ∈ s, g (v i)
    have hS : 0 ≤ S := sum_nonneg (fun _ _ => g_nonneg _)
    have h1 : before (insert a s) (fun j => g (v j)) a = S := by
      rw [before, sum_insert ha, if_neg (lt_irrefl _), zero_add]
      exact sum_congr rfl fun i hi => if_pos (hs i hi)
    have h2 (i) (hi : i ∈ s) : charge (insert a s) v i = charge s v i := by
      simp [charge,before,sum_insert ha,not_lt_of_ge (hs i hi).le]
    rw [sum_insert ha, sum_congr rfl h2, sum_insert ha, charge, h1]
    have hg := g_nonneg (v a)
    have h : g (v a)/(1+S)^2 ≤ 4/(1+S) - 4/(1+(g (v a)+S)) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (g_three (v a)) hg, mul_nonneg hg hS]
    dsimp [S] at h
    linarith

lemma prior (v : ℕ → ℝ) (I : Finset ℕ) (i : ℕ) :
    0 ≤ before I (fun j => g (v j)) i ∧
    before I (fun j => g (v j)) i ≤ 2 * (∑ j ∈ I, (v j)^2) := by
  unfold before
  rw [Finset.mul_sum]
  constructor
  · exact sum_nonneg (fun j _ => by split; exact g_nonneg _; exact le_rfl)
  · exact sum_le_sum (fun j _ => by split; exact g_le _; positivity)

lemma tail_charge {s t a b : ℝ} (hs : 0 ≤ s) (hb : |b| ≤ a)
    (hd : 0 ≤ t) {L : ℝ} (hL : t*(1+s)^2 ≤ L) :
    |b*t| ≤ L * (a/(1+s)^2) := by
  have ha := (abs_nonneg _).trans hb
  rw [abs_mul, abs_of_nonneg hd]
  refine (mul_le_mul_of_nonneg_right hb hd).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hL ha]

end Sine
