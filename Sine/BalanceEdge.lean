import Sine.Operator
import Sine.KernelCap
import Sine.Dyadic

/-! # Apply the sine multiplier bound to a capped test -/

noncomputable section
namespace Sine
open Finset Real

private lemma cap_identity (P Q p : ℝ) (hP : 0 ≤ P) :
    sqrt P * sqrt Q * min 1 (sqrt p * sqrt P / sqrt Q) =
      min (sqrt P * sqrt Q) (sqrt p * P) := by
  by_cases h : sqrt Q = 0
  · rw [h,mul_zero,zero_mul,min_eq_left (by positivity)]
  rw [mul_min_of_nonneg _ _ (by positivity),mul_one]
  congr 1
  calc
    _ = sqrt p * (sqrt P)^2 := by field_simp
    _ = _ := by rw [sq_sqrt hP]

theorem capped_edge_bound (A : Finset ℕ) (E : Finset ℤ)
    (N : ℕ) (hN : 2 ≤ N) (p : ℝ) (hl : 1/(N:ℝ)^2 ≤ p) (hu : p ≤ 1/2)
    (P : ℤ → ℝ) (hn : ∀ x, 0 ≤ P x) (ho : ∀ x ∉ E, P x = 0)
    (hs : ∑ x ∈ E, P x = 1) (hr : ∀ x ∈ E, p^N ≤ P x ∧ P x ≤ 1)
    (K : ℤ → ℤ → ℝ) (B : ℝ) (hk : Cost E (fun x y => (K x y : ℂ)) B) :
    (∑ a ∈ A, ∑ x ∈ E,
      (min (sqrt (P x)*sqrt (P (x+a))) (sqrt p*P x) * K x (x+a) -
       min (sqrt (P x)*sqrt (P (x-a))) (sqrt p*P x) * K x (x-a))) ≤
      2 * maximum A * (16 * log (2*N) * B) := by
  let F := fun x y => min 1 (sqrt p * sqrt (P x) / sqrt (P y)) * K x y
  have hF : Cost E (fun x y => (F x y : ℂ)) (16 * log (2*N) * B) := by
    simpa only [F,Complex.ofReal_mul] using (cap_cost E N p P hN hl hu hr).mul hk
  have hb := edge_bound A E (maximum A) _ (fun x => sqrt (P x)) F
    (signal_le A) (fun x hx => by rw [ho x hx, sqrt_zero])
    (by simpa only [sq_sqrt (hn _)] using hs) hF
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hb)
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  unfold F
  rw [← mul_assoc, ← mul_assoc (_ * _) _ (K x (x-a)),
    cap_identity _ _ _ (hn x),cap_identity _ _ _ (hn x)]

end Sine
