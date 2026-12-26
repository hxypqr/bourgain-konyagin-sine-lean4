import Mathlib

/-! # Dyadic scale selection and weighted scale penalties -/

noncomputable section
namespace Sine
open Finset

def scale (a : ℕ) : ℕ := Nat.clog 2 a

def scales (A : Finset ℕ) := (A.image scale) ∪ (A.image (fun a => scale a + 80))

def penalty (I : Finset ℕ) (a : ℕ) (e : ℕ → ℝ) :=
  ∑ i ∈ I, if a ≤ 2^i then (a:ℝ)/2^i*(e i)^2 else 0

lemma scale_bounds (a : ℕ) (ha : 0 < a) : a ≤ 2^scale a ∧ 2^scale a < 2*a := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  rcases he : scale a with _|i
  · rw [pow_zero]; omega
  · have h : 2^i < a := Nat.pow_lt_of_lt_clog (show i < scale a by omega)
    rw [pow_succ]
    omega

lemma penalty_nonneg (I : Finset ℕ) (a : ℕ) (e : ℕ → ℝ) : 0 ≤ penalty I a e := by
  refine sum_nonneg fun i _ => ?_
  split_ifs <;> positivity

end Sine
