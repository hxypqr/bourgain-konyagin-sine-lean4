import Mathlib

/-!
Discrete reverse increments for additive noise. Index j of the observable
corresponds to a noise interval of length 4·2^j. The observable averages
over its central half, leaving room to translate in both directions.
-/

noncomputable section
namespace Sine.Noise
open Finset Real

structure Law (E : Finset ℤ) (P : ℤ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ P x
  support : ∀ x, x ∉ E → P x = 0
  total : ∑ x ∈ E, P x = 1

/-- Unnormalised noise density at w. -/
def mass (P : ℤ → ℝ) (j : ℕ) (w : ℤ) : ℝ :=
  ∑ z ∈ range (2^j), P (w - (z:ℤ))

def avg (j : ℕ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  (∑ z ∈ range (2^j), f (x + (z:ℤ))) / 2^j

/-- Conditional mean of the sign of the new high bit. -/
def score (P : ℤ → ℝ) (j : ℕ) (w : ℤ) : ℝ :=
  (mass P j (w-2^j) - mass P j w) / mass P (j+1) w

def u (P : ℤ → ℝ) (j : ℕ) (x : ℤ) : ℝ :=
  avg (j+1) (score P (j+1)) (x+2^j)

def bit (j : ℕ) (z : ℤ) : ℝ := if z < 2^j then -1 else 1

def risk (P : ℤ → ℝ) (j : ℕ) (x : ℤ) : ℝ :=
  avg (j+1) (fun z => (score P j (x+z) - bit j z)^2) 0

def err (P : ℤ → ℝ) (j : ℕ) (x : ℤ) : ℝ :=
  √(8 * risk P (j+1) x)

lemma err_nonneg (P : ℤ → ℝ) (j : ℕ) (x : ℤ) : 0 ≤ err P j x := sqrt_nonneg _

lemma risk_nonneg (P : ℤ → ℝ) (j : ℕ) (x : ℤ) : 0 ≤ risk P j x := by
  unfold risk avg
  positivity

lemma err_sq (P : ℤ → ℝ) (j : ℕ) (x : ℤ) : err P j x ^ 2 = 8 * risk P (j+1) x :=
  sq_sqrt (mul_nonneg (by norm_num) (risk_nonneg _ _ _))

end Sine.Noise
