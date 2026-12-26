import Sine.Kernel

noncomputable section
namespace Sine
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

namespace Cost
variable {E : Finset ℤ} {K L : ℤ → ℤ → ℂ} {B C : ℝ}

/-- Equality of arbitrary finite labels is an exact product of sign tests. -/
theorem eqLabel (E : Finset ℤ) (i j : ℤ → ℕ) :
    Cost E (fun x y => if i x = j y then 1 else 0) 1 := by
  let s : ℕ → ℕ → ℂ := fun k n => if n = k then -1 else 1
  let K := fun (k : ℕ) x y => (2:ℂ)⁻¹ * (1 + s k (i x) * s k (j y))
  have hc (k : ℕ) : Cost E (K k) 1 := by
    have h := rankOne (E := E) (fun x => s k (i x)) (fun y => s k (j y))
      (by intro x _; dsimp [s]; split <;> simp)
      (by intro y _; dsimp [s]; split <;> simp)
    exact (((one E).add h).smul ((2:ℂ)⁻¹)).mono (by norm_num)
  have hp := prod (E.image i) K (fun _ => 1) (fun k _ => hc k)
  simp only [prod_const_one] at hp
  refine hp.congr ?_
  intro x hx y hy
  split
  next he =>
    apply prod_eq_one
    intro k _
    dsimp [K,s]
    rw [he]
    split <;> norm_num
  next he =>
    exact prod_eq_zero (mem_image_of_mem i hx) (by simp [K,s,Ne.symm he])

/-- Binary comparison by the most significant differing digit. -/
theorem ltLabel (E : Finset ℤ) (d : ℕ) (i j : ℤ → ℕ)
    (hi : ∀ x ∈ E, i x < 2^d) (hj : ∀ y ∈ E, j y < 2^d) :
    Cost E (fun x y => if i x < j y then 1 else 0) d := by
  induction d generalizing i j with
  | zero =>
    rw [Nat.cast_zero]
    refine (zero E).congr ?_
    intro x hx y hy
    have ht := hj y hy
    simp only [pow_zero] at ht
    exact (if_neg (by omega)).symm
  | succ d ih =>
    have hu := ih (fun x => i x / 2) (fun y => j y / 2)
      (fun x hx => by have := hi x hx; rw [pow_succ] at this; omega)
      (fun y hy => by have := hj y hy; rw [pow_succ] at this; omega)
    have he := eqLabel E (fun x => i x / 2) (fun y => j y / 2)
    have hp := rankOne (E := E) (fun x => if i x % 2 = 0 then 1 else 0)
      (fun y => if j y % 2 = 1 then 1 else 0) (by intro x _; split <;> simp)
      (by intro y _; split <;> simp)
    rw [Nat.cast_succ]
    refine (hu.add ((he.mul hp).mono (by norm_num : (1:ℝ) * 1 ≤ 1))).congr ?_
    intro x hx y hy
    split_ifs <;> first | omega | norm_num

end Cost
end Sine
