import Sine.BalanceDef
import Sine.Kernel

/-! # The ordered test after averaging approximation and tail errors -/

noncomputable section
namespace Sine
open Real Filter Finset

def OrderedTest : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, 0 ∉ A → A.card = N →
      ∀ (E : Finset ℤ) (P : ℤ → ℝ), (∀ x, 0 ≤ P x) → (∀ x, x ∉ E → P x = 0) →
        (∑ x ∈ E, P x) = 1 →
        ∃ K : ℤ → ℤ → ℝ, Cost E (fun x y => (K x y : ℂ)) (exp (C*loss N)) ∧
          ∀ p : ℝ, 1/(N:ℝ)^2 ≤ p → p ≤ 1/2 →
            c * (∑ a ∈ A, ∑ x ∈ E, min (sqrt (P x)*sqrt (P (x+a))) (sqrt p*P x)) -
            c/4*N*sqrt p -
            C*sqrt p*dyadic A*(∑ x ∈ E, -(P x*log (P x))) ≤
            ∑ a ∈ A, ∑ x ∈ E,
              (min (sqrt (P x)*sqrt (P (x+a))) (sqrt p*P x) * K x (x+a) -
               min (sqrt (P x)*sqrt (P (x-a))) (sqrt p*P x) * K x (x-a))

end Sine
