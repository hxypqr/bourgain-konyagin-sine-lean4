import Sine.Dyadic

/-! # The loss function and the master inequality in Section 7 -/

noncomputable section
namespace Sine
open Real Filter

def loss (N : ℕ) : ℝ :=
  sqrt (log (2*N)) * log (2+log (2*N))

def Master : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, 0 ∉ A → A.card = N →
      ∀ p : ℝ, 1/(N:ℝ)^2 ≤ p → p ≤ 1/2 →
        (N:ℝ)*sqrt p*(c-C*(dyadic A:ℝ)*p*log (exp 1/p)) ≤ maximum A * exp (C*loss N)

/-- The infimum over all N-element sets of positive frequencies. -/
def msin (N : ℕ) : ℝ :=
  ⨅ A : {A : Finset ℕ // 0 ∉ A ∧ A.card = N}, maximum A.val

lemma le_msin {N : ℕ} {b : ℝ}
    (h : ∀ A : Finset ℕ, 0 ∉ A → A.card = N → b ≤ maximum A) : b ≤ msin N := by
  haveI : Nonempty {A : Finset ℕ // 0 ∉ A ∧ A.card = N} :=
    ⟨⟨Finset.Icc 1 N,by simp,by simp⟩⟩
  exact le_ciInf (fun A => h A.val A.property.1 A.property.2)

lemma msin_le {N : ℕ} {A : Finset ℕ} (hA : 0 ∉ A) (hN : A.card = N) :
    msin N ≤ maximum A := by
  unfold msin
  exact ciInf_le (f := fun A : {A : Finset ℕ // 0 ∉ A ∧ A.card = N} => maximum A.val)
    ⟨0,by rintro _ ⟨B,rfl⟩; exact maximum_nonneg B.val⟩ ⟨A,hA,hN⟩

end Sine
