import Sine.Direction
import Sine.NoiseResponse
import Sine.Penalty

noncomputable section
namespace Sine
open Finset Noise

theorem oriented {A : Finset ℕ} {E : Finset ℤ} {P : ℤ → ℝ} {a : ℕ}
    (hp : Law E P) (ha : 0 < a) (ha' : a ∈ A) {R : ℝ} {k : ℕ}
    (hR : 1 ≤ R) (hk : 10^44*R ≤ (4:ℝ)^k) (hk' : (4:ℝ)^k ≤ 4*10^44*R)
    (x y : ℤ) (hball : ∑ i ∈ scales A, (u P i y - u P i x)^2 ≤ R)
    {K : ℝ} (herr : |K - phi R k (scales A) (fun i => u P i y - u P i x)| ≤ 1/10^84) :
    let Z := penalty (scales A) a (fun i => err P i x)
    (y = x+a → 1/(10:ℝ)^78 - 10^96*Z - 1/10^84 ≤ K) ∧
    (y = x-a → K ≤ 10^96*Z + 1/10^84) := by
  have h1 : scale a ∈ scales A := mem_union_left _ (mem_image_of_mem _ ha')
  have h2 : scale a + 80 ∈ scales A :=
    mem_union_right _ (mem_image_of_mem (fun n => scale n + 80) ha')
  dsimp only
  constructor
  · rintro rfl
    have he (i : ℕ) (hi : a ≤ 2^i) : |u P i (x+a) - u P i x - (a:ℝ)/2^i| ≤ err P i x := by
      simpa using response hp i x a (by rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ a)]; exact_mod_cast hi)
    have ht := direction ha h1 h2 (fun i => lip_nat hp i x a) he hR hk hk' hball
    linarith only [ht,(abs_le.mp herr).1]
  · rintro rfl
    let v := fun i => u P i (x-a) - u P i x
    have hl (i) : |-v i| ≤ (a:ℝ)/2^i := by
      rw [abs_neg]
      simpa [v,sub_eq_add_neg] using lip hp i x (-(a:ℤ))
    have he (i : ℕ) (hi : a ≤ 2^i) : |-v i - (a:ℝ)/2^i| ≤ err P i x := by
      have h := response hp i x (-(a:ℤ)) (by
        rw [abs_neg,abs_of_nonneg (by positivity : (0:ℤ) ≤ a)]; exact_mod_cast hi)
      rw [← abs_neg,neg_sub,sub_neg_eq_add]
      push_cast at h
      simpa [v,sub_eq_add_neg,neg_div,add_comm] using h
    have ht := direction (v := fun i => -v i) ha h1 h2 hl he hR hk hk' (by simpa only [neg_sq, v] using hball)
    rw [phi_neg] at ht
    change |K - phi R k (scales A) v| ≤ _ at herr
    linarith only [ht,(abs_le.mp herr).2]

end Sine
