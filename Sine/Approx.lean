import Sine.Phi
import Sine.LinearForms

/-! Low-cost approximation of the ordered, damped test on a ball. -/

noncomputable section
namespace Sine
open Finset

private theorem atom_rows (E : Finset ℤ) (I : Finset ℕ) (u : ℕ → ℤ → ℝ)
    (R : ℝ) (B δ : ℝ) (hR : 1 ≤ R) (hB : 2*R ≤ B) (hδ : 0 ≤ δ) (f : ℝ → ℝ)
    (hf : ∀ t, |f t| ≤ 2*t^2)
    (ha : ∀ w : ℕ → ℂ, (∀ i ∈ I, ‖w i‖ ≤ 1) →
      ∃ K : ℤ → ℤ → ℂ, Cost E K B ∧ ∀ x ∈ E, ∀ y ∈ E,
        (∑ i ∈ I, (u i y - u i x)^2) ≤ R →
        ‖K x y - ∑ i ∈ I, w i * (f (u i y - u i x):ℂ)‖ ≤ δ) :
    Rows E (fun x y => (∑ i ∈ I, (u i y - u i x)^2) ≤ R)
      I (fun i x y => (f (u i y - u i x):ℂ)) B δ := by
  intro w hw
  obtain ⟨K,hK,eK⟩ := ha w hw
  refine ⟨?_, K,hK, ?_⟩
  · intro x hx y hy hxy
    apply le_trans _ hB
    apply le_trans _ (mul_le_mul_of_nonneg_left hxy (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun i hi => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw i hi)).trans (hf _)
  · intro x hx y hy hxy
    exact (eK x hx y hy hxy).trans (le_mul_of_one_le_right hδ (by linarith))

theorem ordered_approx (E : Finset ℤ) (I : Finset ℕ) (u : ℕ → ℤ → ℝ)
    (R : ℝ) (k m d : ℕ) (hR : 1 ≤ R) (hm : 1 ≤ m) (hd : 1 ≤ d) (hi : I.card < 2^d) :
    let B := 10^10 * R^2 * (m:ℝ)^3
    let A := B * (8*((d:ℝ)*B))^(2^(k+1))
    ∃ K : ℤ → ℤ → ℝ, Cost E (fun x y => (K x y : ℂ)) A ∧ ∀ x ∈ E, ∀ y ∈ E,
      (∑ i ∈ I, (u i y - u i x)^2) ≤ R →
      |K x y - phi R k I (fun i => u i y - u i x)| ≤
        ((1:ℝ)/2)^m * (1+(2:ℝ)^(k+1)) * A := by
  intro B A
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hB : 2*R ≤ B := by
    apply le_trans (b := 10^10 * R^2) (by nlinarith)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm')
  have hq : 1 ≤ d*B := one_le_mul_of_one_le_of_one_le hd' (by linarith)
  have herr : (0:ℝ) ≤ (1/2:ℝ)^m := by positivity
  have hg := atom_rows E I u R B _ hR hB herr g
    (fun t => by rw [abs_of_nonneg (g_nonneg t)]; exact g_le _)
    (fun w hw => approx_g E I u w R m hR hm hw)
  have hh := atom_rows E I u R B _ hR hB herr h
    (fun t => (abs_h_le t).trans (g_le _))
    (fun w hw => approx_h E I u w R m hR hm hw)
  have hn := weighted hi hg herr (damp_budget hR hq k) hh herr (fun _ => 1) (by simp)
  obtain ⟨K,hK,herrK⟩ := hn.approx
  refine ⟨fun x y => (K x y).re, hK.realPart, ?_⟩
  intro x hx y hy hxy
  have he := herrK x hx y hy hxy
  have he' : ‖K x y - (phi R k I (fun i => u i y - u i x):ℂ)‖ ≤
      ((1:ℝ)/2)^m * (1+(2:ℝ)^(k+1)) * A := by
    simp only [phi,Complex.ofReal_sum,Complex.ofReal_mul]
    simp only [one_mul,Nat.cast_pow,Nat.cast_ofNat] at he
    exact he.trans_eq (by unfold A;ring)
  have h' := (Complex.abs_re_le_norm _).trans he'
  simpa only [Complex.sub_re, Complex.ofReal_re] using h'

end Sine
