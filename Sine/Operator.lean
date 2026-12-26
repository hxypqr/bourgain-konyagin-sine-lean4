import Sine.Kernel

/-! The Fourier multiplier bound for the antisymmetric shifts. -/

noncomputable section
namespace Sine
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

namespace Operator

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "𝕋₁" => AddCircle (1:ℝ)
local notation "μ₁" => (AddCircle.haarAddCircle (T := (1:ℝ)))

def poly (E : Finset ℤ) (u : ℤ → ℂ) (t : 𝕋₁) := ∑ x ∈ E, u x * fourier x t

def symbol (A : Finset ℕ) (t : 𝕋₁) :=
  ∑ a ∈ A, (fourier (a:ℤ) t - fourier (-(a:ℤ)) t)

theorem symbol_norm (A : Finset ℕ) (M : ℝ)
    (hM : ∀ t : ℝ, |∑ a ∈ A, Real.sin (2*Real.pi*a*t)| ≤ M) (t : 𝕋₁) :
    ‖symbol A t‖ ≤ 2*M := by
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective t
  have he : symbol A (s : 𝕋₁) = 2 * Complex.I * ↑(∑ a ∈ A, Real.sin (2*Real.pi*a*s)) := by
    simp only [symbol,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [fourier_neg, fourier_coe_apply]
    have hh : 2 * (Real.pi:ℂ) * Complex.I * ((a:ℤ):ℂ) * (s:ℂ) / ((1:ℝ):ℂ) =
        ((2*Real.pi*a*s:ℝ):ℂ) * Complex.I := by push_cast; ring
    rw [hh,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  change ‖symbol A (s : 𝕋₁)‖ ≤ _
  simpa only [he, norm_mul, Complex.norm_I, mul_one,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_ofNat] using mul_le_mul_of_nonneg_left (hM s) (by norm_num : (0:ℝ) ≤ 2)

private theorem integral_char (n : ℤ) :
    (∫ t : 𝕋₁, fourier n t ∂μ₁) = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := (1:ℝ)) n) 0
  simpa [fourierCoeff,fourier_zero,Pi.single_apply,eq_comm] using h

private theorem integrable_cont {V : Type*} [NormedAddCommGroup V] {f : 𝕋₁ → V}
    (h : Continuous f) : Integrable f μ₁ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

@[fun_prop] theorem poly_cont (E : Finset ℤ) (u : ℤ → ℂ) : Continuous (poly E u) := by
  unfold poly
  fun_prop

private theorem shifted (E : Finset ℤ) (u v : ℤ → ℂ) (b : ℤ) :
    (∫ t : 𝕋₁, fourier b t * poly E u t * conj (poly E v t) ∂μ₁) =
      ∑ x ∈ E, ∑ y ∈ E, if y = x+b then u x * conj (v y) else 0 := by
  simp only [poly,map_sum,map_mul,mul_sum,sum_mul]
  rw [integral_finsetSum,sum_comm (s := E) (t := E) (f := fun x y => if y = x+b then u x * conj (v y) else 0)]
  · refine sum_congr rfl fun y hy => ?_
    rw [integral_finsetSum]
    · refine sum_congr rfl fun x hx => ?_
      have he (t : 𝕋₁) :
          fourier b t * (u x * fourier x t) * (conj (v y) * conj (fourier y t)) =
            (u x * conj (v y)) * fourier (x+b + -y) t := by
        rw [fourier_add,fourier_add,fourier_neg]
        ring
      simp_rw [he]
      rw [integral_const_mul,integral_char]
      split_ifs <;> first | omega | simp
    · exact fun _ _ => integrable_cont (by fun_prop)
  · exact fun _ _ => integrable_cont (by fun_prop)

theorem parseval (E : Finset ℤ) (u : ℤ → ℂ) :
    (∫ t : 𝕋₁, ‖poly E u t‖ ^ 2 ∂μ₁) = ∑ x ∈ E, ‖u x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hs := shifted E u u 0
  simp only [fourier_zero,one_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    add_zero,sum_ite_eq'] at hs
  rw [hs,Complex.ofReal_sum]
  refine sum_congr rfl fun x hx => ?_
  simp [hx]


theorem op_bound (A : Finset ℕ) (E : Finset ℤ) (M : ℝ)
    (hM : ∀ t : ℝ, |∑ a ∈ A, Real.sin (2*Real.pi*a*t)| ≤ M)
    (u v : ℤ → ℂ) (hu : ∑ x ∈ E, ‖u x‖ ^ 2 ≤ 1) (hv : ∑ y ∈ E, ‖v y‖ ^ 2 ≤ 1) :
    ‖∑ a ∈ A, ∑ x ∈ E, ∑ y ∈ E,
      ((if y = x+(a:ℤ) then u x * conj (v y) else 0) -
       (if y = x-(a:ℤ) then u x * conj (v y) else 0))‖ ≤ 2*M := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have he : (∫ t : 𝕋₁, symbol A t * poly E u t * conj (poly E v t) ∂μ₁) =
      ∑ a ∈ A, ∑ x ∈ E, ∑ y ∈ E,
        ((if y = x+(a:ℤ) then u x * conj (v y) else 0) -
         (if y = x-(a:ℤ) then u x * conj (v y) else 0)) := by
    simp only [symbol, sum_mul,sub_mul]
    rw [integral_finsetSum]
    · refine sum_congr rfl fun a ha => ?_
      rw [integral_sub (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop))]
      simp only [shifted, sum_sub_distrib]
      simp only [sub_eq_add_neg]
    · exact fun _ _ => integrable_cont (by fun_prop)
  rw [← he]
  let G (t : 𝕋₁) := M * (‖poly E u t‖ ^ 2 + ‖poly E v t‖ ^ 2)
  have hG : Integrable G μ₁ := integrable_cont (by unfold G; fun_prop)
  have hg (t : 𝕋₁) : ‖symbol A t * poly E u t * conj (poly E v t)‖ ≤ G t := by
    rw [norm_mul,norm_mul,Complex.norm_conj,mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right (symbol_norm A M hM t) (by positivity))
    dsimp [G]
    nlinarith [mul_nonneg hm (sq_nonneg (‖poly E u t‖ - ‖poly E v t‖))]
  apply le_trans (norm_integral_le_of_norm_le hG (Filter.Eventually.of_forall hg))
  unfold G
  rw [integral_const_mul,integral_add (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)),
    parseval,parseval]
  nlinarith

def coeff (A : Finset ℕ) (f : ℤ → ℝ) (x y : ℤ) : ℂ :=
  ∑ a ∈ A, ((if y = x+(a:ℤ) then (f x:ℂ)*f y else 0) -
            (if y = x-(a:ℤ) then (f x:ℂ)*f y else 0))

theorem pairing_coeff (A : Finset ℕ) (E : Finset ℤ) (f : ℤ → ℝ) (K : ℤ → ℤ → ℂ) :
    pairing E (coeff A f) K =
      ∑ a ∈ A, ∑ x ∈ E, ∑ y ∈ E,
        ((if y = x+(a:ℤ) then (f x:ℂ)*f y*K x y else 0) -
         (if y = x-(a:ℤ) then (f x:ℂ)*f y*K x y else 0)) := by
  simp only [pairing,coeff,sum_mul,sub_mul,ite_mul,zero_mul]
  rw [sum_comm (s := A)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem coeff_test (A : Finset ℕ) (E : Finset ℤ) (M : ℝ) (f : ℤ → ℝ)
    (hM : ∀ t : ℝ, |∑ a ∈ A, Real.sin (2*Real.pi*a*t)| ≤ M)
    (hf : ∑ x ∈ E, f x ^ 2 = 1) : Test E (coeff A f) (2*M) := by
  intro g h hg hh
  have unit (g : ℤ → ℂ) (hg : ∀ x ∈ E, ‖g x‖ ≤ 1) :
      ∑ x ∈ E, ‖(f x:ℂ)*g x‖ ^ 2 ≤ 1 := by
    rw [← hf]
    refine sum_le_sum fun x hx => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hg x hx))
  have hc := op_bound A E M hM _ _ (unit g hg) (unit (fun y => conj (h y)) (by simpa))
  rw [pairing_coeff]
  refine le_trans (le_of_eq (congrArg norm ?_)) hc
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  split_ifs <;> ring

end Operator

theorem edge_bound (A : Finset ℕ) (E : Finset ℤ) (M B : ℝ) (f : ℤ → ℝ)
    (K : ℤ → ℤ → ℝ) (hM : ∀ t : ℝ, |∑ a ∈ A, Real.sin (2*Real.pi*a*t)| ≤ M)
    (hs : ∀ x ∉ E, f x = 0) (hf : ∑ x ∈ E, f x ^ 2 = 1)
    (hK : Cost E (fun x y => (K x y : ℂ)) B) :
    |∑ a ∈ A, ∑ x ∈ E,
      (f x * f (x+a) * K x (x+a) - f x * f (x-a) * K x (x-a))| ≤ 2*M*B := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hb := hK.test _ _ (by positivity : (0:ℝ) ≤ 2*M) (Operator.coeff_test A E M f hM hf)
  rw [Operator.pairing_coeff,mul_comm B] at hb
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  refine le_trans (le_of_eq (congrArg norm ?_)) hb
  simp only [Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  rw [sum_sub_distrib,sum_ite_eq',sum_ite_eq']
  split_ifs with hp hn hn
  · rfl
  · simp [hs _ hn]
  · simp [hs _ hp]
  · simp [hs _ hp,hs _ hn]
end Sine
