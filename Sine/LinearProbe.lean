import Sine.KernelExtra
import Sine.Atoms

/-! Endpoint derivative extraction by Fourier projection on the unit circle. -/

noncomputable section
namespace Sine
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

namespace LinearForms

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "𝕋₁" => AddCircle (1:ℝ)
local notation "μ₁" => (AddCircle.haarAddCircle (T := (1:ℝ)))

theorem integrable_cont {V : Type*} [NormedAddCommGroup V] {f : 𝕋₁ → V}
    (h : Continuous f) : Integrable f μ₁ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def W (m : ℕ) (t : 𝕋₁) : ℂ :=
  ∑ k ∈ Icc (-(m:ℤ)) (m:ℤ), -(k:ℂ)^2 * fourier (-k) t

def probe (m : ℕ) (F : 𝕋₁ → ℂ) := ∫ t, W m t * F t ∂μ₁

def node (t : 𝕋₁) := 1 - (fourier 1 t).re

@[fun_prop] theorem W_cont (m : ℕ) : Continuous (W m) := by unfold W; fun_prop

@[fun_prop] theorem node_cont : Continuous node := by unfold node; fun_prop

theorem node_def (t : 𝕋₁) :
    (node t:ℂ) = 1 - (fourier 1 t + fourier (-1) t) / 2 := by
  rw [fourier_neg,Complex.add_conj]
  unfold node
  push_cast
  ring

theorem probe_add (m : ℕ) {F G : 𝕋₁ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    probe m (fun t => F t + G t) = probe m F + probe m G := by
  simp only [probe,mul_add]
  exact integral_add (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop))

theorem probe_smul (m : ℕ) (a : ℂ) (F : 𝕋₁ → ℂ) :
    probe m (fun t => a * F t) = a * probe m F := by
  unfold probe
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)

theorem probe_sum {α : Type*} (m : ℕ) (s : Finset α) (F : α → 𝕋₁ → ℂ)
    (hF : ∀ a ∈ s, Continuous (F a)) :
    probe m (fun t => ∑ a ∈ s, F a t) = ∑ a ∈ s, probe m (F a) := by
  simp only [probe,mul_sum]
  exact integral_finsetSum _ fun i hi => integrable_cont ((W_cont m).mul (hF i hi))

theorem probe_char (m : ℕ) (n : ℤ) (hn : -(m:ℤ) ≤ n ∧ n ≤ m) :
    probe m (fourier n) = -(n:ℂ)^2 := by
  simp only [probe,W,sum_mul]
  rw [integral_finsetSum]
  · have he (k : ℤ) : (∫ t : 𝕋₁, -(k:ℂ)^2 * fourier (-k) t * fourier n t ∂μ₁) =
        -(k:ℂ)^2 * (Pi.single n 1 : ℤ → ℂ) k := by
      simp only [mul_assoc,integral_const_mul]
      rw [← fourierCoeff_fourier (T := (1:ℝ)) n]
      rfl
    simp_rw [he]
    simp [Pi.single_apply,mul_ite,mem_Icc,hn]
  · exact fun _ _ => integrable_cont (by fun_prop)

theorem char_norm (n : ℤ) (t : 𝕋₁) : ‖fourier n t‖ = 1 := by simp [fourier_apply]

theorem node_mem (t : 𝕋₁) : 0 ≤ node t ∧ node t ≤ 2 := by
  have h := Complex.abs_re_le_norm (fourier 1 t)
  rw [char_norm,abs_le] at h
  unfold node
  constructor <;> linarith

theorem W_bound (m : ℕ) (hm : 1 ≤ m) (t : 𝕋₁) : ‖W m t‖ ≤ 3*(m:ℝ)^3 := by
  calc
    _ ≤ ∑ _k ∈ Icc (-(m:ℤ)) (m:ℤ), (m:ℝ)^2 := by
      apply norm_sum_le_of_le
      intro k hk
      have hk' : |(k:ℝ)| ≤ m := by
        rw [abs_le]
        exact_mod_cast mem_Icc.mp hk
      rw [norm_mul,norm_neg,norm_pow,char_norm,mul_one,Complex.norm_intCast]
      gcongr
    _ ≤ _ := by
      rw [sum_const,Int.card_Icc,nsmul_eq_mul,show ((m:ℤ)+1- -(m:ℤ)).toNat = 2*m+1 by omega]
      push_cast
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) (sub_nonneg.mpr hm')]

private theorem moment_aux (m d : ℕ) (k : ℤ)
    (hk : -(m:ℤ)+(d:ℤ) ≤ k ∧ k+(d:ℤ) ≤ m) :
    probe m (fun t => fourier k t * (node t:ℂ)^d) =
      if d = 0 then -(k:ℂ)^2 else if d = 1 then 1 else 0 := by
  induction d generalizing k with
  | zero =>
    simpa only [pow_zero,mul_one,ite_true] using probe_char m k (by omega)
  | succ d ih =>
    have he (t : 𝕋₁) : fourier k t * (node t:ℂ)^(d+1) =
        fourier k t * (node t:ℂ)^d +
        (-1/2:ℂ) * (fourier (k+1) t * (node t:ℂ)^d + fourier (k+ -1) t * (node t:ℂ)^d) := by
      rw [pow_succ,node_def,fourier_add,fourier_add]
      ring
    simp_rw [he]
    rw [probe_add _ (by fun_prop) (by fun_prop),probe_smul,probe_add _ (by fun_prop) (by fun_prop),
      ih k (by omega),ih (k+1) (by omega),ih (k+ -1) (by omega)]
    by_cases hd : d = 0
    · subst d
      norm_num
      ring
    · have hh : d+1 ≠ 1 := by omega
      simp only [if_neg hd,if_neg hh,Nat.succ_ne_zero,↓reduceIte]
      split <;> norm_num

theorem moment (m d : ℕ) (hd : d ≤ m) :
    probe m (fun t => (node t:ℂ)^d) = if d = 1 then 1 else 0 := by
  have h := moment_aux m d 0 (by omega)
  by_cases he : d = 0
  · simpa [he,fourier_zero] using h
  · simpa [he,fourier_zero] using h

theorem probe_bound (m : ℕ) (hm : 1 ≤ m) (F : 𝕋₁ → ℂ)
    (C : ℝ) (h : ∀ t, ‖F t‖ ≤ C) : ‖probe m F‖ ≤ 3*(m:ℝ)^3*C := by
  have hh (t : 𝕋₁) : ‖W m t * F t‖ ≤ 3*(m:ℝ)^3*C := by
    rw [norm_mul]
    exact mul_le_mul (W_bound m hm t) (h t) (norm_nonneg _) (by positivity)
  have h' := norm_integral_le_of_norm_le (μ := μ₁) (integrable_const _)
    (Filter.Eventually.of_forall hh)
  simpa [probe] using h'

end LinearForms
end Sine
