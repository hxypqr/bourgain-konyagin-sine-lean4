import Sine.Kernel

noncomputable section
namespace Sine
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

namespace Cost
variable {E : Finset ℤ} {K L : ℤ → ℤ → ℂ} {B C : ℝ}

theorem conjugate (hK : Cost E K B) : Cost E (fun x y => conj (K x y)) B := by
  refine ⟨hK.nonneg, fun D t ht hD => ?_⟩
  have hD' : Test E (fun x y => conj (D x y)) t := by
    intro g h hg hh
    have he := hD (fun x => conj (g x)) (fun y => conj (h y))
      (by simpa) (by simpa)
    rw [← Complex.norm_conj] at he
    simpa only [pairing, map_sum, map_mul, starRingEnd_self_apply] using he
  have he := hK.test _ t ht hD'
  rw [← Complex.norm_conj] at he
  simpa only [pairing, map_sum, map_mul, starRingEnd_self_apply] using he

theorem realPart (hK : Cost E K B) : Cost E (fun x y => ((K x y).re : ℂ)) B := by
  have hh := (hK.add hK.conjugate).smul ((2:ℂ)⁻¹)
  refine (hh.mono (by simp; linarith)).congr ?_
  intro x hx y hy
  rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem expDiff (u : ℤ → ℝ) :
    Cost E (fun x y => Complex.exp (((u y-u x : ℝ) : ℂ) * Complex.I)) 1 := by
  refine (rankOne (E := E) (fun x => Complex.exp (((-u x : ℝ) : ℂ) * Complex.I))
    (fun x => Complex.exp ((u x : ℂ) * Complex.I)) (by intro x _; exact (Complex.norm_exp_ofReal_mul_I _).le) (by simp)).congr ?_
  intro x hx y hy
  rw [← Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_neg]
  congr 1
  ring

theorem integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (K : α → ℤ → ℤ → ℂ) (B : α → ℝ)
    (hB : Integrable B μ)
    (hi : ∀ x ∈ E, ∀ y ∈ E, Integrable (fun a => K a x y) μ)
    (h : ∀ a, Cost E (K a) (B a)) :
    Cost E (fun x y => ∫ a, K a x y ∂μ) (∫ a, B a ∂μ) := by
  refine ⟨integral_nonneg (fun a => (h a).nonneg), fun D t ht hD => ?_⟩
  have he : pairing E D (fun x y => ∫ a, K a x y ∂μ) =
      ∫ a, pairing E D (K a) ∂μ := by
    simp only [pairing]
    rw [integral_finsetSum]
    · refine sum_congr rfl fun x hx => ?_
      rw [integral_finsetSum]
      · simp only [integral_const_mul]
      · exact fun y hy => (hi x hx y hy).const_mul _
    · exact fun x hx => integrable_finsetSum _ fun y hy => (hi x hx y hy).const_mul _
  rw [he, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hB.mul_const _)
    (Filter.Eventually.of_forall fun a => (h a).test _ _ ht hD)

/-- Layer-cake representation of a pointwise minimum. -/
theorem minReal (u v : ℤ → ℝ) (hu : ∀ x ∈ E, 0 ≤ u x ∧ u x ≤ 1)
    (hv : ∀ y ∈ E, 0 ≤ v y ∧ v y ≤ 1) :
    Cost E (fun x y => ((min (u x) (v y) : ℝ) : ℂ)) 1 := by
  let K := fun (a : ℝ) (x y : ℤ) =>
    (Set.Icc (0:ℝ) (min (u x) (v y))).indicator (fun _ => (1:ℂ)) a
  let B := (Set.Icc (0:ℝ) 1).indicator (fun _ => (1:ℝ))
  have hi (x : ℤ) (_ : x ∈ E) (y : ℤ) (_ : y ∈ E) :
      Integrable (fun a => K a x y) := by
    exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hb : Integrable B :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hc (a : ℝ) : Cost E (K a) (B a) := by
    by_cases ha : a ∈ Set.Icc (0:ℝ) 1
    · dsimp [B]
      rw [Set.indicator_of_mem ha]
      refine (rankOne (E := E) (fun x => if a ≤ u x then 1 else 0)
        (fun y => if a ≤ v y then 1 else 0) (by intro x _; split <;> simp)
        (by intro y _; split <;> simp)).congr ?_
      intro x hx y hy
      simp [K,Set.indicator,Set.mem_Icc,ha.1,ite_and]
      split_ifs <;> rfl
    · dsimp [B]
      rw [Set.indicator_of_notMem ha]
      refine (zero E).congr ?_
      intro x hx y hy
      have hn : a ∉ Set.Icc 0 (min (u x) (v y)) :=
        fun hh => ha ⟨hh.1,hh.2.trans ((min_le_left ..).trans (hu x hx).2)⟩
      exact (Set.indicator_of_notMem hn _).symm
  have hc' := integral volume K B hb hi hc
  have hb' : (∫ a, B a) = 1 := by
    dsimp [B]
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc]
    norm_num
  rw [hb'] at hc'
  refine hc'.congr ?_
  intro x hx y hy
  dsimp [K]
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    sub_zero,max_eq_left (le_min (hu x hx).1 (hv y hy).1),Complex.real_smul,mul_one]

end Cost
end Sine
