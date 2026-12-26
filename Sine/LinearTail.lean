import Sine.LinearProbe

noncomputable section
namespace Sine
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

namespace LinearForms

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "𝕋₁" => AddCircle (1:ℝ)
local notation "μ₁" => (AddCircle.haarAddCircle (T := (1:ℝ)))

def block (I : Finset ℕ) (v : ℕ → ℂ) (a : ℝ) (t : 𝕋₁) : ℂ :=
  ∏ i ∈ I, (1 + ((a:ℂ) * node t) * v i)

def trunc (I : Finset ℕ) (v : ℕ → ℂ) (a : ℝ) (m : ℕ) (t : 𝕋₁) : ℂ :=
  ∑ S ∈ I.powerset with S.card ≤ m, ∏ i ∈ S, (((a:ℂ) * node t) * v i)

@[fun_prop] theorem block_cont (I : Finset ℕ) (v : ℕ → ℂ) (a : ℝ) :
    Continuous (block I v a) := by unfold block; fun_prop

@[fun_prop] theorem trunc_cont (I : Finset ℕ) (v : ℕ → ℂ) (a : ℝ) (m : ℕ) :
    Continuous (trunc I v a m) := by unfold trunc; fun_prop

theorem probe_trunc (I : Finset ℕ) (v : ℕ → ℂ) (a : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    probe m (trunc I v a m) = (a:ℂ) * ∑ i ∈ I, v i := by
  unfold trunc
  rw [probe_sum]
  · let U := I.powerset.filter fun S => S.card ≤ m
    let F := fun S : Finset ℕ => (a:ℂ)^S.card * ∏ i ∈ S, v i
    have he (S : Finset ℕ) (hS : S ∈ U) :
        probe m (fun t => ∏ i ∈ S, (a:ℂ) * node t * v i) =
          if S.card = 1 then F S else 0 := by
      have he' (t : 𝕋₁) : (∏ i ∈ S, (a:ℂ) * node t * v i) = F S * (node t:ℂ)^S.card := by
        rw [prod_mul_distrib,prod_const,mul_pow]
        unfold F
        ring
      simp_rw [he']
      rw [probe_smul,moment m _ (mem_filter.mp hS).2]
      split <;> simp
    rw [sum_congr (rfl : U = U) he,← sum_filter]
    have hs : U.filter (fun S => S.card = 1) = powersetCard 1 I := by
      ext S
      simp only [U, mem_filter,mem_powersetCard,mem_powerset]
      grind
    rw [hs,powersetCard_one,sum_map,mul_sum]
    simp [F]
  · exact fun _ _ => by fun_prop

theorem trunc_error (I : Finset ℕ) (v : ℕ → ℂ) (a : ℝ) (m : ℕ)
    (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) (ha : 0 ≤ a)
    (hv : 2*a*(∑ i ∈ I, ‖v i‖) ≤ q) (t : 𝕋₁) :
    ‖block I v a t - trunc I v a m t‖ ≤ 3*q^(m+1) := by
  let f (i : ℕ) := (a:ℂ) * node t * v i
  let b (i : ℕ) := ‖f i‖ / q
  let U := I.powerset.filter fun S => ¬ S.card ≤ m
  have hb (i : ℕ) : 0 ≤ b i := by unfold b; positivity
  have hv' : (∑ i ∈ I, b i) ≤ 1 := by
    unfold b
    rw [← sum_div,div_le_one hq]
    apply le_trans _ hv
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    dsimp [f]
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ha,abs_of_nonneg (node_mem t).1,mul_comm 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (node_mem t).2 ha) (norm_nonneg _)
  have hsum : (∑ S ∈ I.powerset, ∏ i ∈ S, b i) ≤ 3 := by
    rw [← prod_one_add]
    apply le_trans (prod_le_prod (g := fun i => Real.exp (b i))
      (fun i _ => add_nonneg zero_le_one (hb i))
      (fun i _ => by linarith [Real.add_one_le_exp (b i)]))
    rw [← Real.exp_sum]
    exact (Real.exp_le_exp.mpr hv').trans (by linarith [Real.exp_one_lt_d9])
  have he : block I v a t - trunc I v a m t = ∑ S ∈ U, ∏ i ∈ S, f i := by
    apply sub_eq_iff_eq_add.mpr
    unfold block
    rw [prod_one_add,add_comm]
    exact (sum_filter_add_sum_filter_not I.powerset (fun S => S.card ≤ m)
      (fun S => ∏ i ∈ S, f i)).symm
  rw [he,mul_comm]
  apply le_trans (b := ∑ S ∈ U, q^(m+1) * ∏ i ∈ S, b i)
  · apply norm_sum_le_of_le
    intro S hS
    have hd : m+1 ≤ S.card := Nat.lt_of_not_ge (mem_filter.mp hS).2
    have hf (i : ℕ) : ‖f i‖ = q * b i := by unfold b; field_simp
    rw [norm_prod]
    simp_rw [hf]
    rw [prod_mul_distrib,prod_const]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hq' hd)
      (prod_nonneg fun i _ => hb i)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun S _ _ => prod_nonneg fun i _ => hb i)).trans hsum) (by positivity)

def scale (R : ℝ) := 10^7 * R^2

private theorem error_num (R : ℝ) (hR : 1 ≤ R) (m : ℕ) (hm : 1 ≤ m) :
    scale R * (3*(m:ℝ)^3 * (3*(1/(10^6*R))^(m+1))) ≤ (1/2:ℝ)^m / 8 := by
  have hr : 0 < R := by linarith
  have h1 : (m:ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have h2 : R ^ 2 ≤ R ^ (m+1) := pow_le_pow_right₀ hR (by omega)
  have h3 : (720:ℝ) ≤ 720^m := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 720) hm
  unfold scale
  rw [div_pow,div_pow,mul_pow (10^6:ℝ),one_pow,one_pow,pow_succ (10^6:ℝ)]
  field_simp
  have h4 : 720*(m:ℝ)^3*2^m ≤ (10^6:ℝ)^m := by
    calc
      _ ≤ (720:ℝ)^m * (2^m)^3 * 2^m := by gcongr
      _ = (720 * 2^3 * 2 : ℝ)^m := by rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm m]
      _ ≤ _ := by gcongr; norm_num
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg R),
    mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ (10^6:ℝ)^m)]

theorem scaled_probe_error (I : Finset ℕ) (v : ℕ → ℂ) (R : ℝ) (m : ℕ) (hR : 1 ≤ R)
    (hm : 1 ≤ m) (hv : (∑ i ∈ I, ‖v i‖) ≤ 4*R) :
    ‖(scale R:ℂ) * probe m (block I v (scale R)⁻¹) - ∑ i ∈ I, v i‖ ≤ (1/2:ℝ)^m / 8 := by
  have hr : 0 < R := by linarith
  have hs : 0 < scale R := by unfold scale; positivity
  let q := 1/(10^6*R)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hv' : 2*(scale R)⁻¹ * (∑ i ∈ I, ‖v i‖) ≤ q := by
    apply le_trans (mul_le_mul_of_nonneg_left hv (by positivity))
    unfold q scale
    field_simp
    norm_num
  let F := block I v (scale R)⁻¹
  let G := trunc I v (scale R)⁻¹ m
  have he : probe m (fun t => F t - G t) = probe m F - probe m G := by
    simp only [probe,mul_sub]
    exact integral_sub (integrable_cont (by unfold F; fun_prop)) (integrable_cont (by unfold G; fun_prop))
  have hb := probe_bound m hm (fun t => F t - G t) _ (trunc_error I v _ m q hq hq'
    (by positivity) hv')
  rw [he] at hb
  have hh := mul_le_mul_of_nonneg_left hb hs.le
  refine le_trans ?_ (hh.trans (error_num R hR m hm))
  conv_rhs => lhs; rw [← abs_of_pos hs, ← Real.norm_eq_abs, ← Complex.norm_real]
  rw [← norm_mul]
  unfold F G
  rw [mul_sub,probe_trunc _ _ _ _ hm,Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀
    (show (scale R:ℂ) ≠ 0 by exact_mod_cast hs.ne'),one_mul]

end LinearForms
end Sine
