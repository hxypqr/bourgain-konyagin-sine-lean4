import Sine.KernelOrder
import Sine.KernelExtra

/-! Exact dyadic factorization of the asymmetric cap.
The strict order on dyadic levels has cost bounded by the number of
binary digits, the diagonal uses a layer cake, and the tail is geometric. -/

noncomputable section
namespace Sine
open Finset

namespace Dyadic

private theorem level_exists (D : ℕ) (u : ℝ) (hl : 1 ≤ 2^D * u) (hu : u ≤ 1) :
    ∃ i ≤ D, 1/2 ≤ (2:ℝ)^i * u ∧ (2:ℝ)^i * u ≤ 1 := by
  induction D generalizing u with
  | zero => exact ⟨0,le_rfl, by simpa using le_trans (by norm_num : (1:ℝ)/2 ≤ 1) hl, by simpa⟩
  | succ D ih =>
    by_cases he : 1/2 ≤ u
    · exact ⟨0,Nat.zero_le _,by simpa using he,by simpa⟩
    rw [pow_succ,mul_assoc] at hl
    obtain ⟨i,hi,hu',hv'⟩ := ih (2*u) hl (by linarith)
    exact ⟨i+1,by omega,by rwa [pow_succ,mul_assoc],by rwa [pow_succ,mul_assoc]⟩

private theorem levels (E : Finset ℤ) (D : ℕ) (u : ℤ → ℝ)
    (hu : ∀ x ∈ E, 1 ≤ (2:ℝ)^D * u x ∧ u x ≤ 1) :
    ∃ i : ℤ → ℕ, ∀ x ∈ E,
      i x ≤ D ∧ 1/2 ≤ (2:ℝ)^(i x) * u x ∧ (2:ℝ)^(i x) * u x ≤ 1 := by
  have h : ∀ x, ∃ d : ℕ, x ∈ E →
      d ≤ D ∧ 1/2 ≤ (2:ℝ)^d * u x ∧ (2:ℝ)^d * u x ≤ 1 := by
    intro x
    by_cases hx : x ∈ E
    · obtain ⟨d,hd⟩ := level_exists D (u x) (hu x hx).1 (hu x hx).2
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0,fun h' => (hx h').elim⟩
  exact Classical.skolem.mp h

private theorem scaled_ratio {u v z w : ℝ} {i j d : ℕ}
    (hz : (2:ℝ)^i * u = z) (hw : (2:ℝ)^j * v = w) (hd : i = j+d) :
    (1/2:ℝ)^d * (z / w) = u / v := by
  subst z w i
  rw [pow_add,div_pow,one_pow]
  by_cases hv : v = 0
  · simp [hv]
  field_simp

private theorem tail_le {u v z w : ℝ} {i j : ℕ} (h : j < i)
    (hz : (2:ℝ)^i * u = z) (hw : (2:ℝ)^j * v = w)
    (hz' : z ≤ 1) (hw' : 1/2 ≤ w) : u / v ≤ 1 := by
  rw [← scaled_ratio hz hw (show i = j + (i-j) by omega)]
  have hp : (1/2:ℝ)^(i-j) ≤ (1/2:ℝ)^1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hr : z / w ≤ 2 := (div_le_iff₀ (by linarith : 0 < w)).mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ (1/2:ℝ)^(i-j))]

private theorem cap_eq (u v z w : ℝ) (i j D : ℕ) (hi : i ≤ D)
    (hz : (2:ℝ)^i * u = z) (hw : (2:ℝ)^j * v = w)
    (hz' : 1/2 ≤ z ∧ z ≤ 1) (hw' : 1/2 ≤ w ∧ w ≤ 1) :
    (if i < j then (1:ℂ) else 0) +
    (if i = j then 1 else 0) * (↑(min z w) * ((w:ℂ)⁻¹)) +
    (∑ d ∈ Ico 1 (D+1), ((1/2:ℝ)^d : ℂ) *
      ((if i = j+d then 1 else 0) * ((z:ℂ) * (w:ℂ)⁻¹))) =
    ((min 1 (u/v) : ℝ) : ℂ) := by
  have hp : 0 < w := by linarith [hw'.1]
  have hu : 0 < u := pos_of_mul_pos_right (hz.symm ▸ (by linarith [hz'.1] : 0 < z)) (by positivity)
  have hv : 0 < v := pos_of_mul_pos_right (hw.symm ▸ hp) (by positivity)
  have noTail (h : i ≤ j) :
      (∑ d ∈ Ico 1 (D+1), ((1/2:ℝ)^d : ℂ) *
        ((if i = j+d then 1 else 0) * ((z:ℂ) * (w:ℂ)⁻¹))) = 0 := by
    refine sum_eq_zero fun d hd => ?_
    have := (mem_Ico.mp hd).1
    simp [show i ≠ j+d by omega]
  rcases lt_trichotomy i j with h|h|h
  · have hh := tail_le h hw hz hw'.2 hz'.1
    have h' : 1 ≤ u / v := (one_le_div hv).mpr ((div_le_one hu).mp hh)
    rw [noTail h.le,if_pos h,if_neg h.ne,min_eq_left h']
    simp
  · rw [noTail h.le,if_neg (by omega : ¬ i < j),if_pos h]
    have hr : z / w = u / v := by simpa using scaled_ratio hz hw (d := 0) (by omega)
    have hr' : min 1 (z / w) = min z w / w := by
      rw [← min_div_div_right hp.le,div_self hp.ne', min_comm]
    rw [← hr, hr']
    simp [div_eq_mul_inv]
  · rw [if_neg (by omega : ¬ i < j),if_neg h.ne',min_eq_right (tail_le h hz hw hz'.2 hw'.1)]
    rw [sum_eq_single_of_mem (i-j) (mem_Ico.mpr ⟨by omega,by omega⟩)]
    · rw [if_pos (show i = j+(i-j) by omega)]
      simp only [zero_mul,zero_add,one_mul]
      rw [← scaled_ratio hz hw (show i = j+(i-j) by omega)]
      push_cast
      rw [div_eq_mul_inv (z : ℂ)]
    · intro d hd hne
      simp [show i ≠ j+d by omega]

theorem cost (E : Finset ℤ) (D : ℕ) (u v : ℤ → ℝ)
    (hu : ∀ x ∈ E, 1 ≤ (2:ℝ)^D * u x ∧ u x ≤ 1)
    (hv : ∀ y ∈ E, 1 ≤ (2:ℝ)^D * v y ∧ v y ≤ 1) :
    Cost E (fun x y => ((min 1 (u x / v y) : ℝ) : ℂ)) ((Nat.log 2 D:ℝ)+5) := by
  obtain ⟨i,hi⟩ := levels E D u hu
  obtain ⟨j,hj⟩ := levels E D v hv
  let z := fun x => (2:ℝ)^(i x) * u x
  let w := fun y => (2:ℝ)^(j y) * v y
  have hz (x : ℤ) (hx : x ∈ E) : 0 ≤ z x ∧ z x ≤ 1 :=
    ⟨le_trans (by norm_num) (hi x hx).2.1, (hi x hx).2.2⟩
  have hw (y : ℤ) (hy : y ∈ E) : 1/2 ≤ w y ∧ w y ≤ 1 := (hj y hy).2
  have he := Cost.ltLabel E (Nat.log 2 D).succ i j
    (fun x hx => lt_of_le_of_lt (hi x hx).1 (Nat.lt_pow_succ_log_self (by norm_num) D))
    (fun y hy => lt_of_le_of_lt (hj y hy).1 (Nat.lt_pow_succ_log_self (by norm_num) D))
  have hwc : Cost E (fun _ y => (w y : ℂ)⁻¹) 2 := by
    have hc := Cost.rankOne (E := E) (fun _ => 1)
      (fun y => (w y : ℂ)⁻¹ / 2) (by simp) (by
        intro y hy
        have hp : 0 < w y := by linarith [(hw y hy).1]
        rw [norm_div, norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
        norm_num
        exact (div_le_one (by norm_num)).mpr ((inv_le_iff_one_le_mul₀ hp).mpr (by linarith [(hw y hy).1])))
    refine ((hc.smul 2).mono (by norm_num)).congr ?_
    intros
    ring
  have hzc : Cost E (fun x _ => (z x : ℂ)) 1 := by
    simpa only [mul_one] using Cost.rankOne (E := E) (fun x => (z x:ℂ)) (fun _ => 1)
      (by intro x hx; simpa [abs_of_nonneg (hz x hx).1] using (hz x hx).2) (by simp)
  have hmc := Cost.minReal z w hz (fun y hy =>
    ⟨le_trans (by norm_num) (hw y hy).1,(hw y hy).2⟩)
  have hdiag := (Cost.eqLabel E i j).mul (hmc.mul hwc)
  have ht := Cost.sum (E := E) (Ico 1 (D+1)) (fun d x y =>
    ((1/2:ℝ)^d : ℂ) * ((if i x = j y+d then 1 else 0) * ((z x:ℂ) * (w y:ℂ)⁻¹)))
    (fun d => (1/2:ℝ)^d * 2) (fun d hd =>
    (((Cost.eqLabel E i (fun y => j y+d)).mul (hzc.mul hwc)).smul ((1/2:ℝ)^d : ℂ)).mono
      (by simp))
  have hs := geom_sum_Ico_le_of_lt_one (m := 1) (n := D+1)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  norm_num at hs
  refine (((he.add hdiag).add ht).mono ?_).congr ?_
  · rw [← sum_mul,Nat.cast_succ]
    linarith
  · intro x hx y hy
    exact cap_eq (u x) (v y) (z x) (w y) (i x) (j y) D
      (hi x hx).1 rfl rfl (hi x hx).2 (hj y hy).2

end Dyadic
private theorem dyadic_cost_le_log (N : ℕ) (hN : 2 ≤ N) :
    (Nat.log 2 (N*(N+1)) : ℝ) + 5 ≤ 16 * Real.log (2 * (N:ℝ)) := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h := Nat.pow_log_le_self 2 (show N*(N+1) ≠ 0 by positivity)
  have ha : (2:ℝ)^Nat.log 2 (N*(N+1)) ≤ (N : ℝ)*(N+1) := by exact_mod_cast h
  have hb := Real.log_le_log (by positivity : (0:ℝ) < 2^Nat.log 2 (N*(N+1)))
    (ha.trans (by nlinarith : (N:ℝ)*(N+1) ≤ (2*(N:ℝ))^2))
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at hb
  have hc := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2*(N:ℝ) by linarith)
  have hd := Real.log_two_gt_d9
  have he := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by linarith)
    (by positivity : (0:ℝ) ≤ (Nat.log 2 (N*(N+1)) : ℝ))
  linarith

theorem cap_cost (E : Finset ℤ) (N : ℕ) (p : ℝ) (P : ℤ → ℝ)
    (hN : 2 ≤ N) (hlo : 1 / (N:ℝ)^2 ≤ p) (hhi : p ≤ 1/2)
    (hP : ∀ x ∈ E, p^N ≤ P x ∧ P x ≤ 1) :
    Cost E (fun x y => ((min 1 (Real.sqrt p * Real.sqrt (P x) / Real.sqrt (P y)) : ℝ) : ℂ))
      (16 * Real.log (2 * N)) := by
  have hn : (0:ℝ) < N := by positivity
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hlo
  have hsp := Real.sqrt_nonneg p
  have hsp' : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hh : 1 ≤ (2:ℝ)^N * Real.sqrt p := by
    have hn' : (N:ℝ) ≤ 2^N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    have hp' : 1 / (N:ℝ) ≤ Real.sqrt p := by
      rw [Real.le_sqrt (by positivity) hp.le, div_pow, one_pow]
      exact hlo
    exact le_trans ((div_le_iff₀' hn).mp hp') (mul_le_mul_of_nonneg_right hn' hsp)
  have hu (x : ℤ) (hx : x ∈ E) :
      1 ≤ (2:ℝ)^(N*(N+1)) * (Real.sqrt p * Real.sqrt (P x)) ∧
      Real.sqrt p * Real.sqrt (P x) ≤ 1 := by
    constructor
    · have hl : Real.sqrt p ^ N ≤ Real.sqrt (P x) := by
        rw [Real.le_sqrt (by positivity) (le_trans (by positivity) (hP x hx).1),
          ← pow_mul,mul_comm N, pow_mul, Real.sq_sqrt hp.le]
        exact (hP x hx).1
      have hb := one_le_pow₀ hh (n := N+1)
      rw [mul_pow,← pow_mul,pow_succ' (Real.sqrt p)] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hsp) (by positivity))
    · exact mul_le_one₀ hsp' (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (hP x hx).2)
  have hv (y : ℤ) (hy : y ∈ E) :
      1 ≤ (2:ℝ)^(N*(N+1)) * Real.sqrt (P y) ∧ Real.sqrt (P y) ≤ 1 := by
    exact ⟨(hu y hy).1.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) hsp') (by positivity)),
      Real.sqrt_le_one.mpr (hP y hy).2⟩
  exact (Dyadic.cost E _ _ _ hu hv).mono (dyadic_cost_le_log N hN)
end Sine
