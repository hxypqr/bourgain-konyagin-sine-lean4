import Sine.LinearTail

noncomputable section
namespace Sine
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

namespace LinearForms

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "𝕋₁" => AddCircle (1:ℝ)
local notation "μ₁" => (AddCircle.haarAddCircle (T := (1:ℝ)))

def z (d : ℝ) : ℂ := -(g d : ℂ) + Complex.I * h d

theorem z_exp (d : ℝ) :
    z d = Complex.exp ((d:ℂ)*Complex.I) +
      (1/2:ℂ)*Complex.exp (((-2*d:ℝ):ℂ)*Complex.I) - 3/2 := by
  rw [Complex.exp_mul_I,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_cos,
    ← Complex.ofReal_sin,← Complex.ofReal_sin,neg_mul,Real.sin_neg,Real.cos_neg,Real.sin_two_mul]
  unfold z g h
  push_cast
  ring

theorem norm_z (d : ℝ) : ‖z d‖ ≤ 4*d^2 := by
  apply le_trans (norm_add_le _ _)
  rw [norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (g_nonneg d)]
  linarith [abs_h_le d,g_le d]

theorem z_cost (E : Finset ℤ) (u : ℤ → ℝ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    Cost E (fun x y => 1+(a:ℂ)*z (u y-u x)) 1 := by
  have hc := ((Cost.one E).smul ((1-3/2*a:ℝ):ℂ)).add
    (((Cost.expDiff u).smul (a:ℂ)).add
     ((Cost.expDiff (fun x => -2*u x)).smul ((a/2:ℝ):ℂ)))
  refine (hc.mono ?_).congr ?_
  · simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,
      abs_of_nonneg (show 0 ≤ 1-3/2*a by linarith), abs_of_nonneg (by positivity : 0 ≤ a/2)]
    linarith
  · intro x hx y hy
    rw [z_exp,mul_sub (-2:ℝ) (u y)]
    push_cast
    ring

def positiveValue (u : ℕ → ℤ → ℝ) (w : ℕ → ℝ) (x y : ℤ) (i : ℕ) :
    ℂ := w i * z (u i y - u i x)

theorem block_cost (E : Finset ℤ) (I : Finset ℕ) (u : ℕ → ℤ → ℝ) (w : ℕ → ℝ)
    (R : ℝ) (hR : 1 ≤ R) (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1) (t : 𝕋₁) :
    Cost E (fun x y => block I (positiveValue u w x y) (scale R)⁻¹ t) 1 := by
  have hr : 0 < R := by linarith
  have hs : 0 < scale R := by unfold scale; positivity
  have h (i : ℕ) (hi : i ∈ I) :
      Cost E (fun x y => 1 + (((scale R)⁻¹:ℝ):ℂ) * node t * positiveValue u w x y i) 1 := by
    have ha : (scale R)⁻¹ * node t * w i ≤ 1/2 := by
      rw [mul_assoc,inv_mul_le_iff₀ hs]
      apply le_trans (mul_le_of_le_one_right (node_mem t).1 (hw i hi).2)
      apply le_trans (node_mem t).2
      unfold scale
      nlinarith
    refine (z_cost E (u i) _ (mul_nonneg (mul_nonneg (by positivity) (node_mem t).1)
      (hw i hi).1) ha).congr ?_
    intro x _ y _
    unfold positiveValue
    push_cast
    ring
  unfold block
  simpa only [prod_const_one] using Cost.prod I
    (fun i x y => 1 + (((scale R)⁻¹:ℝ):ℂ) * node t * positiveValue u w x y i) (fun _ => 1) h

def amp (R : ℝ) (m : ℕ) := scale R * (3*(m:ℝ)^3)

theorem approx_positiveZ (E : Finset ℤ) (I : Finset ℕ) (u : ℕ → ℤ → ℝ) (w : ℕ → ℝ)
    (R : ℝ) (m : ℕ) (hR : 1 ≤ R) (hm : 1 ≤ m) (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1) :
    ∃ K : ℤ → ℤ → ℂ, Cost E K (amp R m) ∧ ∀ x ∈ E, ∀ y ∈ E,
      (∑ i ∈ I, (u i y - u i x)^2) ≤ R →
      ‖K x y - ∑ i ∈ I, (w i:ℂ) * z (u i y-u i x)‖ ≤ (1/2:ℝ)^m/8 := by
  have hs : 0 ≤ scale R := by unfold scale; positivity
  let F := fun (t : 𝕋₁) x y => W m t * block I (positiveValue u w x y) (scale R)⁻¹ t
  have ht (t : 𝕋₁) : Cost E (F t) (3*(m:ℝ)^3) := by
    exact ((block_cost E I u w R hR hw t).smul (W m t)).mono (by simpa using W_bound m hm t)
  have hc := Cost.integral μ₁ F (fun _ => 3*(m:ℝ)^3) (integrable_const _)
    (fun x _ y _ => integrable_cont (by unfold F; fun_prop)) ht
  refine ⟨_, ((hc.smul (scale R:ℂ)).mono (C := amp R m) ?_), ?_⟩
  · simp [amp,abs_of_nonneg hs]
  · intro x hx y hy hxy
    apply scaled_probe_error I (positiveValue u w x y) R m hR hm
    apply le_trans _ (mul_le_mul_of_nonneg_left hxy (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    unfold positiveValue
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw i hi).2).trans (norm_z _)

theorem approx_positive (E : Finset ℤ) (I : Finset ℕ) (u : ℕ → ℤ → ℝ) (w : ℕ → ℝ)
    (R : ℝ) (m : ℕ) (hR : 1 ≤ R) (hm : 1 ≤ m) (hw : ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1)
    (r : ℝ → ℝ) (α : ℂ) (hα : ‖α‖ = 1) (hr : ∀ d, (α * z d).re = r d) :
    ∃ K : ℤ → ℤ → ℂ, Cost E K (amp R m) ∧ ∀ x ∈ E, ∀ y ∈ E,
      (∑ i ∈ I, (u i y - u i x)^2) ≤ R →
      ‖K x y - ∑ i ∈ I, (w i:ℂ) * (r (u i y-u i x):ℂ)‖ ≤ (1/2:ℝ)^m/8 := by
  obtain ⟨K,hK,eK⟩ := approx_positiveZ E I u w R m hR hm hw
  refine ⟨_, ((hK.smul α).realPart.mono (by rw [hα,one_mul])), ?_⟩
  intro x hx y hy hxy
  have hh := Complex.abs_re_le_norm
    (α * (K x y - ∑ i ∈ I, (w i:ℂ) * z (u i y-u i x)))
  rw [norm_mul,hα,one_mul] at hh
  refine le_trans ?_ (hh.trans (eK x hx y hy hxy))
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  apply le_of_eq
  congr 1
  rw [mul_sub,Complex.sub_re,Complex.ofReal_sub,mul_sum,Complex.re_sum,Complex.ofReal_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [mul_left_comm α,Complex.re_ofReal_mul,hr,Complex.ofReal_mul]

theorem approx_signed (E : Finset ℤ) (I : Finset ℕ) (u : ℕ → ℤ → ℝ) (w : ℕ → ℝ)
    (R : ℝ) (m : ℕ) (hR : 1 ≤ R) (hm : 1 ≤ m) (hw : ∀ i ∈ I, |w i| ≤ 1)
    (r : ℝ → ℝ) (α : ℂ) (hα : ‖α‖ = 1) (hr : ∀ d, (α * z d).re = r d) :
    ∃ K : ℤ → ℤ → ℂ, Cost E K (2*amp R m) ∧ ∀ x ∈ E, ∀ y ∈ E,
      (∑ i ∈ I, (u i y - u i x)^2) ≤ R →
      ‖K x y - ∑ i ∈ I, (w i:ℂ) * (r (u i y-u i x):ℂ)‖ ≤ (1/2:ℝ)^m/4 := by
  obtain ⟨K,hK,eK⟩ := approx_positive E I u (fun i => max (w i) 0) R m hR hm
    (fun i hi => ⟨le_max_right ..,max_le (abs_le.mp (hw i hi)).2 zero_le_one⟩) r α hα hr
  obtain ⟨L,hL,eL⟩ := approx_positive E I u (fun i => max (-w i) 0) R m hR hm
    (fun i hi => ⟨le_max_right ..,max_le (by linarith [(abs_le.mp (hw i hi)).1]) zero_le_one⟩)
    r α hα hr
  refine ⟨_, (hK.add (hL.smul (-1))).mono (by simp;linarith), ?_⟩
  intro x hx y hy hxy
  have hb := (norm_sub_le _ _).trans (add_le_add (eK x hx y hy hxy) (eL x hx y hy hxy))
  refine le_trans (le_of_eq (congrArg norm ?_)) (hb.trans (by linarith))
  have he (i : ℕ) : (w i:ℂ) = (max (w i) 0:ℝ) - ((max (-w i) 0:ℝ):ℂ) := by
    rcases le_total 0 (w i) with hp|hn
    · rw [max_eq_left hp,max_eq_right (neg_nonpos.mpr hp)]
      simp
    · rw [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn)]
      simp
  simp_rw [he,sub_mul,sum_sub_distrib]
  ring


theorem approx_complex (E : Finset ℤ) (I : Finset ℕ) (u : ℕ → ℤ → ℝ) (w : ℕ → ℂ)
    (R : ℝ) (m : ℕ) (hR : 1 ≤ R) (hm : 1 ≤ m) (hw : ∀ i ∈ I, ‖w i‖ ≤ 1)
    (r : ℝ → ℝ) (α : ℂ) (hα : ‖α‖ = 1) (hr : ∀ d, (α * z d).re = r d) :
    ∃ K : ℤ → ℤ → ℂ, Cost E K (10^10 * R^2 * (m:ℝ)^3) ∧ ∀ x ∈ E, ∀ y ∈ E,
      (∑ i ∈ I, (u i y - u i x)^2) ≤ R →
      ‖K x y - ∑ i ∈ I, w i * (r (u i y - u i x):ℂ)‖ ≤ (1/2:ℝ)^m := by
  obtain ⟨K,hK,eK⟩ := approx_signed E I u (fun i => (w i).re) R m hR hm
    (fun i hi => (Complex.abs_re_le_norm _).trans (hw i hi)) r α hα hr
  obtain ⟨L,hL,eL⟩ := approx_signed E I u (fun i => (w i).im) R m hR hm
    (fun i hi => (Complex.abs_im_le_norm _).trans (hw i hi)) r α hα hr
  refine ⟨_, (hK.add (hL.smul Complex.I)).mono ?_, ?_⟩
  · rw [Complex.norm_I]
    unfold amp scale
    nlinarith [mul_nonneg (sq_nonneg R) (by positivity : 0 ≤ (m:ℝ)^3)]
  intro x hx y hy hxy
  have hb := eL x hx y hy hxy
  have hl : ‖Complex.I * (L x y - ∑ i ∈ I, ((w i).im:ℂ) * (r (u i y - u i x):ℂ))‖ ≤
      (1/2:ℝ)^m / 4 := by rw [norm_mul,Complex.norm_I,one_mul];exact hb
  have ht := (norm_add_le _ _).trans (add_le_add (eK x hx y hy hxy) hl)
  have hm' : (0:ℝ) ≤ (1/2:ℝ)^m := by positivity
  refine le_trans (le_of_eq (congrArg norm ?_)) (ht.trans (by linarith))
  have he : (∑ i ∈ I, w i * (r (u i y - u i x):ℂ)) =
      (∑ i ∈ I, ((w i).re:ℂ) * (r (u i y - u i x):ℂ)) +
      Complex.I * ∑ i ∈ I, ((w i).im:ℂ) * (r (u i y - u i x):ℂ) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    conv_lhs => lhs; rw [← Complex.re_add_im (w i)]
    ring
  rw [he]
  ring

end LinearForms

theorem approx_g (E : Finset ℤ) (I : Finset ℕ) (u : ℕ → ℤ → ℝ) (w : ℕ → ℂ)
    (R : ℝ) (m : ℕ) (hR : 1 ≤ R) (hm : 1 ≤ m) (hw : ∀ i ∈ I, ‖w i‖ ≤ 1) :
    ∃ K : ℤ → ℤ → ℂ, Cost E K (10^10 * R^2 * (m:ℝ)^3) ∧ ∀ x ∈ E, ∀ y ∈ E,
      (∑ i ∈ I, (u i y - u i x)^2) ≤ R →
      ‖K x y - ∑ i ∈ I, w i * (g (u i y - u i x):ℂ)‖ ≤ (1/2:ℝ)^m :=
  LinearForms.approx_complex E I u w R m hR hm hw g (-1) (by simp)
    (by intro d; simp [LinearForms.z])

theorem approx_h (E : Finset ℤ) (I : Finset ℕ) (u : ℕ → ℤ → ℝ) (w : ℕ → ℂ)
    (R : ℝ) (m : ℕ) (hR : 1 ≤ R) (hm : 1 ≤ m) (hw : ∀ i ∈ I, ‖w i‖ ≤ 1) :
    ∃ K : ℤ → ℤ → ℂ, Cost E K (10^10 * R^2 * (m:ℝ)^3) ∧ ∀ x ∈ E, ∀ y ∈ E,
      (∑ i ∈ I, (u i y - u i x)^2) ≤ R →
      ‖K x y - ∑ i ∈ I, w i * (h (u i y - u i x):ℂ)‖ ≤ (1/2:ℝ)^m :=
  LinearForms.approx_complex E I u w R m hR hm hw h (-Complex.I) (by simp)
    (by intro d; simp [LinearForms.z])
end Sine
