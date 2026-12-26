import Mathlib

/-! A compact interval average detects every crowded dyadic band.
The factor π suffices for the exponent calculation. -/
noncomputable section
namespace Sine
open Real Finset MeasureTheory

def signal (A : Finset ℕ) (t : ℝ) : ℝ := ∑ a ∈ A, sin (2*π*a*t)

def maximum (A : Finset ℕ) : ℝ := ⨆ t : ℝ, |signal A t|

def dyadic (A : Finset ℕ) : ℕ :=
  A.sup (fun a => (A.filter (fun b => a ≤ b ∧ b ≤ 2*a)).card)

lemma signal_le (A : Finset ℕ) (t : ℝ) : |signal A t| ≤ maximum A := by
  refine le_ciSup (f := fun s : ℝ => |signal A s|) ⟨A.card, ?_⟩ t
  rintro _ ⟨s,rfl⟩
  exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum (s := A) (fun (a : ℕ) _ => abs_sin_le_one (2*π*a*s)))

lemma maximum_nonneg (A : Finset ℕ) : 0 ≤ maximum A :=
  (abs_nonneg _).trans (signal_le A 0)

lemma dyadic_bounds {A : Finset ℕ} (hA : A.Nonempty) :
    1 ≤ dyadic A ∧ dyadic A ≤ A.card := by
  obtain ⟨a,ha⟩ := hA
  constructor
  · exact le_trans (card_pos.mpr ⟨a, mem_filter.mpr ⟨ha,le_rfl,by omega⟩⟩)
      (le_sup (f := fun i => (A.filter fun b => i ≤ b ∧ b ≤ 2*i).card) ha)
  · exact Finset.sup_le fun i _ => card_filter_le _ _

lemma band_le {A : Finset ℕ} {u : ℝ} (_hu : 0 < u) :
    (A.filter (fun a : ℕ => u ≤ (a:ℝ) ∧ (a:ℝ) ≤ 2*u)).card ≤ dyadic A := by
  let S := A.filter (fun a : ℕ => u ≤ (a:ℝ) ∧ (a:ℝ) ≤ 2*u)
  by_cases he : S.Nonempty
  · let k := S.min' he
    have hk : k ∈ S := min'_mem _ _
    refine le_trans ?_ (le_sup (s := A)
      (f := fun i => (A.filter fun b => i ≤ b ∧ b ≤ 2*i).card) (mem_filter.mp hk).1)
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨(mem_filter.mp hi).1, min'_le _ _ hi, ?_⟩
    have := (mem_filter.mp hi).2.2.trans
      (mul_le_mul_of_nonneg_left (mem_filter.mp hk).2.1 (by norm_num : (0:ℝ) ≤ 2))
    exact_mod_cast this
  · change S.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp he]

lemma avg_sine {r : ℝ} (hr : 0 < r) :
    (∫ t in (0:ℝ)..1, sin (r*t)) = (1 - cos r)/r := by
  rw [intervalIntegral.integral_comp_mul_left sin hr.ne', integral_sin]
  simp [div_eq_mul_inv, mul_comm]

theorem band_max {A : Finset ℕ} (h0 : 0 ∉ A) {u : ℝ} (hu : 0 < u) :
    ((A.filter (fun a : ℕ => u ≤ (a:ℝ) ∧ (a:ℝ) ≤ 2*u)).card : ℝ) ≤ π * maximum A := by
  let r (a : ℕ) : ℝ := π*a/(2*u)
  have hr (a : ℕ) (ha : a ∈ A) : 0 < r a := by
    have : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; exact h0 ha)
    unfold r
    positivity
  have hi (a : ℕ) (_ : a ∈ A) :
      IntervalIntegrable (fun t => sin (r a*t)) volume 0 1 :=
    (by fun_prop : Continuous (fun t => sin (r a*t))).intervalIntegrable _ _
  rw [← div_le_iff₀' pi_pos, card_filter, Nat.cast_sum, Finset.sum_div]
  calc
    _ ≤ ∑ a ∈ A, ∫ t in (0:ℝ)..1, sin (r a*t) := by
      refine sum_le_sum fun a ha => ?_
      rw [avg_sine (hr a ha)]
      split_ifs with h
      · norm_num
        have h₁ : π/2 ≤ r a := by
          unfold r
          rw [le_div_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h.1 pi_pos.le]
        have h₂ : r a ≤ π := by
          unfold r
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h.2 pi_pos.le]
        have ht := cos_nonpos_of_pi_div_two_le_of_le h₁ (by linarith [pi_pos])
        rw [← one_div, div_le_div_iff₀ pi_pos (hr a ha)]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg ht pi_pos.le]
      · simpa using div_nonneg (sub_nonneg.mpr (cos_le_one (r a))) (hr a ha).le
    _ = ∫ t in (0:ℝ)..1, ∑ a ∈ A, sin (r a*t) := (intervalIntegral.integral_finsetSum hi).symm
    _ ≤ ∫ _ in (0:ℝ)..1, maximum A := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous (fun t => ∑ a ∈ A, sin (r a*t))).intervalIntegrable _ _)
        intervalIntegrable_const (fun x _ => ?_)
      refine le_trans ?_ ((le_abs_self _).trans (signal_le A (x/(4*u))))
      exact le_of_eq (sum_congr rfl (fun a _ => congrArg sin (by unfold r; field_simp; ring)))
    _ = maximum A := by simp

theorem dyadic_max {A : Finset ℕ} (h0 : 0 ∉ A) : (dyadic A : ℝ) ≤ π * maximum A := by
  by_cases hA : A.Nonempty
  · obtain ⟨a,ha,e⟩ := exists_mem_eq_sup A hA (fun i => (A.filter fun b => i ≤ b ∧ b ≤ 2*i).card)
    have ha' : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; exact h0 ha)
    unfold dyadic
    rw [e]
    have hh (x : ℕ) : (x:ℝ) ≤ 2*a ↔ x ≤ 2*a := by norm_cast
    simpa only [Nat.cast_le, hh] using band_max h0 (by exact_mod_cast ha' : (0:ℝ) < a)
  · simp [dyadic,not_nonempty_iff_eq_empty.mp hA,mul_nonneg pi_pos.le (maximum_nonneg _)]

end Sine
