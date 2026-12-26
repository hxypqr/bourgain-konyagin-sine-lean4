import Sine.Triangular

/-! Approximation on a restricted domain with a global cost budget. -/
noncomputable section
namespace Sine
open Finset

abbrev Mat := ℤ → ℤ → ℂ
structure Near (E : Finset ℤ) (P : ℤ → ℤ → Prop) (F : Mat) (B δ : ℝ) : Prop where
  size : ∀ x ∈ E, ∀ y ∈ E, P x y → ‖F x y‖ ≤ B
  approx : ∃ K : Mat, Cost E K B ∧ ∀ x ∈ E, ∀ y ∈ E, P x y → ‖K x y - F x y‖ ≤ δ*B

namespace Near

variable {E : Finset ℤ} {P : ℤ → ℤ → Prop} {F G : Mat} {B C δ ε : ℝ}

lemma nonneg (hf : Near E P F B δ) : 0 ≤ B := by
  obtain ⟨_,h,_⟩ := hf.approx
  exact h.nonneg

theorem mono (hf : Near E P F B δ) (hB : B ≤ C) (hd : δ ≤ ε) (he : 0 ≤ ε) :
    Near E P F C ε := by
  refine ⟨fun x hx y hy p => (hf.size x hx y hy p).trans hB, ?_⟩
  obtain ⟨K,h,hk⟩ := hf.approx
  exact ⟨K,h.mono hB,fun x hx y hy p =>
    (hk x hx y hy p).trans (mul_le_mul hd hB h.nonneg he)⟩

lemma zero (E : Finset ℤ) (P : ℤ → ℤ → Prop) (δ : ℝ) : Near E P (fun _ _ => 0) 0 δ :=
  ⟨by simp, _,Cost.zero E,by simp⟩

theorem add (hf : Near E P F B δ) (hg : Near E P G C δ) :
    Near E P (fun x y => F x y + G x y) (B+C) δ := by
  refine ⟨fun x hx y hy p => (norm_add_le _ _).trans (add_le_add
    (hf.size x hx y hy p) (hg.size x hx y hy p)), ?_⟩
  obtain ⟨K,h,hk⟩ := hf.approx
  obtain ⟨L,j,hl⟩ := hg.approx
  refine ⟨_,h.add j, fun x hx y hy p => ?_⟩
  rw [add_sub_add_comm, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hk x hx y hy p) (hl x hx y hy p))

theorem smul (hf : Near E P F B δ) (a : ℂ) :
    Near E P (fun x y => a*F x y) (‖a‖*B) δ := by
  obtain ⟨K,h,hk⟩ := hf.approx
  refine ⟨?_, _,h.smul a, ?_⟩
  · intro x hx y hy p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf.size x hx y hy p) (norm_nonneg _)
  · intro x hx y hy p
    rw [← mul_sub, norm_mul, mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left (hk x hx y hy p) (norm_nonneg _)

theorem mul (hf : Near E P F B δ) (hg : Near E P G C ε) :
    Near E P (fun x y => F x y * G x y) (B*C) (δ+ε) := by
  obtain ⟨K,h,hk⟩ := hf.approx
  obtain ⟨L,j,hl⟩ := hg.approx
  refine ⟨?_, _,h.mul j, ?_⟩
  · intro x hx y hy p
    rw [norm_mul]
    exact mul_le_mul (hf.size x hx y hy p) (hg.size x hx y hy p) (norm_nonneg _) h.nonneg
  · intro x hx y hy p
    calc
      _ = ‖(K x y - F x y) * L x y + F x y * (L x y - G x y)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul]
        exact (add_le_add (mul_le_mul (hk x hx y hy p) (j.bound hx hy) (norm_nonneg _)
          ((norm_nonneg _).trans (hk x hx y hy p)))
          (mul_le_mul (hf.size x hx y hy p) (hl x hx y hy p) (norm_nonneg _) h.nonneg)).trans_eq
          (by ring))

end Near
end Sine
