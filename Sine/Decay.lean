import Sine.Screen

/-! Uniform bounds for the Fejér polynomial and its square. -/
noncomputable section
namespace Sine

variable {s R : ℝ}

theorem screen_props (hR : 0 < R) (hs : 0 ≤ s) (hs' : s ≤ 2*R) (k : ℕ) :
    -1 ≤ wave R k s ∧ wave R k s ≤ 1 ∧
    0 ≤ screen R k s ∧ screen R k s ≤ 1 ∧
    (4:ℝ)^k * (s/R) * screen R k s = 1 - wave R k s ∧
    1 - (4:ℝ)^k * (s/R) ≤ screen R k s := by
  induction k with
  | zero =>
    have h : s/R ≤ 2 := (div_le_iff₀ hR).mpr hs'
    have h' := div_nonneg hs hR.le
    rw [wave, screen, pow_zero]
    refine ⟨by linarith,by linarith,by norm_num,le_rfl,by ring,by linarith⟩
  | succ k ih =>
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := ih
    have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (4:ℝ)^k * (s/R) by positivity)
    have h8 := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr h2)
    rw [wave, screen, pow_succ (4:ℝ) k]
    refine ⟨by nlinarith [sq_nonneg (wave R k s)],by nlinarith,
      mul_nonneg h3 (by linarith),mul_le_one₀ h4 (by linarith) (by linarith),?_,?_⟩
    · linear_combination 2*(1+wave R k s)*h5
    · nlinarith only [h6,h7,h8,h5,show 0 ≤ (4:ℝ)^k * (s/R) by positivity]

lemma screen_bounds (hR : 0 < R) (hs : 0 ≤ s) (hs' : s ≤ 2*R) (k : ℕ) :
    0 ≤ damp R k s ∧ damp R k s ≤ 1 ∧
    (4:ℝ)^k * s * screen R k s ≤ 2*R := by
  obtain ⟨h1,_,h3,h4,h5,_⟩ := screen_props hR hs hs' k
  refine ⟨sq_nonneg _,by unfold damp; nlinarith,?_⟩
  have hh : (4:ℝ)^k * (s/R) * screen R k s ≤ 2 := by linarith
  field_simp at hh
  linarith

lemma damp_lower {k : ℕ} (hR : 0 < R) (hs : 0 ≤ s) (hs' : s ≤ 2*R)
    (ht : (4:ℝ)^k * s ≤ R/2) : 1/4 ≤ damp R k s := by
  have h := (screen_props hR hs hs' k).2.2.2.2.2
  have hh : (4:ℝ)^k * (s/R) ≤ 1/2 := by field_simp; linarith
  unfold damp
  nlinarith

lemma damp_decay {k : ℕ} (hR : 0 < R) (hs : 0 ≤ s) (hs' : s ≤ 2*R)
    (ht : 10^44 * R ≤ (4:ℝ)^k) :
    damp R k s * (1+s)^2 ≤ 4 ∧ (1/128 ≤ s → damp R k s * (1+s)^2 ≤ 1/10^82) := by
  obtain ⟨_,h1,h2⟩ := screen_bounds hR hs hs' k
  have h3 := (screen_props hR hs hs' k).2.2.1
  have h4 : s * screen R k s ≤ 2 / 10^44 := by
    have h5 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hs) h3).trans h2
    apply le_of_mul_le_mul_left _ hR
    linarith
  have h6 : 0 ≤ screen R k s * (1+s) := by positivity
  rw [damp, ← mul_pow]
  constructor
  · have h7 : screen R k s ≤ 1 := (screen_props hR hs hs' k).2.2.2.1
    have : screen R k s * (1+s) ≤ 2 := by linarith
    nlinarith
  · intro hs0
    have : screen R k s * (1+s) ≤ 1/10^41 := by
      linarith [mul_le_mul_of_nonneg_right hs0 h3]
    exact (pow_le_pow_left₀ h6 this 2).trans_eq (by norm_num)

end Sine
