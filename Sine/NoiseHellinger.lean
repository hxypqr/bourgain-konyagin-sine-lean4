import Sine.NoiseBasic

/-! Binary Hellinger affinity. No positivity of the window masses is assumed. -/

noncomputable section
namespace Sine.Noise
open Finset Real

private lemma normalized_binary {x r y s : ℝ}
    (h₁ : x^2 + r^2 = 1) (h₂ : y^2 + s^2 = 1) :
    x*y + r*s ≤ exp (-(((x^2-r^2)-(y^2-s^2))^2 / 8)) := by
  have id : (x*y+r*s)^2 + (x^2-y^2)^2 + (x*r-y*s)^2 = 1 := by
    linear_combination (x^2+s^2)*h₁ + (y^2+1-x^2)*h₂
  have he : (x^2-r^2)-(y^2-s^2) = 2*(x^2-y^2) := by linarith
  rw [he]
  apply le_trans _ (add_one_le_exp _)
  nlinarith only [id,sq_nonneg (x*r-y*s),sq_nonneg (x*y+r*s-1)]

private lemma binary_affinity_pos {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : 0 < a+b) (k : 0 < c+d) :
    (√(a*c)+√(b*d)) ≤
      √((a+b)*(c+d)) * exp (-(((b-a)/(a+b)-(d-c)/(c+d))^2 / 8)) := by
  have hu := normalized_binary (x:=√(b/(a+b))) (r:=√(a/(a+b)))
    (y:=√(d/(c+d))) (s:=√(c/(c+d)))
    (by rw [sq_sqrt (by positivity),sq_sqrt (by positivity),← add_div,add_comm b,
      div_self h.ne']) (by rw [sq_sqrt (by positivity),sq_sqrt (by positivity),← add_div,
      add_comm d,div_self k.ne'])
  rw [sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity),
    sq_sqrt (by positivity),← sub_div,← sub_div] at hu
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (sqrt_nonneg ((a+b)*(c+d))))
  rw [sqrt_mul ha,sqrt_mul hb,sqrt_mul h.le,sqrt_div hb,sqrt_div hd,sqrt_div ha,sqrt_div hc]
  exact le_of_eq (by field_simp; ring)

lemma binary_affinity {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (√(a*c)+√(b*d)) * exp (((b-a)/(a+b)-(d-c)/(c+d))^2 / 8) ≤ √((a+b)*(c+d)) := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · rw [show a = 0 by linarith,show b = 0 by linarith]; simp
  rcases (add_nonneg hc hd).eq_or_lt with k|k
  · rw [show c = 0 by linarith,show d = 0 by linarith]; simp
  have hu := binary_affinity_pos ha hb hc hd h k
  rw [exp_neg,← div_eq_mul_inv] at hu
  exact (le_div_iff₀ (exp_pos _)).mp hu

def affinity (P : ℤ → ℝ) (a : ℤ) (j : ℕ) (w : ℤ) :=
  √(mass P j w * mass P j (w+a))

def step (P : ℤ → ℝ) (a : ℤ) (j : ℕ) (w : ℤ) :=
  (score P j (w+a) - score P j w)^2 / 8

variable {E : Finset ℤ} {P : ℤ → ℝ}

lemma step_nonneg (P : ℤ → ℝ) (a : ℤ) (j : ℕ) (w : ℤ) : 0 ≤ step P a j w := by
  unfold step; positivity

lemma affinity_step (hP : Law E P) (a : ℤ) (j : ℕ) (w : ℤ) :
    (affinity P a j w + affinity P a j (w-2^j))*exp (step P a j w) ≤
      affinity P a (j+1) w := by
  unfold affinity step score
  rw [mass_succ,mass_succ,show ∀ r s : ℝ, (r-s)^2 = (s-r)^2 from fun _ _ => by ring,show w-2^j+a = w+a-2^j by omega]
  exact binary_affinity (mass_nonneg hP _ _) (mass_nonneg hP _ _)
    (mass_nonneg hP _ _) (mass_nonneg hP _ _)

lemma affinity_le (hP : Law E P) (a : ℤ) (j : ℕ) (w : ℤ) :
    affinity P a j w ≤ (mass P j w + mass P j (w+a))/2 := by
  have h := mass_nonneg hP j w
  have h' := mass_nonneg hP j (w+a)
  unfold affinity
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (mass P j w - mass P j (w+a))]

lemma observable_le (P : ℤ → ℝ) (a : ℤ) (j : ℕ) (x : ℤ) :
    (u P j (x+a)-u P j x)^2 / 16 ≤ avg (j+1+1) (step P a (j+1)) x := by
  let f := fun z => score P (j+1) (x+z+a) - score P (j+1) (x+z)
  have h := avg_sq_half (j+1) f (by positivity : (0:ℤ) ≤ 2^j)
    (by rw [pow_succ,mul_two]; exact le_add_of_nonneg_right (by positivity))
  have hu : u P j (x+a)-u P j x = avg (j+1) f (2^j) := by
    unfold u f
    rw [avg_sub,avg_shift _ _ (x+a),avg_shift _ _ x]
    simp only [add_right_comm x a]
  have he : avg (j+1+1) (step P a (j+1)) x =
      (1/8) * avg (j+1+1) (fun z => (f z)^2) 0 := by
    rw [← avg_mul]
    unfold avg step f
    simp only [zero_add,mul_one,div_eq_inv_mul]
  rw [hu,he]
  linarith

end Sine.Noise
