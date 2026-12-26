import Mathlib

/-! Degree and weighted coefficient bounds for the damping polynomial. -/
noncomputable section
namespace Sine

inductive Budget (q : ℝ) : (ℝ → ℝ) → ℝ → ℕ → Prop
  | const (c : ℝ) : Budget q (fun _ => c) |c| 0
  | var : Budget q id q 1
  | add {f g : ℝ → ℝ} {b c : ℝ} {m n : ℕ}
      (hf : Budget q f b m) (hg : Budget q g c n) :
      Budget q (fun x => f x + g x) (b+c) (max m n)
  | mul {f g : ℝ → ℝ} {b c : ℝ} {m n : ℕ}
      (hf : Budget q f b m) (hg : Budget q g c n) :
      Budget q (fun x => f x * g x) (b*c) (m+n)
  | mono {f : ℝ → ℝ} {b c : ℝ} {m n : ℕ}
      (hf : Budget q f b m) (hb : b ≤ c) (hm : m ≤ n) : Budget q f c n

theorem Budget.nonneg {q : ℝ} {f : ℝ → ℝ} {b : ℝ} {m : ℕ} (hf : Budget q f b m)
    (hq : 0 ≤ q) : 0 ≤ b := by
  induction hf with
  | const => exact abs_nonneg _
  | var => exact hq
  | add _ _ ih jh => exact add_nonneg ih jh
  | mul _ _ ih jh => exact mul_nonneg ih jh
  | mono _ h _ ih => exact ih.trans h

def wave (R : ℝ) : ℕ → ℝ → ℝ
  | 0, s => 1 - s/R
  | k+1, s => 2 * (wave R k s)^2 - 1

/-- Normalized Fejér kernel in the energy variable. -/
def screen (R : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, s => screen R k s * ((1 + wave R k s)/2)

def damp (R : ℝ) (k : ℕ) (s : ℝ) := (screen R k s)^2

variable {q R : ℝ}

lemma wave_budget (hR : 1 ≤ R) (hq : 1 ≤ q) (k : ℕ) :
    Budget q (wave R k) ((8*q)^(2^k)/4) (2^k) := by
  induction k with
  | zero =>
    have h := (Budget.const (q := q) 1).add ((Budget.const (-R⁻¹)).mul Budget.var)
    rw [show (fun x : ℝ => 1 + -R⁻¹ * id x) = wave R 0 by funext x; simp [wave, div_eq_mul_inv]; ring] at h
    refine h.mono ?_ (by decide)
    rw [abs_one, abs_neg, abs_inv, abs_of_nonneg (by linarith : 0 ≤ R)]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hR) (show 0 ≤ q by linarith)]
  | succ k ih =>
    have h := ((Budget.const 2).mul (ih.mul ih)).add (Budget.const (-1))
    rw [show (fun x => 2 * (wave R k x * wave R k x) + -1) = wave R (k+1)
      by funext x; rw [wave]; ring] at h
    rw [pow_succ, pow_mul]
    refine h.mono ?_ (by omega)
    norm_num
    have he : 8 ≤ (8*q)^(2^k) :=
      (show (8:ℝ) ≤ 8*q by linarith).trans (le_self_pow₀ (by linarith) (by positivity))
    nlinarith

lemma screen_budget (hR : 1 ≤ R) (hq : 1 ≤ q) (k : ℕ) :
    Budget q (screen R k) ((8*q)^(2^k)) (2^k) := by
  induction k with
  | zero =>
    have e : screen R 0 = fun _ => 1 := by funext; rw [screen]
    rw [e]
    exact (Budget.const 1).mono (by norm_num; linarith) (by decide)
  | succ k ih =>
    have h := ih.mul (((Budget.const 1).add (wave_budget hR hq k)).mul (Budget.const (1/2)))
    rw [show (fun x => screen R k x * ((1 + wave R k x)*(1/2))) = screen R (k+1)
      by funext x; rw [screen]; ring] at h
    rw [pow_succ, pow_mul, sq]
    refine h.mono (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by omega)
    norm_num
    linarith [one_le_pow₀ (show 1 ≤ 8*q by linarith) (n := 2^k)]

lemma damp_budget (hR : 1 ≤ R) (hq : 1 ≤ q) (k : ℕ) :
    Budget q (damp R k) ((8*q)^(2^(k+1))) (2^(k+1)) := by
  have h := screen_budget hR hq k
  simp only [show damp R k = fun s => screen R k s * screen R k s by funext; rw [damp,sq],
    pow_succ, mul_two, pow_add]
  exact h.mul h

end Sine
