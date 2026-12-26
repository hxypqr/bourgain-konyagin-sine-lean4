import Sine.NoiseDef
import Sine.Dyadic

/-! Sum both orientations of the capped test. The exponential moment
controls the exterior directly, where the test has only a global bound. -/

noncomputable section
namespace Sine
open Finset Real

private def disp (I : Finset ℕ) (P : ℤ → ℝ) (x y : ℤ) :=
  ∑ j ∈ I, (Noise.u P j y - Noise.u P j x)^2

private def weightCap (P : ℤ → ℝ) (p : ℝ) (x y : ℤ) :=
  min (sqrt (P x) * sqrt (P y)) (sqrt p * P x)

private theorem shift_point (E : Finset ℤ) (P : ℤ → ℝ) (hP : Noise.Law E P)
    (I : Finset ℕ) (x y : ℤ) (R N c d p K : ℝ) (hc : c ≤ N) (hd : 0 ≤ d)
    (hN : 0 ≤ N) (hK : y ∈ E → -N ≤ K)
    (hgood : y ∈ E → disp I P x y ≤ R → c - d ≤ K) :
    c*weightCap P p x y - sqrt p*(P x*d) -
      (2*N*exp (-R/16)) * (sqrt (P x * P y)*exp (disp I P x y/16)) ≤
      weightCap P p x y * K := by
  have hpx := hP.nonneg x
  have hpy := hP.nonneg y
  have hδ : 0 ≤ sqrt p*(P x*d) := by positivity
  have ht : 0 ≤ 2*N*exp (-R/16) * (sqrt (P x * P y)*exp (disp I P x y/16)) := by positivity
  have hw : 0 ≤ weightCap P p x y := le_min (by positivity) (by positivity)
  by_cases hy : y ∈ E
  · by_cases he : disp I P x y ≤ R
    · have hh := mul_le_mul_of_nonneg_left (hgood hy he) hw
      have hp : weightCap P p x y ≤ sqrt p * P x := min_le_right ..
      have he' := mul_le_mul_of_nonneg_right hp hd
      linarith
    · have hh := mul_le_mul_of_nonneg_left (hK hy) hw
      have hh' := mul_le_mul_of_nonneg_right hc hw
      have hcap : weightCap P p x y ≤ sqrt (P x * P y) := by
        rw [sqrt_mul hpx]
        exact min_le_left ..
      have hex : 1 ≤ exp (-R/16)*exp (disp I P x y/16) := by
        rw [← exp_add]
        exact one_le_exp_iff.mpr (by linarith)
      have htail : 2*N*weightCap P p x y ≤
          (2*N*exp (-R/16)) * (sqrt (P x * P y)*exp (disp I P x y/16)) := by
        calc
          _ ≤ 2*N*sqrt (P x * P y) := mul_le_mul_of_nonneg_left hcap (by positivity)
          _ ≤ 2*N*sqrt (P x * P y)*(exp (-R/16)*exp (disp I P x y/16)) :=
            le_mul_of_one_le_right (by positivity) hex
          _ = _ := by ring
      linarith
  · have hz : weightCap P p x y = 0 := by
      unfold weightCap
      rw [hP.support _ hy, sqrt_zero,mul_zero,min_eq_left (by positivity)]
    rw [hz]
    linarith

private theorem shift_bound (E : Finset ℤ) (P : ℤ → ℝ) (hP : Noise.Law E P)
    (I : Finset ℕ) (a : ℤ) (R N c p : ℝ) (d : ℤ → ℝ) (K : ℤ → ℤ → ℝ)
    (hc : c ≤ N) (hd : ∀ x ∈ E, 0 ≤ d x)
    (hN : 0 ≤ N) (hK : ∀ x ∈ E, ∀ y ∈ E, -N ≤ K x y)
    (hgood : ∀ x ∈ E, x+a ∈ E → disp I P x (x+a) ≤ R → c - d x ≤ K x (x+a))
    (he : ∑ x ∈ E, sqrt (P x * P (x+a)) * exp (disp I P x (x+a)/16) ≤ 1) :
    c*(∑ x ∈ E, weightCap P p x (x+a)) - sqrt p*(∑ x ∈ E, P x*d x) -
      2*N*exp (-R/16) ≤ ∑ x ∈ E, weightCap P p x (x+a) * K x (x+a) := by
  have hh := sum_le_sum (s := E) fun x hx =>
    shift_point E P hP I x (x+a) R N c (d x) p _ hc (hd x hx) hN
      (hK x hx (x+a)) (hgood x hx)
  simp only [sum_sub_distrib, ← mul_sum] at hh
  have hm := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*N*exp (-R/16))
  linarith

private theorem edge_arithmetic (N p R H Z : ℝ) (hN : 1 ≤ N)
    (hlo : 1/N^2 ≤ p) (htail : N*N*exp (-R/16) ≤ 1/10^84)
    (hZ : 0 ≤ Z) (ht : Z ≤ 128 * H) :
    2 * sqrt p * (10^96 * Z + N * (1/10^84)) + N * (4*N*exp (-R/16)) ≤
      (1/10^78)/4*N*sqrt p + 10^100*sqrt p*H := by
  have hH : 0 ≤ H := by linarith
  have hn : 0 < N := by linarith
  have hp : 0 ≤ p := le_trans (by positivity) hlo
  have hp' : 1 ≤ N * sqrt p := by
    rw [← div_le_iff₀' hn,le_sqrt (by positivity) hp,div_pow,one_pow]
    exact hlo
  have hh := mul_le_mul_of_nonneg_left ht (sqrt_nonneg p)
  have h₁ := mul_nonneg (sqrt_nonneg p) hH
  linarith

theorem edge_test (E : Finset ℤ) (A : Finset ℕ) (P : ℤ → ℝ) (hP : Noise.Law E P)
    (I : Finset ℕ) (R : ℝ) (K : ℤ → ℤ → ℝ) (Z : ℕ → ℤ → ℝ)
    (hZ : ∀ a ∈ A, ∀ x ∈ E, 0 ≤ Z a x)
    (ht : ∑ a ∈ A, ∑ x ∈ E, P x * Z a x ≤ 128 * dyadic A * (∑ x ∈ E, -(P x * log (P x))))
    (hK : ∀ x ∈ E, ∀ y ∈ E, |K x y| ≤ (A.card:ℝ))
    (hforward : ∀ a ∈ A, ∀ x ∈ E, ∀ y ∈ E,
      (∑ i ∈ I, (Noise.u P i y - Noise.u P i x)^2) ≤ R →
      (y = x+a → 1/(10:ℝ)^78 - 10^96 * Z a x - 1/10^84 ≤ K x y) ∧
      (y = x-a → K x y ≤ 10^96 * Z a x + 1/10^84))
    (htail : (A.card:ℝ)*A.card*exp (-R/16) ≤ 1/(10:ℝ)^84)
    (henergy : ∀ a : ℤ, ∑ x ∈ E, sqrt (P x * P (x+a)) *
      exp ((∑ j ∈ I, (Noise.u P j (x+a)-Noise.u P j x)^2)/16) ≤ 1)
    (hN : 1 ≤ A.card) (p : ℝ) (hlo : 1/(A.card:ℝ)^2 ≤ p) (_hhi : p ≤ 1/2) :
    1/(10:ℝ)^78 * (∑ a ∈ A, ∑ x ∈ E, min (sqrt (P x)*sqrt (P (x+a))) (sqrt p*P x)) -
      (1/10^78)/4*A.card*sqrt p -
      10^100*sqrt p*dyadic A*(∑ x ∈ E, -(P x*log (P x))) ≤
        ∑ a ∈ A, ∑ x ∈ E,
          (min (sqrt (P x)*sqrt (P (x+a))) (sqrt p*P x) * K x (x+a) -
           min (sqrt (P x)*sqrt (P (x-a))) (sqrt p*P x) * K x (x-a)) := by
  have hN' : (1:ℝ) ≤ A.card := by exact_mod_cast hN
  let d := fun a x => 10^96*Z a x + 1/10^84
  have hd (a : ℕ) (ha : a ∈ A) (x : ℤ) (hx : x ∈ E) : 0 ≤ d a x := by
    have := hZ a ha x hx
    unfold d
    positivity
  have each (a : ℕ) (ha : a ∈ A) :
      1/(10:ℝ)^78 * (∑ x ∈ E, weightCap P p x (x+a)) -
        2*sqrt p*(10^96*(∑ x ∈ E, P x * Z a x) + 1/10^84) -
        4*A.card*exp (-R/16) ≤
      ∑ x ∈ E, (weightCap P p x (x+a)*K x (x+a) - weightCap P p x (x-a)*K x (x-a)) := by
    have h₁ := shift_bound E P hP I a R A.card (1/10^78) p (d a) K (by linarith)
      (hd a ha) (by positivity) (fun x hx y hy => (abs_le.mp (hK x hx y hy)).1)
      (fun x hx hy he => by
        have := (hforward a ha x hx _ hy he).1 rfl
        unfold d
        linarith) (henergy a)
    have h₂ := shift_bound E P hP I (-a) R A.card 0 p (d a) (fun x y => -K x y) (by positivity)
      (hd a ha) (by positivity) (fun x hx y hy => neg_le_neg (abs_le.mp (hK x hx y hy)).2)
      (fun x hx hy he => by
        have := (hforward a ha x hx _ hy he).2 (sub_eq_add_neg ..).symm
        unfold d
        linarith) (henergy (-a))
    have he : (∑ x ∈ E, P x * d a x) = 10^96 * (∑ x ∈ E, P x * Z a x) + 1/10^84 := by
      calc
        _ = ∑ x ∈ E, (10^96*(P x * Z a x) + (1/10^84)*P x) :=
          sum_congr rfl fun x _ => by unfold d; ring
        _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,hP.total,mul_one]
    rw [he] at h₁ h₂
    rw [sum_sub_distrib]
    simp only [← sub_eq_add_neg,mul_neg,sum_neg_distrib] at h₂
    linarith
  have hs := sum_le_sum each
  simp only [sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  have hz : 0 ≤ ∑ a ∈ A, ∑ x ∈ E, P x*Z a x :=
    sum_nonneg fun a ha => sum_nonneg fun x hx => mul_nonneg (hP.nonneg x) (hZ a ha x hx)
  have hb := edge_arithmetic A.card p R (dyadic A * (∑ x ∈ E, -(P x*log (P x)))) _
    hN' hlo htail hz (by rw [← mul_assoc];exact ht)
  unfold weightCap at hs
  simp only [sum_sub_distrib]
  linarith

end Sine
