import Sine.NoiseDef

/-! Dyadic recursion for the unnormalised masses, averages and score. -/

noncomputable section
namespace Sine.Noise
open Finset Real

variable {E : Finset ℤ} {P : ℤ → ℝ}

lemma mass_zero (P : ℤ → ℝ) (w : ℤ) : mass P 0 w = P w := by
  simp [mass]

lemma mass_succ (P : ℤ → ℝ) (j : ℕ) (w : ℤ) :
    mass P (j+1) w = mass P j w + mass P j (w-2^j) := by
  unfold mass
  rw [pow_succ,mul_two,sum_range_add]
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,sub_add_eq_sub_sub]

lemma mass_nonneg (hP : Law E P) (j : ℕ) (w : ℤ) : 0 ≤ mass P j w :=
  sum_nonneg fun _ _ => hP.nonneg _

lemma mass_at (hP : Law E P) (j : ℕ) (x : ℤ) (z : ℕ) (hz : z < 2^j) :
    P x ≤ mass P j (x+z) := by
  simpa [mass] using single_le_sum (f := fun i : ℕ => P (x+z-i))
    (fun i _ => hP.nonneg _) (mem_range.mpr hz)

lemma avg_zero (f : ℤ → ℝ) (x : ℤ) : avg 0 f x = f x := by simp [avg]

lemma avg_succ (j : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    avg (j+1) f x = avg j (fun w => (f w + f (w+2^j))/2) x := by
  unfold avg
  rw [pow_succ,mul_two,sum_range_add,← sum_div,sum_add_distrib]
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,← add_assoc]
  simp_rw [add_right_comm x (2^j:ℤ)]
  rw [pow_succ]
  ring

lemma avg_const (j : ℕ) (b : ℝ) (x : ℤ) : avg j (fun _ => b) x = b := by
  simp [avg]

lemma avg_add (j : ℕ) (f g : ℤ → ℝ) (x : ℤ) :
    avg j (fun w => f w + g w) x = avg j f x + avg j g x := by
  simp [avg,sum_add_distrib,add_div]

lemma avg_sub (j : ℕ) (f g : ℤ → ℝ) (x : ℤ) :
    avg j (fun w => f w - g w) x = avg j f x - avg j g x := by
  simp [avg,sum_sub_distrib,sub_div]

lemma avg_mul (j : ℕ) (f : ℤ → ℝ) (x : ℤ) (c : ℝ) :
    avg j (fun w => c*f w) x = c * avg j f x := by
  simp [avg,← mul_sum,mul_div_assoc]

lemma avg_mono (j : ℕ) {f g : ℤ → ℝ} (x : ℤ)
    (hf : ∀ w, f w ≤ g w) : avg j f x ≤ avg j g x :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => hf _) (by positivity)

lemma avg_shift (j : ℕ) (f : ℤ → ℝ) (x a : ℤ) :
    avg j f (x+a) = avg j (fun z => f (x+z)) a := by
  simp [avg,add_assoc]

lemma abs_score (hP : Law E P) (j : ℕ) (w : ℤ) : |score P j w| ≤ 1 := by
  unfold score
  have ha := mass_nonneg hP j w
  have hb := mass_nonneg hP j (w-2^j)
  rw [mass_succ]
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · rw [← h,div_zero,abs_zero]; norm_num
  rw [abs_div,abs_of_pos h,div_le_iff₀ h,abs_le]
  constructor <;> linarith

lemma abs_u (hP : Law E P) (j : ℕ) (x : ℤ) : |u P j x| ≤ 1 := by
  unfold u avg
  rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(j+1)),div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g:=fun _ => (1:ℝ)) (fun _ _ => abs_score hP _ _)).trans
  simp

lemma mass_le_one (hP : Law E P) (j : ℕ) (w : ℤ) : mass P j w ≤ 1 := by
  let F : ℕ → ℤ := fun z => w-z
  have hi : Function.Injective F := fun x y h => by unfold F at h; omega
  have hsum : mass P j w = ∑ y ∈ (range (2^j)).image F, P y :=
    (sum_image hi.injOn).symm
  rw [hsum,← hP.total]
  let S := (range (2^j)).image F
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂:=E))
    (fun y _ _ => hP.nonneg _))
  exact le_of_eq (sum_subset (subset_union_right (s₁:=S)) (fun y _ hy => hP.support y hy)).symm

lemma avg_sq (j : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    (avg j f x)^2 ≤ avg j (fun w => (f w)^2) x := by
  have h := sum_mul_sq_le_sq_mul_sq (range (2^j)) (fun _ => (1:ℝ)) (fun i => f (x+i))
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,
    Nat.cast_ofNat] at h
  unfold avg
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^j)).trans
  exact le_of_eq (by ring)

lemma avg_sq_half (j : ℕ) (f : ℤ → ℝ) {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2^j) :
    (avg j f a)^2 ≤ 2 * avg (j+1) (fun w => (f w)^2) 0 := by
  apply (avg_sq _ _ _).trans
  let F : ℕ → ℕ := fun i => a.toNat + i
  have hi : Function.Injective F := fun _ _ h => Nat.add_left_cancel h
  have hs : (range (2^j)).image F ⊆ range (2^(j+1)) := by
    apply image_subset_iff.mpr
    intro i hi
    have ha'' : a ≤ ((2^j:ℕ):ℤ) := by push_cast; exact ha'
    rw [mem_range,pow_succ,mul_two]
    unfold F
    rw [mem_range] at hi
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (f (i:ℤ))^2) hs
    (fun i _ _ => sq_nonneg _)
  rw [sum_image hi.injOn] at h
  simp only [F,Nat.cast_add,Int.toNat_of_nonneg ha] at h
  unfold avg
  simp only [zero_add]
  apply le_trans (div_le_div_of_nonneg_right h (by positivity))
  rw [pow_succ (2:ℝ)]
  exact le_of_eq (by ring)

end Sine.Noise
