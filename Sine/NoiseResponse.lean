import Sine.NoiseBasic

/-! Lipschitz control and the exact linear response of the ideal high bit. -/

noncomputable section
namespace Sine.Noise
open Finset Real
variable {E : Finset ℤ} {P : ℤ → ℝ}

lemma avg_increment (j : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    avg j f (x+1) - avg j f x = (f (x+2^j)-f x) / 2^j := by
  unfold avg
  rw [← sub_div,← sum_sub_distrib]
  have h := sum_range_sub (fun i : ℕ => f (x+i)) (2^j)
  simp only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,add_zero] at h
  simpa only [← add_assoc,add_right_comm x (1:ℤ)] using
    congrArg (fun t : ℝ => t / 2^j) h

lemma lip_one (hP : Law E P) (j : ℕ) (x : ℤ) :
    |u P j (x+1)-u P j x| ≤ 1 / 2^j := by
  unfold u
  rw [add_right_comm x (1:ℤ),avg_increment,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^(j+1))]
  have hh : ∀ w v, |score P (j+1) w - score P (j+1) v| ≤ 2 := by
    intro w v
    apply (abs_sub _ _).trans
    linarith [abs_score hP (j+1) w,abs_score hP (j+1) v]
  apply le_trans (div_le_div_of_nonneg_right (hh _ _) (by positivity))
  rw [pow_succ]
  field_simp
  exact le_rfl

lemma lip_nat (hP : Law E P) (j : ℕ) (x : ℤ) (a : ℕ) :
    |u P j (x+a)-u P j x| ≤ (a:ℝ)/2^j := by
  induction a with
  | zero => simp
  | succ a ha =>
    rw [Nat.cast_succ,Nat.cast_succ,← add_assoc,add_div,add_comm ((a:ℝ)/_)]
    exact (abs_sub_le _ (u P j (x+a)) _).trans (add_le_add (lip_one hP _ _) ha)

lemma lip (hP : Law E P) (j : ℕ) (x a : ℤ) :
    |u P j (x+a)-u P j x| ≤ |(a:ℝ)|/2^j := by
  rcases le_total 0 a with ha|ha
  · have h := lip_nat hP j x a.toNat
    rw [Int.toNat_of_nonneg ha] at h
    rw [abs_of_nonneg (by exact_mod_cast ha : 0 ≤ (a:ℝ))]
    convert h using 2
    exact_mod_cast (Int.toNat_of_nonneg ha).symm
  · have h := lip_nat hP j (x+a) (-a).toNat
    rw [Int.toNat_of_nonneg (by omega),add_neg_cancel_right] at h
    rw [abs_sub_comm,abs_of_nonpos (by exact_mod_cast ha : (a:ℝ) ≤ 0)]
    convert h using 2
    exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ -a by omega)).symm

lemma ideal (j : ℕ) (a : ℤ) (ha : |a| ≤ 2^j) :
    avg (j+1) (bit (j+1)) (a+2^j) = (a:ℝ)/2^j := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  let k := ((2:ℤ)^j-a).toNat
  have hk : (k:ℤ) = (2:ℤ)^j-a := Int.toNat_of_nonneg (by omega)
  have hlen : ((2^(j+1):ℕ):ℤ) = 2^j + 2^j := by push_cast; ring
  have hkn : k ≤ 2^(j+1) := by omega
  have hl : ∑ z ∈ range (2^(j+1)), bit (j+1) (a+2^j+z) =
      (∑ _ ∈ range k, (-1:ℝ)) + ∑ _ ∈ range (2^(j+1)-k), (1:ℝ) := by
    let F := fun z : ℕ => bit (j+1) (a+2^j+z)
    have he := sum_range_add F k (2^(j+1)-k)
    rw [Nat.add_sub_of_le hkn] at he
    apply he.trans
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      unfold F bit
      rw [if_pos]
      rw [pow_succ,mul_two]
      omega
    · apply sum_congr rfl
      intro i _
      unfold F bit
      rw [if_neg]
      rw [pow_succ,mul_two]
      omega
  unfold avg
  rw [hl,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range,card_range,Nat.cast_sub hkn]
  have hk' : (k:ℝ) = (2:ℝ)^j-a := by exact_mod_cast hk
  rw [hk',Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  field_simp
  ring

lemma response_sq (_hP : Law E P) (j : ℕ) (x a : ℤ) (ha : |a| ≤ 2^j) :
    (u P j (x+a)-(a:ℝ)/2^j)^2 ≤ 2 * risk P (j+1) x := by
  have h := abs_le.mp ha
  unfold u risk
  rw [add_assoc,avg_shift,← ideal j a ha,← avg_sub]
  apply avg_sq_half
  · omega
  · rw [pow_succ,mul_two]; omega

lemma response (hP : Law E P) (j : ℕ) (x a : ℤ) (ha : |a| ≤ 2^j) :
    |u P j (x+a)-u P j x-(a:ℝ)/2^j| ≤ err P j x := by
  have h := response_sq hP j x a ha
  have h₀ := response_sq hP j x 0 (by simp)
  simp only [add_zero,Int.cast_zero,zero_div,sub_zero] at h₀
  apply le_of_sq_le_sq _ (err_nonneg _ _ _)
  rw [sq_abs,err_sq]
  nlinarith [sq_nonneg (u P j (x+a) - (a:ℝ)/2^j + u P j x)]

end Sine.Noise
