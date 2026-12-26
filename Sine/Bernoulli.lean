import Mathlib

/-! The Bernoulli subset-sum law, its Shannon entropy, and forward overlap.
All sums are finite, with no restriction on collisions among subsets. -/

noncomputable section
namespace Sine
open Finset

namespace Bernoulli

def total (S : Finset ℕ) : ℤ := ∑ a ∈ S, (a:ℤ)

def support (A : Finset ℕ) := A.powerset.image total

def weight (A : Finset ℕ) (p : ℝ) (S : Finset ℕ) :=
  p^S.card * (1-p)^(A.card - S.card)

def law (A : Finset ℕ) (p : ℝ) (x : ℤ) :=
  ∑ S ∈ A.powerset with total S = x, weight A p S

variable (A : Finset ℕ) (p : ℝ)

private theorem split_weights {a : ℕ} (ha : a ∉ A) (F : Finset ℕ → ℝ → ℝ) :
    (∑ S ∈ (insert a A).powerset, F S (weight (insert a A) p S)) =
      (∑ S ∈ A.powerset, F S ((1-p)*weight A p S)) +
      (∑ S ∈ A.powerset, F (insert a S) (p*weight A p S)) := by
  rw [sum_powerset_insert ha]
  congr 1
  · refine sum_congr rfl fun S hS => congrArg _ ?_
    have h := card_le_card (mem_powerset.mp hS)
    unfold weight
    rw [card_insert_of_notMem ha, show A.card+1-S.card = A.card-S.card+1 by omega,
        pow_succ]
    ring
  · refine sum_congr rfl fun S hS => congrArg _ ?_
    have ha' : a ∉ S := fun h => ha (mem_powerset.mp hS h)
    unfold weight
    rw [card_insert_of_notMem ha,card_insert_of_notMem ha',Nat.add_sub_add_right,pow_succ]
    ring

theorem weight_sum : ∑ S ∈ A.powerset, weight A p S = 1 := by
  induction A using Finset.induction_on with
  | empty => simp [weight]
  | @insert a A ha ih =>
    rw [split_weights A p ha (fun _ t => t),← mul_sum,← mul_sum,ih]
    ring

theorem law_sum : ∑ x ∈ support A, law A p x = 1 := by
  unfold law support
  rw [sum_fiberwise_of_maps_to (fun S hS => mem_image_of_mem total hS),weight_sum]

theorem law_out (x : ℤ) (hx : x ∉ support A) : law A p x = 0 := by
  exact sum_eq_zero fun S hS =>
    (hx (mem_image.mpr ⟨S,(mem_filter.mp hS).1,(mem_filter.mp hS).2⟩)).elim

variable (hp : 0 < p) (hhi : p ≤ 1/2)
include hp hhi

theorem weight_pos (S : Finset ℕ) : 0 < weight A p S := by
  have : 0 < 1-p := by linarith
  unfold weight
  positivity

theorem law_nonneg (x : ℤ) : 0 ≤ law A p x :=
  sum_nonneg fun S _ => (weight_pos A p hp hhi S).le

theorem weight_le_law (S : Finset ℕ) (hS : S ∈ A.powerset) :
    weight A p S ≤ law A p (total S) :=
  single_le_sum (f := weight A p) (fun T _ => (weight_pos A p hp hhi T).le)
    (mem_filter.mpr ⟨hS,rfl⟩)

theorem law_mem (x : ℤ) (hx : x ∈ support A) :
    p ^ A.card ≤ law A p x ∧ law A p x ≤ 1 := by
  constructor
  · obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
    refine le_trans ?_ (weight_le_law A p hp hhi S hS)
    have hh := card_le_card (mem_powerset.mp hS)
    have hb := pow_le_pow_left₀ hp.le (show p ≤ 1-p by linarith) (A.card - S.card)
    have hc := mul_le_mul_of_nonneg_left hb (pow_nonneg hp.le S.card)
    rw [← pow_add, Nat.add_sub_of_le hh] at hc
    exact hc
  · rw [← law_sum A p]
    exact single_le_sum (f := law A p) (fun y _ => law_nonneg A p hp hhi y) hx

theorem law_pos (x : ℤ) (hx : x ∈ support A) : 0 < law A p x :=
  lt_of_lt_of_le (pow_pos hp _) (law_mem A p hp hhi x hx).1

omit hp hhi in
theorem law_insert {a : ℕ} (ha : a ∉ A) (x : ℤ) :
    law (insert a A) p x = (1-p)*law A p x + p*law A p (x-a) := by
  unfold law
  rw [sum_filter, split_weights A p ha (fun S t => if total S = x then t else 0),
    sum_filter,sum_filter,mul_sum,mul_sum]
  congr 1
  · exact sum_congr rfl fun S _ => by simp [mul_ite]
  · refine sum_congr rfl fun S hS => ?_
    have ha' : a ∉ S := fun h => ha (mem_powerset.mp hS h)
    have he : total (insert a S) = a + total S := sum_insert ha'
    rw [he, mul_ite,mul_zero]
    simp only [show ((a:ℤ) + total S = x) ↔ total S = x-a by omega]

theorem factor_removal (a : ℕ) (ha : a ∈ A) (x : ℤ) :
    (1-p)*law (A.erase a) p x ≤ law A p x ∧
    p*law (A.erase a) p x ≤ law A p (x+a) := by
  have he (z : ℤ) := law_insert (A.erase a) p (notMem_erase a A) z
  simp only [insert_erase ha] at he
  rw [he x,he (x+a),add_sub_cancel_right]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le (law_nonneg _ p hp hhi _)),
    le_add_of_nonneg_left (mul_nonneg (by linarith) (law_nonneg _ p hp hhi _))⟩

theorem weight_entropy :
    ∑ S ∈ A.powerset, -(weight A p S * Real.log (weight A p S)) =
      A.card * (-(p*Real.log p) - (1-p)*Real.log (1-p)) := by
  have hq : 0 < 1-p := by linarith
  induction A using Finset.induction_on with
  | empty => simp [weight]
  | @insert a A ha ih =>
    have hsplit (q : ℝ) (h : 0 < q) :
        ∑ S ∈ A.powerset, -(q * weight A p S * Real.log (q * weight A p S)) =
        -q * Real.log q + q * ∑ S ∈ A.powerset, -(weight A p S * Real.log (weight A p S)) := by
      calc
        _ = ∑ S ∈ A.powerset, ((-q * Real.log q) * weight A p S +
            q * -(weight A p S * Real.log (weight A p S))) := by
          refine sum_congr rfl fun S hS => ?_
          rw [Real.log_mul h.ne' (weight_pos A p hp hhi S).ne']
          ring
        _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,weight_sum,mul_one]
    rw [split_weights A p ha (fun _ t => -(t * Real.log t)),hsplit _ hq,hsplit _ hp,
      ih,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    ring

theorem entropy :
    ∑ x ∈ support A, -(law A p x * Real.log (law A p x)) ≤
      A.card * p * Real.log (Real.exp 1 / p) := by
  calc
    _ ≤ ∑ x ∈ support A, ∑ S ∈ A.powerset with total S = x,
        -(weight A p S * Real.log (weight A p S)) := by
      refine sum_le_sum fun x hx => ?_
      conv_lhs => arg 1; lhs; unfold law
      rw [sum_mul, ← sum_neg_distrib]
      refine sum_le_sum fun S hS => neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.log_le_log (weight_pos A p hp hhi S) ?_) (weight_pos A p hp hhi S).le)
      rw [← (mem_filter.mp hS).2]
      exact weight_le_law A p hp hhi S (mem_filter.mp hS).1
    _ = A.card * (-(p*Real.log p) - (1-p)*Real.log (1-p)) := by
      unfold support
      rw [sum_fiberwise_of_maps_to (fun S hS => mem_image_of_mem total hS),weight_entropy A p hp hhi]
    _ ≤ _ := by
      have hq : 0 < 1-p := by linarith
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
      rw [Real.log_inv] at h
      have hh := mul_le_mul_of_nonneg_left h hq.le
      rw [mul_sub,mul_inv_cancel₀ hq.ne'] at hh
      rw [Real.log_div (Real.exp_pos 1).ne' hp.ne',Real.log_exp,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

omit hp hhi in
private theorem sum_erase (a : ℕ) : ∑ x ∈ support A, law (A.erase a) p x = 1 := by
  have he : support (A.erase a) ⊆ support A := by
    unfold support
    intro x hx
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem total (mem_powerset.mpr ((mem_powerset.mp hS).trans (erase_subset _ _)))
  rw [← law_sum (A.erase a) p]
  exact (sum_subset he (fun x _ hx => law_out _ p x hx)).symm

theorem overlap_each (a : ℕ) (ha : a ∈ A) (x : ℤ) :
    Real.sqrt (p*(1-p)) * law (A.erase a) p x ≤
      Real.sqrt (law A p x) * Real.sqrt (law A p (x+a)) := by
  obtain ⟨h1,h2⟩ := factor_removal A p hp hhi a ha x
  have h := law_nonneg (A.erase a) p hp hhi x
  apply le_trans _ (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul (by linarith : 0 ≤ 1-p),Real.sqrt_mul hp.le, Real.sqrt_mul hp.le]
  have hs := Real.sq_sqrt h
  apply le_of_eq
  linear_combination -Real.sqrt p * Real.sqrt (1-p) * hs

theorem overlap (a : ℕ) (ha : a ∈ A) :
    Real.sqrt (p*(1-p)) ≤
    ∑ x ∈ support A, Real.sqrt (law A p x) * Real.sqrt (law A p (x+a)) := by
  have h := sum_le_sum (s := support A) fun x _ => overlap_each A p hp hhi a ha x
  rwa [← mul_sum,sum_erase,mul_one] at h

theorem cap_overlap (a : ℕ) (ha : a ∈ A) :
    Real.sqrt p * (1-p) ≤ ∑ x ∈ support A,
      min (Real.sqrt (law A p x) * Real.sqrt (law A p (x+a))) (Real.sqrt p * law A p x) := by
  have hq : 0 ≤ 1-p := by linarith
  have hh : 1-p ≤ Real.sqrt (1-p) :=
    (Real.le_sqrt hq hq).mpr (by nlinarith)
  calc
    _ = ∑ x ∈ support A, Real.sqrt p * (1-p) * law (A.erase a) p x := by
      rw [← mul_sum,sum_erase,mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => le_min ?_ ?_
      · refine le_trans ?_ (overlap_each A p hp hhi a ha x)
        rw [Real.sqrt_mul hp.le]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
          (law_nonneg _ p hp hhi _)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (factor_removal A p hp hhi a ha x).1 (Real.sqrt_nonneg _)

end Bernoulli
end Sine
