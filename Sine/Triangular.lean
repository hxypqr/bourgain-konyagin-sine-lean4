import Sine.Kernel

/-! # Order on the retained scales as a sum of bounded separated tests -/
noncomputable section
namespace Sine
open Finset

/-- A constructive decomposition, so the same budget controls errors and costs. -/
inductive Pieces : (ℕ → ℕ → ℂ) → ℝ → Prop
  | zero : Pieces (fun _ _ => 0) 0
  | rank (u v : ℕ → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
      Pieces (fun i j => u i * v j) 1
  | add {F G : ℕ → ℕ → ℂ} {b c : ℝ} (hf : Pieces F b) (hg : Pieces G c) :
      Pieces (fun i j => F i j + G i j) (b+c)
  | half {F : ℕ → ℕ → ℂ} {b : ℝ} (hf : Pieces F b) :
      Pieces (fun i j => (2:ℂ)⁻¹ * F i j) ((2:ℝ)⁻¹*b)

namespace Pieces

theorem mul {F G : ℕ → ℕ → ℂ} {b c : ℝ} (hf : Pieces F b) (hg : Pieces G c) :
    Pieces (fun i j => F i j * G i j) (b*c) := by
  induction hf with
  | zero => simpa using zero
  | add _ _ i j => simp_rw [add_mul]; exact i.add j
  | half _ i => simp_rw [mul_assoc]; exact i.half
  | rank u v hu hv =>
    induction hg with
    | zero => simpa using zero
    | add _ _ i j => simp_rw [mul_add]; exact i.add j
    | half _ i => simp only [one_mul] at i ⊢; simpa only [mul_left_comm ((2:ℂ)⁻¹)] using i.half
    | rank a b ha hb =>
      simp only [one_mul]
      simp_rw [mul_mul_mul_comm (u _) (v _) (a _) (b _)]
      exact rank _ _ (fun i => by rw [norm_mul]; exact mul_le_one₀ (hu i) (norm_nonneg _) (ha i))
        (fun j => by rw [norm_mul]; exact mul_le_one₀ (hv j) (norm_nonneg _) (hb j))

theorem one : Pieces (fun _ _ => 1) 1 := by
  simpa using rank (fun _ => 1) (fun _ => 1) (by simp) (by simp)

theorem same (i j : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ x, i x ∈ s) :
    Pieces (fun x y => if i x = j y then 1 else 0) 1 := by
  let t (k n : ℕ) : ℂ := if n = k then -1 else 1
  let K (k x y : ℕ) := (2:ℂ)⁻¹ * (1 + t k (i x) * t k (j y))
  have hp (z : Finset ℕ) : Pieces (fun x y => ∏ k ∈ z, K k x y) 1 := by
    induction z using Finset.induction_on with
    | empty => simpa using one
    | @insert k z hk ih =>
      have h := rank (fun x => t k (i x)) (fun y => t k (j y))
        (by intro x; dsimp [t]; split <;> simp) (by intro y; dsimp [t]; split <;> simp)
      have hv : Pieces (K k) 1 := by
        have hv := (one.add h).half
        rw [show (2:ℝ)⁻¹*(1+1) = 1 by norm_num] at hv
        exact hv
      simp only [prod_insert hk]
      simpa only [mul_one] using hv.mul ih
  have e : (fun x y => ∏ k ∈ s, K k x y) = (fun x y => if i x = j y then (1:ℂ) else 0) := by
    funext x y
    split
    next h =>
      refine prod_eq_one fun k _ => ?_
      dsimp [K,t]
      rw [h]
      split <;> norm_num
    next h => exact prod_eq_zero (hs x) (by simp [K,t,Ne.symm h])
  rw [← e]
  exact hp s

theorem lt (n : ℕ) (i j : ℕ → ℕ) (hi : ∀ x, i x < 2^n) (hj : ∀ y, j y < 2^n) :
    Pieces (fun x y => if i x < j y then 1 else 0) n := by
  induction n generalizing i j with
  | zero =>
    have he : (fun x y => if i x < j y then (1:ℂ) else 0) = (fun _ _ => 0) := by
      funext x y
      have h := hj y
      rw [pow_zero] at h
      exact if_neg (by omega)
    rw [he, Nat.cast_zero]
    exact zero
  | succ n ih =>
    have hk (x) : i x / 2 < 2^n := by have := hi x; rw [pow_succ] at this; omega
    have h := ih (fun x => i x / 2) (fun y => j y / 2) hk
      (fun y => by have := hj y; rw [pow_succ] at this; omega)
    have he := same (fun x => i x / 2) (fun y => j y / 2) (range (2^n))
      (fun x => mem_range.mpr (hk x))
    have hp := rank (fun x => if i x % 2 = 0 then 1 else 0)
      (fun y => if j y % 2 = 1 then 1 else 0) (by intro x; split <;> simp)
      (by intro y; split <;> simp)
    have hc := h.add (he.mul hp)
    rw [mul_one] at hc
    rw [Nat.cast_succ]
    convert hc using 1
    funext x y
    split_ifs <;> first | omega | norm_num

def idx (s : Finset ℕ) (i : ℕ) := (s.filter (· < i)).card

theorem idx_lt {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s) (_hj : j ∈ s) :
    idx s i < idx s j ↔ i < j := by
  constructor
  · intro h
    by_contra! hh
    exact not_le_of_gt h (card_le_card (monotone_filter_right _ (fun _ _ e => e.trans_le hh)))
  · intro h
    apply card_lt_card
    refine ⟨?_, ?_⟩
    · exact monotone_filter_right _ (fun _ _ e => e.trans h)
    · intro h'
      exact lt_irrefl i (mem_filter.mp (h' (mem_filter.mpr ⟨hi,h⟩))).2

end Pieces
end Sine
