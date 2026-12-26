import Mathlib

/-! # Choosing the depth and truncation parameters -/

noncomputable section
namespace Sine.Parameters
open Real

/-- Choose the first power of four above the prescribed threshold. -/
lemma depth {R : ℝ} (hR : 1 ≤ R) :
    ∃ k : ℕ, 10^44*R ≤ (4:ℝ)^k ∧ (4:ℝ)^k ≤ 4*10^44*R := by
  have h : ∃ k : ℕ, 10^44*R ≤ (4:ℝ)^k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (10^44*R) (by norm_num : (1:ℝ) < 4)
    exact ⟨k,hk.le⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  rcases he : Nat.find h with _|k
  · rw [pow_zero]
    linarith
  · have hp := Nat.find_min h (by omega : k < Nat.find h)
    rw [pow_succ]
    linarith

lemma depth_size {L : ℝ} (hL : 1 ≤ L) {k : ℕ}
    (h : (4:ℝ)^k ≤ 4*10^44*(128*L)) :
    (2:ℝ)^(k+1) ≤ 10^25 * sqrt L := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  have hpos : 0 ≤ L := by linarith
  rw [pow_succ (2:ℝ) k, mul_pow, ← pow_mul, Nat.mul_comm k, pow_mul, mul_pow, sq_sqrt hpos,
    show (2:ℝ)^2 = 4 by norm_num]
  linarith

/-- A common integer suffices for truncation and for the binary order test. -/
lemma cutoff {L : ℝ} (hL : 1001 ≤ L) :
    ∃ m : ℕ, 1 ≤ m ∧ 1000*L ≤ m ∧ (m:ℝ) ≤ L^2 := by
  let m := ⌈1000*L⌉₊
  have hl : 0 < L := by linarith
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hu : (m:ℝ) < 1000*L+1 := Nat.ceil_lt_add_one (by positivity)
  exact ⟨m,hm,Nat.le_ceil _,by nlinarith⟩

lemma cutoff_power {N : ℕ} (hN : 1 ≤ N) {m : ℕ}
    (hm : 1000*log (2*(N:ℝ)) ≤ m) :
    2*N < 2^m ∧ (2*(N:ℝ))^5 ≤ (2:ℝ)^m := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hlog : 0 < log (2*(N:ℝ)) := log_pos (by linarith)
  have hh := mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg m)
  have hlt : 2*(N:ℝ) < (2:ℝ)^m := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_pow]
    linarith
  refine ⟨by exact_mod_cast hlt, ?_⟩
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num
  linarith

end Sine.Parameters
