import Sine.Coarse

/-! The signal is read at a coarser scale than the one stopping the tail. -/
noncomputable section
namespace Sine
open Finset

variable {a : ℕ} {v e : ℕ → ℝ} {I : Finset ℕ} {R : ℝ} {k : ℕ}

lemma charge_sum (I : Finset ℕ) (v : ℕ → ℝ) :
    ∑ i ∈ I, charge I v i ≤ 4 := (total_charge v I).trans (sub_le_self _
      (div_nonneg (by norm_num) (add_nonneg zero_le_one (sum_nonneg (fun _ _ => g_nonneg _)))))

lemma prior_stop (ha : 0 < a) (hi : scale a ∈ I)
    (hl : ∀ i, |v i| ≤ (a:ℝ)/2^i)
    (he : ∀ i, a ≤ 2^i → |v i - (a:ℝ)/2^i| ≤ e i)
    (hz : penalty I a e ≤ 1/10^90) {i : ℕ} (h : ¬a ≤ 2^i) :
    1/128 ≤ before I (fun j => g (v j)) i := by
  have hp := (scale_bounds a ha).1
  have ht : i < scale a := by
    by_contra! ht
    exact h (hp.trans (Nat.pow_le_pow_right (by decide) ht))
  obtain ⟨_,hr,hu⟩ := band_scale ha 0
  simp only [add_zero,zero_add,pow_zero,pow_one,div_one] at hr hu
  have hh := visible hi hp ((by norm_num : (1:ℝ)/2^81 ≤ 1/2) |>.trans hr) (he _ hp) hz
  have h₁ : 1/4 ≤ v (scale a) := by linarith
  have h₂ := (le_abs_self _).trans ((hl _).trans hu)
  have hg : 1/128 ≤ g (v (scale a)) := by
    nlinarith [g_lower (by linarith : 0 ≤ v (scale a)) h₂]
  unfold before
  have hs := single_le_sum (s := I)
    (f := fun j => if i < j then g (v j) else 0)
    (fun j _ => by split; exact g_nonneg _; exact le_rfl) hi
  simp only [if_pos ht] at hs
  exact hg.trans hs

lemma phi_min (hR : 1 ≤ R) (hk : 10^44*R ≤ (4:ℝ)^k)
    (hball : ∑ i ∈ I, (v i)^2 ≤ R) :
    -16 ≤ phi R k I v := by
  have h (i : ℕ) :
      -(4 * charge I v i) ≤
        Sine.h (v i) * damp R k (before I (fun j => g (v j)) i) := by
    obtain ⟨ha,hb⟩ := prior v I i
    have hs := hb.trans (mul_le_mul_of_nonneg_left hball (by norm_num))
    have ht := damp_decay (by linarith : 0 < R) ha hs hk
    exact (abs_le.mp (tail_charge ha (abs_h_le _) (sq_nonneg _) ht.1)).1
  have hh := sum_le_sum (s := I) (fun i _ => h i)
  rw [sum_neg_distrib, ← Finset.mul_sum] at hh
  exact le_trans (by linarith [charge_sum I v]) hh

set_option maxHeartbeats 800000 in
theorem direction (ha : 0 < a) (hi : scale a ∈ I) (hi' : scale a + 80 ∈ I)
    (hl : ∀ i, |v i| ≤ (a:ℝ)/2^i)
    (he : ∀ i, a ≤ 2^i → |v i - (a:ℝ)/2^i| ≤ e i)
    (hR : 1 ≤ R) (hk : 10^44*R ≤ (4:ℝ)^k) (hk' : (4:ℝ)^k ≤ 4*10^44*R)
    (hball : ∑ i ∈ I, (v i)^2 ≤ R) :
    1/10^78 - 10^96*penalty I a e ≤ phi R k I v := by
  by_cases hz : penalty I a e ≤ 1/10^90
  case neg => linarith [phi_min hR hk hball]
  let r := scale a + 80
  have step (i : ℕ) :
      (if r = i then (1:ℝ)/10^77 else 0) -
        (if a ≤ 2^i then (a:ℝ)/2^i*(e i)^2 else 0) -
        1/10^82 * charge I v i ≤
        h (v i) * damp R k (before I (fun j => g (v j)) i) := by
    obtain ⟨h1,h2⟩ := prior v I i
    have hs := h2.trans (mul_le_mul_of_nonneg_left hball (by norm_num))
    have hw := screen_bounds (by linarith : 0 < R) h1 hs k
    have hc : 0 ≤ 1/10^82 * charge I v i := mul_nonneg (by norm_num) (charge_nonneg _ _ _)
    by_cases hm : r = i
    · subst i
      rw [if_pos rfl]
      refine le_trans ?_ (pulse ha hi' hl he hz hR hk')
      have ht : 0 ≤ (if a ≤ 2^r then (a:ℝ)/2^r*(e r)^2 else 0) := by split <;> positivity
      linarith only [ht,hc]
    rw [if_neg hm]
    by_cases hp : a ≤ 2^i
    · rw [if_pos hp, zero_sub]
      have hri : (a:ℝ)/2^i ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hp)
      exact (sub_le_self _ hc).trans (negative_part (by positivity) hri (hl i) (he i hp)
        hw.1 hw.2.1)
    rw [if_neg hp, sub_zero, zero_sub]
    have hh := prior_stop ha hi hl he hz hp
    have hh' := (damp_decay (by linarith : 0 < R) h1 hs hk).2 hh
    exact (abs_le.mp (tail_charge h1 (abs_h_le _) hw.1 hh')).1
  have hsum := sum_le_sum (s := I) (fun i _ => step i)
  rw [sum_sub_distrib, sum_sub_distrib, sum_ite_eq, if_pos hi', ← Finset.mul_sum] at hsum
  refine le_trans ?_ hsum
  have hn := penalty_nonneg I a e
  unfold penalty at *
  linarith only [hz,hn,charge_sum I v]

theorem phi_neg (R : ℝ) (k : ℕ) (I : Finset ℕ) (v : ℕ → ℝ) :
    phi R k I (fun j => -v j) = -phi R k I v := by
  have he (d : ℝ) : g (-d) = g d := by simp [g, mul_neg]
  simp [phi, he, h, neg_mul, sum_neg_distrib]

end Sine
