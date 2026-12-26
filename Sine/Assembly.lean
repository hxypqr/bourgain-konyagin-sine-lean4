import Sine.Oriented
import Sine.Parameters
import Sine.Approx
import Sine.EdgeTest
import Sine.NoiseEnergy
import Sine.BalanceMaster

/-! Assembly of the ordered test directly from a finitely supported law. -/
noncomputable section
namespace Sine
open Finset Real Filter

set_option maxHeartbeats 800000 in
theorem ordered_test : OrderedTest := by
  obtain ⟨C,hC,h⟩ := parameters
  refine ⟨1/10^78, max C (10^100), by norm_num, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with N hN hn
  intro A h0 ha E P h₁ h₂ h₃
  subst N
  have hP : Noise.Law E P := ⟨h₁,h₂,h₃⟩
  let R := 128 * log (2*A.card)
  obtain ⟨k,m,d,hparams⟩ := hN
  dsimp only at hparams
  obtain ⟨hR,hm,hd,hd',hk,hk',hb,hb',he,ht⟩ := hparams
  have hi : (scales A).card < 2^d := by
    refine lt_of_le_of_lt ?_ hd'
    unfold scales
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  obtain ⟨K,hK,happ⟩ := ordered_approx E (scales A) (Noise.u P) R k m d hR hm hd hi
  refine ⟨K, hK.mono (hb.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (loss_nonneg hn)))), ?_⟩
  have hbound (x) (hx : x ∈ E) (y) (hy : y ∈ E) : |K x y| ≤ (A.card:ℝ) := by
    simpa using (hK.bound hx hy).trans hb'
  let Z := fun a x => penalty (scales A) a (fun i => Noise.err P i x)
  have hZ (a) (x) : 0 ≤ Z a x := penalty_nonneg _ _ _
  have hp := penalty_total h0 hP (scales A)
  have he' : 0 ≤ dyadic A * (∑ x ∈ E, -(P x * log (P x))) := by
    have hz : 0 ≤ ∑ a ∈ A, ∑ x ∈ E, P x * Z a x :=
      sum_nonneg fun a _ => sum_nonneg fun x _ => mul_nonneg (h₁ x) (hZ a x)
    have hpos := hz.trans hp
    linarith only [hpos]
  intro p hlo hhi
  have hed := edge_test E A P hP (scales A) R K Z (fun a _ x _ => hZ a x) hp hbound
    (fun a ha x hx y hy hball => oriented hP
      (Nat.pos_of_ne_zero (by rintro rfl; exact h0 ha)) ha hR hk hk' x y hball
      ((happ x hx y hy hball).trans he))
    ht (Noise.energy hP (scales A)) hn p hlo hhi
  refine le_trans (sub_le_sub_left ?_ _) hed
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (sqrt_nonneg _) he')

end Sine
