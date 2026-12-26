import Sine.TestDef
import Sine.BalanceGrowth
import Sine.BalanceEdge
import Sine.Bernoulli

/-! # The ordered test implies the master inequality -/

noncomputable section
namespace Sine
open Real Finset Filter

private lemma edge_arithmetic {N D p M H S t c C L r : ℝ}
    (hN : 0 ≤ N) (hD : 0 ≤ D) (hM : 0 ≤ M) (hp : 0 < p) (hu : p ≤ 1/2)
    (hc : 0 < c) (hC : 0 < C) (hL : 32 ≤ L) (hr : L ≤ exp r)
    (hover : N * (sqrt p * (1-p)) ≤ S)
    (hent : H ≤ N * p * log (exp 1/p))
    (hdir : c*S - c/4*N*sqrt p - C*sqrt p*D*H ≤ t)
    (ht : t ≤ 2*M*(16*L*exp (C*r))) :
    N*sqrt p*(c/4-(C+2)*D*p*log (exp 1/p)) ≤ M*exp ((C+2)*r) := by
  have hs : N*sqrt p/2 ≤ S := by
    refine le_trans ?_ hover
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ N*sqrt p)]
  have hl : 0 ≤ log (exp 1/p) := log_nonneg ((one_le_div hp).mpr
    ((show p ≤ 1 by linarith).trans (one_le_exp_iff.mpr zero_le_one)))
  have he := mul_le_mul_of_nonneg_left hent (by positivity : 0 ≤ C*sqrt p*D)
  have hb : 32*L ≤ exp r * exp r :=
    mul_le_mul (hL.trans hr) hr (by linarith) (exp_pos _).le
  calc
    _ ≤ c*S - c/4*N*sqrt p - C*sqrt p*D*H := by
      linarith only [mul_le_mul_of_nonneg_left hs hc.le,he,
        show 0 ≤ N*sqrt p*D*p*log (exp 1/p) by positivity]
    _ ≤ _ := hdir.trans ht
    _ = M*exp (C*r)*(32*L) := by ring
    _ ≤ M*exp (C*r)*(exp r*exp r) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [add_mul,two_mul,exp_add,exp_add]; ring

/-- Only the approximation and directional information in OrderedTest
is required here. Entropy, capped overlaps, the cap multiplier and
the Fourier operator estimate are supplied by their finite proofs. -/
theorem master_of_ordered (h : OrderedTest) : Master := by
  obtain ⟨c,C,hc,hC,hdir⟩ := h
  refine ⟨C+2,c/4,by positivity,by positivity,?_⟩
  filter_upwards [hdir, eventually_ge_atTop 2, log_two_mul_tendsto.eventually_ge_atTop 32,
    log_two_mul_tendsto.eventually_ge_atTop (exp 1)] with N hN hn hL he
  intro A h₀ hA p hlo hhi
  have hp : 0 < p := lt_of_lt_of_le (by positivity : 0 < 1/(N:ℝ)^2) hlo
  let E := Bernoulli.support A
  let P := Bernoulli.law A p
  have hn' : ∀ x, 0 ≤ P x := Bernoulli.law_nonneg A p hp hhi
  have ho : ∀ x ∉ E, P x = 0 := Bernoulli.law_out A p
  have hs : ∑ x ∈ E, P x = 1 := Bernoulli.law_sum A p
  have hr : ∀ x ∈ E, p^N ≤ P x ∧ P x ≤ 1 := by
    rw [← hA]
    exact Bernoulli.law_mem A p hp hhi
  obtain ⟨K,hk,ht⟩ := hN A h₀ hA E P hn' ho hs
  have hover := sum_le_sum (s := A) (fun a ha => Bernoulli.cap_overlap A p hp hhi a ha)
  rw [sum_const,nsmul_eq_mul,hA] at hover
  have hent := Bernoulli.entropy A p hp hhi
  rw [hA] at hent
  exact edge_arithmetic (Nat.cast_nonneg N) (Nat.cast_nonneg (dyadic A))
    (maximum_nonneg A) hp hhi hc hC hL (log_le_exp_loss he) hover hent
    (ht p hlo hhi) (capped_edge_bound A E N hn p hlo hhi P hn' ho hs hr K _ hk)

end Sine
