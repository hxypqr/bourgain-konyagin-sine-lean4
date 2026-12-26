import Sine.NoiseHellinger

/-! Exponential control of the cumulative edge energy.
The induction allows an arbitrary terminal potential on the last noise level.
Splitting this potential over the two possible next bits avoids a path space. -/

noncomputable section
namespace Sine.Noise
open Finset Real
variable {E : Finset ℤ} {P : ℤ → ℝ}

private lemma exp_mid (r s : ℝ) : 2 * exp ((r+s)/2) ≤ exp r + exp s := by
  have h := sq_nonneg (exp (r/2) - exp (s/2))
  rw [add_div,exp_add]
  have hr : exp r = exp (r/2)^2 := by rw [sq,← exp_add,add_halves]
  have hs : exp s = exp (s/2)^2 := by rw [sq,← exp_add,add_halves]
  nlinarith

private lemma two_sums (S : Finset ℤ) (b : ℤ) (A f : ℤ → ℝ) (hA : ∀ w, 0 ≤ A w) :
    2 * (∑ w ∈ S, A w * exp ((f w+f (w+b))/2)) ≤
      ∑ w ∈ S ∪ S.image (fun w => w+b), (A w + A (w-b))*exp (f w) := by
  let T := S.image (fun w => w+b)
  have he : (∑ w ∈ S, A w * exp (f (w+b))) = ∑ w ∈ T, A (w-b)*exp (f w) := by
    unfold T
    rw [sum_image (show Function.Injective (fun w : ℤ => w+b) from
      fun i j h => add_right_cancel h).injOn]
    simp
  have hu : 2 * (∑ w ∈ S, A w * exp ((f w+f (w+b))/2)) ≤
      (∑ w ∈ S, A w * exp (f w)) + ∑ w ∈ S, A w * exp (f (w+b)) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro w _
    rw [mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (exp_mid _ _) (hA w)
  rw [he] at hu
  apply hu.trans
  simp_rw [add_mul,sum_add_distrib]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg subset_union_left
    (fun w _ _ => mul_nonneg (hA _) (exp_pos _).le))
    (sum_le_sum_of_subset_of_nonneg subset_union_right
      (fun w _ _ => mul_nonneg (hA _) (exp_pos _).le))

private def running (P : ℤ → ℝ) (a : ℤ) (j : ℕ) (x : ℤ) :=
  ∑ i ∈ range j, avg (i+1) (step P a i) x

private lemma propagate (hP : Law E P) (a : ℤ) (j : ℕ) (F : ℤ → ℝ) :
    ∃ S : Finset ℤ, (∑ x ∈ E, √(P x*P (x+a)) * exp (running P a j x + avg j F x)) ≤
      (∑ w ∈ S, affinity P a j w * exp (F w)) / 2^j := by
  induction j generalizing F with
  | zero =>
    refine ⟨E,?_⟩
    simp [running,avg_zero,affinity,mass_zero]
  | succ j ih =>
    let f := fun w => step P a j w + F w
    let g := fun w => (f w + f (w+2^j))/2
    obtain ⟨S,hS⟩ := ih g
    let T := S ∪ S.image (fun w => w+2^j)
    have he (x : ℤ) : running P a (j+1) x + avg (j+1) F x =
        running P a j x + avg j g x := by
      unfold running
      rw [sum_range_succ,add_assoc,← avg_add,avg_succ]
    refine ⟨T,?_⟩
    simp_rw [he]
    apply hS.trans
    have hh := two_sums S (2^j) (affinity P a j) f (fun _ => sqrt_nonneg _)
    have hstep : 2 * (∑ w ∈ S, affinity P a j w * exp (g w)) ≤
        ∑ w ∈ T, affinity P a (j+1) w * exp (F w) := by
      apply hh.trans
      apply sum_le_sum
      intro w _
      unfold f
      rw [exp_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (affinity_step hP a j w) (exp_pos _).le
    rw [pow_succ]
    apply le_trans _ (div_le_div_of_nonneg_right hstep (by positivity))
    exact le_of_eq (by ring)

private lemma mass_sum (hP : Law E P) (j : ℕ) (S : Finset ℤ) (a : ℤ) :
    (∑ w ∈ S, mass P j (w+a)) ≤ 2^j := by
  unfold mass
  rw [sum_comm]
  have h : ∀ z : ℕ, (∑ w ∈ S, P (w+a-z)) ≤ 1 := by
    intro z
    let f := fun w : ℤ => w+a-z
    have hi : Function.Injective f := fun _ _ h => by unfold f at h; omega
    have he : (∑ w ∈ S, P (w+a-z)) = ∑ w ∈ S.image f, P w := (sum_image hi.injOn).symm
    rw [he,← hP.total]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂:=E))
      (fun _ _ _ => hP.nonneg _))
    exact le_of_eq (sum_subset (subset_union_right (s₁:=S.image f))
      (fun w _ hw => hP.support w hw)).symm
  apply le_trans (sum_le_sum (fun z _ => h z))
  simp

private lemma edge_exp (hP : Law E P) (a : ℤ) (j : ℕ) :
    (∑ x ∈ E, √(P x * P (x+a)) * exp (running P a j x)) ≤ 1 := by
  obtain ⟨S,h⟩ := propagate hP a j (fun _ => 0)
  simp only [avg_const,add_zero,exp_zero,mul_one] at h
  apply h.trans
  rw [div_le_one (by positivity)]
  apply le_trans (sum_le_sum (s:=S) (fun w _ => affinity_le hP a j w))
  rw [← sum_div,sum_add_distrib]
  have h₀ := mass_sum hP j S 0
  simp only [add_zero] at h₀
  linarith [mass_sum hP j S a]

theorem energy (hP : Law E P) (J : Finset ℕ) (a : ℤ) :
    (∑ x ∈ E, √(P x * P (x+a)) * exp
      ((∑ j ∈ J, (u P j (x+a)-u P j x)^2)/16)) ≤ 1 := by
  let T := J.image Nat.succ
  have hs : T ⊆ range (T.sup id + 1) := fun i hi => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  apply le_trans _ (edge_exp hP a (T.sup id + 1))
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply exp_le_exp.mpr
  unfold running
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ =>
    div_nonneg (sum_nonneg (fun _ _ => step_nonneg _ _ _ _)) (by positivity)))
  unfold T
  rw [sum_image Nat.succ_injective.injOn,sum_div]
  exact sum_le_sum fun j _ => observable_le P a j x

end Sine.Noise
