import Mathlib

/-! Finite dual formulation of kernel cost. A test is any coefficient matrix
whose bilinear pairing with two bounded factors is uniformly bounded by t.
This formulation is stable under limits and integration. -/

noncomputable section
namespace Sine
open Finset
open scoped BigOperators ComplexConjugate

def pairing (E : Finset ℤ) (D K : ℤ → ℤ → ℂ) : ℂ :=
  ∑ x ∈ E, ∑ y ∈ E, D x y * K x y

def Test (E : Finset ℤ) (D : ℤ → ℤ → ℂ) (t : ℝ) : Prop :=
  ∀ g h : ℤ → ℂ, (∀ x ∈ E, ‖g x‖ ≤ 1) → (∀ y ∈ E, ‖h y‖ ≤ 1) →
    ‖pairing E D (fun x y => g x * h y)‖ ≤ t

structure Cost (E : Finset ℤ) (K : ℤ → ℤ → ℂ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  test : ∀ (D : ℤ → ℤ → ℂ) (t : ℝ), 0 ≤ t → Test E D t → ‖pairing E D K‖ ≤ B * t

namespace Cost
variable {E : Finset ℤ} {K L : ℤ → ℤ → ℂ} {B C : ℝ}

theorem mono (hK : Cost E K B) (h : B ≤ C) : Cost E K C :=
  ⟨hK.nonneg.trans h, fun D t ht hD =>
    (hK.test D t ht hD).trans (mul_le_mul_of_nonneg_right h ht)⟩

theorem congr (hK : Cost E K B) (h : ∀ x ∈ E, ∀ y ∈ E, K x y = L x y) : Cost E L B := by
  refine ⟨hK.nonneg, fun D t ht hD => ?_⟩
  have he : pairing E D K = pairing E D L :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [h x hx y hy]
  rw [← he]
  exact hK.test D t ht hD

theorem bound (hK : Cost E K B) {x y : ℤ} (hx : x ∈ E) (hy : y ∈ E) : ‖K x y‖ ≤ B := by
  let D : ℤ → ℤ → ℂ := fun i j => if i = x then (if j = y then 1 else 0) else 0
  have he (M : ℤ → ℤ → ℂ) : pairing E D M = M x y := by
    simp [pairing,D,ite_mul,hx,hy]
  have hD : Test E D 1 := by
    intro g h hg hh
    rw [he,norm_mul]
    simpa using mul_le_mul (hg x hx) (hh y hy) (norm_nonneg _) zero_le_one
  simpa only [he, mul_one] using hK.test D 1 zero_le_one hD

theorem zero (E : Finset ℤ) : Cost E (fun _ _ => 0) 0 :=
  ⟨le_rfl, by intros; simp [pairing]⟩

theorem rankOne (g h : ℤ → ℂ) (hg : ∀ x ∈ E, ‖g x‖ ≤ 1) (hh : ∀ y ∈ E, ‖h y‖ ≤ 1) :
    Cost E (fun x y => g x * h y) 1 :=
  ⟨zero_le_one, fun _ _ _ hd => by simpa only [one_mul] using hd g h hg hh⟩

theorem one (E : Finset ℤ) : Cost E (fun _ _ => 1) 1 := by
  simpa using rankOne (E := E) (fun _ => 1) (fun _ => 1) (by simp) (by simp)

theorem add (hK : Cost E K B) (hL : Cost E L C) :
    Cost E (fun x y => K x y + L x y) (B+C) := by
  refine ⟨add_nonneg hK.nonneg hL.nonneg, fun D t ht hD => ?_⟩
  simp only [pairing, mul_add, sum_add_distrib, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hK.test D t ht hD) (hL.test D t ht hD))

theorem mul (hK : Cost E K B) (hL : Cost E L C) :
    Cost E (fun x y => K x y * L x y) (B*C) := by
  refine ⟨mul_nonneg hK.nonneg hL.nonneg, fun D t ht hD => ?_⟩
  let W := fun x y => D x y * L x y
  have hw : Test E W (C*t) := by
    intro g h hg hh
    let V := fun x y => D x y * (g x*h y)
    have hv : Test E V t := by
      intro u v hu hv
      have hg' (x) (hx : x ∈ E) : ‖g x * u x‖ ≤ 1 := by
        rw [norm_mul]
        simpa using mul_le_mul (hg x hx) (hu x hx) (norm_nonneg _) zero_le_one
      have hh' (x) (hx : x ∈ E) : ‖h x * v x‖ ≤ 1 := by
        rw [norm_mul]
        simpa using mul_le_mul (hh x hx) (hv x hx) (norm_nonneg _) zero_le_one
      refine le_trans (le_of_eq (congrArg norm ?_)) (hD _ _ hg' hh')
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by dsimp [V];ring
    refine le_trans (le_of_eq (congrArg norm ?_)) (hL.test V t ht hv)
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by dsimp [V,W];ring
  rw [mul_assoc]
  refine le_trans (le_of_eq (congrArg norm ?_)) (hK.test W _ (mul_nonneg hL.nonneg ht) hw)
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by dsimp [W];ring

theorem smul (hK : Cost E K B) (a : ℂ) :
    Cost E (fun x y => a*K x y) (‖a‖*B) := by
  refine ⟨mul_nonneg (norm_nonneg a) hK.nonneg, fun D t ht hD => ?_⟩
  have he : pairing E D (fun x y => a*K x y) = a * pairing E D K := by
    simp only [pairing, Finset.mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [he,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK.test D t ht hD) (norm_nonneg _)

theorem sum {α : Type*} (s : Finset α) (K : α → ℤ → ℤ → ℂ) (B : α → ℝ)
    (h : ∀ i ∈ s, Cost E (K i) (B i)) :
    Cost E (fun x y => ∑ i ∈ s, K i x y) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero E
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {α : Type*} (s : Finset α) (K : α → ℤ → ℤ → ℂ) (B : α → ℝ)
    (h : ∀ i ∈ s, Cost E (K i) (B i)) :
    Cost E (fun x y => ∏ i ∈ s, K i x y) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one E
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Cost

end Sine
