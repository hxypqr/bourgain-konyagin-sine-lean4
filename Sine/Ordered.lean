import Sine.Near
import Sine.Atoms
import Sine.Screen

/-! Binary separation of the order constraint. -/
noncomputable section
namespace Sine
open Finset

def Rows (E : Finset ℤ) (P : ℤ → ℤ → Prop) (I : Finset ℕ) (F : ℕ → Mat) (B δ : ℝ) :=
  ∀ w : ℕ → ℂ, (∀ i ∈ I, ‖w i‖ ≤ 1) →
    Near E P (fun x y => ∑ i ∈ I, w i * F i x y) B δ

variable {E : Finset ℤ} {P : ℤ → ℤ → Prop} {I : Finset ℕ} {F G : ℕ → Mat}
  {B C δ ε : ℝ}

theorem combine {a : ℕ → ℕ → ℂ} {b : ℝ} (ha : Pieces a b)
    (hf : Rows E P I F B δ) (hg : Rows E P I G C ε) (w : ℕ → ℂ)
    (hw : ∀ i ∈ I, ‖w i‖ ≤ 1) :
    Near E P (fun x y => ∑ i ∈ I, w i * (F i x y * ∑ j ∈ I, a i j * G j x y))
      (b*(B*C)) (δ+ε) := by
  induction ha with
  | zero => simpa using Near.zero E P (δ+ε)
  | rank u v hu hv =>
    have h := (hf (fun i => w i*u i) (fun i hi => by
      rw [norm_mul]; exact mul_le_one₀ (hw i hi) (norm_nonneg _) (hu i))).mul (hg v (fun i _ => hv i))
    rw [one_mul]
    convert h using 1
    funext x y
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  | add _ _ ih jh =>
    simp_rw [add_mul, sum_add_distrib, mul_add, sum_add_distrib]
    exact ih.add jh
  | half _ ih =>
    rw [mul_assoc]
    have h := ih.smul ((2:ℂ)⁻¹)
    rw [norm_inv, Complex.norm_ofNat] at h
    convert h using 1
    funext x y
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [mul_assoc, ← Finset.mul_sum]
    ring

def before (I : Finset ℕ) (g : ℕ → ℝ) (i : ℕ) := ∑ j ∈ I, if i < j then g j else 0

theorem prefix_rows {d : ℕ} (hd : I.card < 2^d)
    (hf : Rows E P I F B δ) (hg : Rows E P I G C ε) :
    Rows E P I (fun i x y => F i x y * ∑ j ∈ I, if i < j then G j x y else 0)
      (B*(d*C)) (δ+ε) := by
  intro w hw
  have ht (i) : Pieces.idx I i < 2^d := (card_filter_le _ _).trans_lt hd
  have h := combine (Pieces.lt d _ _ ht ht) hf hg w hw
  rw [mul_left_comm] at h
  convert h using 1
  funext x y
  refine sum_congr rfl fun i hi => ?_
  apply congrArg (fun z : ℂ => w i * (F i x y * z))
  refine sum_congr rfl fun j hj => ?_
  simp [Pieces.idx_lt hi hj]

theorem Rows.mono (hf : Rows E P I F B δ) (hB : B ≤ C) (hd : δ ≤ ε) (he : 0 ≤ ε) :
    Rows E P I F C ε := fun w hw => (hf w hw).mono hB hd he

theorem Rows.nonneg (hf : Rows E P I F B δ) : 0 ≤ B :=
  (hf (fun _ => 0) (by simp)).nonneg

theorem weighted {d m : ℕ} {a : ℝ} {f : ℝ → ℝ} {z : ℕ → ℤ → ℤ → ℝ}
    (hd : I.card < 2^d)
    (hg : Rows E P I (fun i x y => (z i x y : ℂ)) C ε)
    (he : 0 ≤ ε) (hb : Budget (d*C) f a m)
    (hf : Rows E P I F B δ) (ht : 0 ≤ δ) :
    Rows E P I (fun i x y => F i x y * (f (before I (fun j => z j x y) i) : ℂ))
      (B*a) (δ + m*ε) := by
  have hc := hg.nonneg
  induction hb generalizing F B δ with
  | const c =>
    intro w hw
    have h := (hf w hw).smul (c:ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, mul_comm |c|] at h
    simp only [Nat.cast_zero, zero_mul, add_zero]
    convert h using 1
    funext x y
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  | var =>
    simp only [Nat.cast_one, one_mul, id_eq, before, Complex.ofReal_sum,
      apply_ite Complex.ofReal, Complex.ofReal_zero]
    exact prefix_rows hd hf hg
  | @mono f b c m n _ h mn ih =>
    exact (ih hf ht).mono (mul_le_mul_of_nonneg_left h hf.nonneg) (by gcongr) (by positivity)
  | @mul f g b c m n _ _ i j =>
    have h := j (i hf ht) (by positivity)
    simp only [Complex.ofReal_mul, ← mul_assoc, Nat.cast_add, add_mul, ← add_assoc]
    exact h
  | @add f g b c m n _ _ i j =>
    intro w hw
    have h₁ := ((i hf ht) w hw).mono le_rfl (show δ + m*ε ≤ δ + (↑(max m n):ℝ)*ε by
      gcongr; exact le_max_left _ _) (by positivity)
    have h₂ := ((j hf ht) w hw).mono le_rfl (show δ + n*ε ≤ δ + (↑(max m n):ℝ)*ε by
      gcongr; exact le_max_right _ _) (by positivity)
    simp only [Complex.ofReal_add, mul_add, sum_add_distrib]
    exact h₁.add h₂

end Sine
