import Sine.Potential
import Sine.Scales
import Sine.Decay
import Sine.Signal

noncomputable section
namespace Sine
open Finset

variable {a : ℕ} {v e : ℕ → ℝ} {I : Finset ℕ} {R : ℝ} {k : ℕ}

/-- Sum of the geometric majorant over any retained coarser indices. -/
lemma coarse_energy (hl : ∀ i, |v i| ≤ (a:ℝ)/2^i) (s : Finset ℕ) (i : ℕ) :
    before s (fun j => g (v j)) i ≤ 2*((a:ℝ)/2^i)^2 := by
  induction s using Finset.induction_on_min generalizing i with
  | empty => simp [before]; positivity
  | @insert j s h ih =>
    have hj : j ∉ s := fun z => lt_irrefl _ (h j z)
    unfold before at *
    rw [sum_insert hj]
    split
    next hij =>
      have ht : (∑ l ∈ s, if i < l then g (v l) else 0) =
          ∑ l ∈ s, if j < l then g (v l) else 0 := by
        refine sum_congr rfl fun l hl' => ?_
        rw [if_pos (hij.trans (h l hl')), if_pos (h l hl')]
      rw [ht]
      have hu : |v j|^2 ≤ ((a:ℝ)/2^j)^2 := pow_le_pow_left₀ (abs_nonneg _) (hl j) _
      rw [sq_abs] at hu
      have hp : (a:ℝ)/2^j ≤ ((a:ℝ)/2^i)/2 := by
        rw [div_div, ← pow_succ]
        gcongr <;> first | exact hij | omega | norm_num
      nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ (a:ℝ)/2^j) hp 2,
        ih j,hu,g_le (v j),sq_nonneg ((a:ℝ)/2^i)]
    next => simpa using ih i

lemma visible {i : ℕ} (hi : i ∈ I)
    (ha : a ≤ 2^i) (hr : 1/2^81 ≤ (a:ℝ)/2^i)
    (he : |v i - (a:ℝ)/2^i| ≤ e i)
    (hz : penalty I a e ≤ 1/10^90) :
    (a:ℝ)/2^i/2 ≤ v i := by
  have h : (a:ℝ)/2^i * (e i)^2 ≤ penalty I a e := by
    unfold penalty
    have hu := single_le_sum (s := I)
      (f := fun j => if a ≤ 2^j then (a:ℝ)/2^j*(e j)^2 else 0)
      (fun j _ => by split <;> positivity) hi
    simpa only [if_pos ha] using hu
  have h' := (mul_le_mul_of_nonneg_right hr (sq_nonneg (e i))).trans (h.trans hz)
  have hh : e i ≤ 1/2^82 := by nlinarith
  linarith [(abs_le.mp he).1]

lemma band_scale (ha : 0 < a) (j : ℕ) :
    a ≤ 2^(scale a+j) ∧ 1/(2:ℝ)^(j+1) ≤ (a:ℝ)/2^(scale a+j) ∧
    (a:ℝ)/2^(scale a+j) ≤ 1/2^j := by
  obtain ⟨h₁,h₂⟩ := scale_bounds a ha
  have h₁' : (a:ℝ) ≤ 2^scale a := by exact_mod_cast h₁
  have h₂' : (2:ℝ)^scale a < 2*a := by exact_mod_cast h₂
  refine ⟨h₁.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  rw [pow_add (2:ℝ) (scale a) j,pow_succ (2:ℝ) j]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h₂'.le (by positivity : (0:ℝ) ≤ 2^j)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h₁' (by positivity : (0:ℝ) ≤ 2^j)]

lemma pulse (ha : 0 < a) (hi : scale a + 80 ∈ I)
    (hl : ∀ i, |v i| ≤ (a:ℝ)/2^i)
    (he : ∀ i, a ≤ 2^i → |v i - (a:ℝ)/2^i| ≤ e i)
    (hz : penalty I a e ≤ 1/10^90) (hR : 1 ≤ R)
    (hk : (4:ℝ)^k ≤ 4*10^44*R) :
    let i := scale a + 80
    1/10^77 ≤ h (v i) * damp R k (before I (fun j => g (v j)) i) := by
  intro i
  obtain ⟨hp,hr,hu⟩ := band_scale ha 80
  have h1 : 1/(2:ℝ)^82 ≤ v i := by linarith [visible hi hp hr (he _ hp) hz,show i = scale a + 80 from rfl]
  have h2 : v i ≤ 1 := by
    refine (le_abs_self _).trans ((hl i).trans (hu.trans ?_))
    norm_num
  have hh := h_lower (by linarith : 0 ≤ v i) h2
  let s := before I (fun j => g (v j)) i
  have hs : s ≤ 2*(1/(2:ℝ)^80)^2 :=
    (coarse_energy hl I i).trans (by gcongr)
  have ht : (4:ℝ)^k * s ≤ R/2 := by
    have h := mul_le_mul hk hs (prior v I i).1 (by positivity)
    linarith
  have hd := damp_lower (by linarith : 0 < R) (prior v I i).1 (by change s ≤ _; linarith) ht
  have hw := (pow_le_pow_left₀ (by positivity : 0 ≤ 1/(2:ℝ)^82) h1 3)
  refine le_trans ?_ (mul_le_mul (le_trans (div_le_div_of_nonneg_right hw (by norm_num)) hh)
    hd (by norm_num) (by linarith))
  norm_num

end Sine
