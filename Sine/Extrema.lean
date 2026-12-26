import Sine.Dyadic

/-! Agreement with a phase on the torus and bands with real endpoints. -/
noncomputable section
namespace Sine
open Finset Real

lemma attained (A : Finset ℕ) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, maximum A = |signal A t| := by
  have hc : Continuous fun t => |signal A t| := by unfold signal; fun_prop
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    hc.continuousOn
  refine ⟨t,ht,le_antisymm (ciSup_le fun z => ?_) (signal_le A t)⟩
  have he : signal A z = signal A (Int.fract z) := by
    apply sum_congr rfl
    intro a _
    convert sin_add_int_mul_two_pi (2*π*a*Int.fract z) ((a:ℤ)*⌊z⌋) using 2
    rw [Int.fract]
    push_cast
    ring
  rw [he]
  exact hm (show Int.fract z ∈ Set.Icc (0:ℝ) 1 from
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

lemma dyadic_eq {A : Finset ℕ} (h0 : 0 ∉ A) (hA : A.Nonempty) :
    dyadic A = ⨆ u : Set.Ioi (0:ℝ),
      (A.filter (fun a : ℕ => u.val ≤ a ∧ (a:ℝ) ≤ 2*u.val)).card := by
  let d := fun u : Set.Ioi (0:ℝ) =>
    (A.filter (fun a : ℕ => u.val ≤ a ∧ (a:ℝ) ≤ 2*u.val)).card
  haveI : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1,by simp⟩⟩
  refine le_antisymm ?_ (ciSup_le fun u => band_le u.property)
  obtain ⟨a,ha,e⟩ := exists_mem_eq_sup A hA (fun i => (A.filter fun b => i ≤ b ∧ b ≤ 2*i).card)
  have ha' : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; exact h0 ha)
  unfold dyadic
  rw [e]
  have hd : BddAbove (Set.range d) := ⟨A.card,by
    rintro _ ⟨u,rfl⟩; exact card_filter_le _ _⟩
  refine le_trans ?_ (le_ciSup hd (⟨a,show (0:ℝ) < a by exact_mod_cast ha'⟩ : Set.Ioi (0:ℝ)))
  apply card_le_card
  intro b hb
  obtain ⟨hb,hle,hhi⟩ := mem_filter.mp hb
  apply mem_filter.mpr
  change b ∈ A ∧ (a:ℝ) ≤ b ∧ (b:ℝ) ≤ 2*a
  exact ⟨hb,by exact_mod_cast hle,by exact_mod_cast hhi⟩

end Sine
