import Sine

/-! The three statements below mention only mathlib's definitions. -/
open Finset Real

example :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      c*(N:ℝ)^((2:ℝ)/3) *
        exp (-C*(sqrt (log (2*N)) * log (2+log (2*N))^((3:ℝ)/2))) ≤
        ⨅ A : {A : Finset ℕ // 0 ∉ A ∧ A.card = N},
          ⨆ t : ℝ, |∑ a ∈ A.val, sin (2*π*a*t)| :=
  Sine.theorem_I_1_1

example :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ A : Finset ℕ, 0 ∉ A → A.Nonempty →
        ∃ t ∈ Set.Icc (0:ℝ) 1,
          (∀ z : ℝ, |∑ a ∈ A, sin (2*π*a*z)| ≤ |∑ a ∈ A, sin (2*π*a*t)|) ∧
          c*(A.card:ℝ)^((2:ℝ)/3)*
            exp (-C*(sqrt (log (2*A.card)) * log (2+log (2*A.card)))) ≤
              |∑ a ∈ A, sin (2*π*a*t)| := Sine.exists_phase

example :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      ∀ A : Finset ℕ, 0 ∉ A → A.card = N →
        c*N*exp (-C*(sqrt (log (2*N)) * log (2+log (2*N))^((3:ℝ)/2))) ≤
          (⨆ t : ℝ, |∑ a ∈ A, sin (2*π*a*t)|) *
          sqrt ((⨆ u : Set.Ioi (0:ℝ),
            (A.filter (fun a : ℕ => u.val ≤ a ∧ (a:ℝ) ≤ 2*u.val)).card : ℕ) : ℝ) := by
  obtain ⟨c,C,hc,hC,h⟩ := Sine.theorem_I_1_2
  refine ⟨c,C,hc,hC,fun N hn A h₀ hA => ?_⟩
  rw [← Sine.dyadic_eq h₀ (card_pos.mp (hA.symm ▸ hn))]
  exact h N hn A h₀ hA

#print axioms Sine.Noise.fidelity
#print axioms Sine.Noise.energy
#print axioms Sine.ordered_approx
#print axioms Sine.ordered_test
#print axioms Sine.theorem_I_1_1
#print axioms Sine.theorem_I_1_2
#print axioms Sine.epsilon_bound
#print axioms Sine.minimax_sharp_loss
#print axioms Sine.tradeoff_sharp_loss
#print axioms Sine.exists_phase

open Lean Elab Command


set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut statements : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`Sine).isPrefixOf m do continue
    modules := modules + 1
    for name in data.constNames do
      count := count + 1
      let some decl := env.find? name | throwError "Missing {name} from {m}"
      if decl.isAxiom then throwError "Axiom in the project {name}"
      if decl.isTheorem then statements := statements + 1
      for ax in (← Lean.collectAxioms name) do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
  if modules == 0 || count == 0 then throwError "No Sine declarations found"
  logInfo m!"Checked {modules} modules and {count} declarations, including {statements} theorem declarations (generated declarations included)."
  logInfo m!"All axiom dependencies belong to {allowed}."
