import Sine.Ordered

noncomputable section
namespace Sine
open Finset

def phi (R : ℝ) (k : ℕ) (I : Finset ℕ) (v : ℕ → ℝ) :=
  ∑ i ∈ I, h (v i) * damp R k (before I (fun j => g (v j)) i)

end Sine
