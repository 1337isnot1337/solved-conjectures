import Mathlib

namespace Prove2MeSimmonsWeissHausdorff

noncomputable def convergent (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((List.range n).map a).foldr (fun k z => 1/((k : ℝ)+z)) 0

def digitSet (N : ℕ) : Set ℝ :=
  {x | ∃ a : ℕ → ℕ, (∀ i, 1 ≤ a i ∧ a i ≤ N) ∧
    Filter.Tendsto (convergent a) Filter.atTop (nhds x)}

def badlyApproximable : Set ℝ :=
  {x | ∃ ε : ℝ, 0 < ε ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
    ε ≤ (q : ℝ)^2 * |x-(p : ℝ)/(q : ℝ)|}

def ProjectivelyRational (a b c d : ℝ) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ ∃ p q r s : ℚ,
    a=t*(p : ℝ) ∧ b=t*(q : ℝ) ∧ c=t*(r : ℝ) ∧ d=t*(s : ℝ)

end Prove2MeSimmonsWeissHausdorff
