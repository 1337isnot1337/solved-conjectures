import Mathlib

namespace Prove2MeTypeB

open Polynomial

noncomputable def typeA : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => typeA (n+1) + X * ∑ j : Fin n,
      C (Nat.choose (n+1) (j.val+2) : ℝ) *
        typeA (j.val+2) * typeA (n-j.val)
termination_by n => n
decreasing_by all_goals omega

noncomputable def typeB : ℕ → Polynomial ℝ
  | 0 => 1
  | n+1 => typeB n +
      X * (∑ j : Fin n, C (Nat.choose n (j.val+1) : ℝ) *
        typeB (j.val+1) * typeB (n-(j.val+1))) +
      X * (∑ j : Fin (n-1), C ((Nat.choose n (j.val+2) : ℝ) * 2^(j.val+2)) *
        typeA (j.val+2) * typeB (n+1-(j.val+2)))
termination_by n => n
decreasing_by all_goals omega

end Prove2MeTypeB
