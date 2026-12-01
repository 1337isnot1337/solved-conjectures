import Mathlib

namespace Prove2MeLopezPousoSeguraNodes

open Polynomial
open scoped BigOperators

noncomputable def legendre (n : ℕ) : Polynomial ℝ :=
  C (1/((2:ℝ)^n*(n.factorial : ℝ))) * (derivative^[n]) ((X^2-1)^n)

def Nodes {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, (legendre n).IsRoot (x i) ∧ x i ∈ Set.Ioo (-1:ℝ) 1

noncomputable def weight {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  2/((1-(x i)^2)*((legendre n).derivative.eval (x i))^2)

noncomputable def boundary {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  -1+∑ i : Fin n, if i.val<k then weight x i else 0

noncomputable def secondary {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (boundary x i.val+boundary x (i.val+1))/2

noncomputable def partialMoment {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  -2*∑ i : Fin n, if i.val<k then x i*weight x i else 0

end Prove2MeLopezPousoSeguraNodes
