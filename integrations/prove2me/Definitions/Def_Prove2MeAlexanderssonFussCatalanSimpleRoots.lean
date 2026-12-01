import Mathlib

namespace Prove2MeAlexanderssonFussCatalanSimpleRoots

def IsDyck (m n : ℕ) (w : List Bool) : Prop :=
  w.count true=n ∧ w.count false=m*n ∧
  ∀ j : ℕ, j ≤ w.length → (w.take j).count false ≤ m*(w.take j).count true

def occurrences (pattern w : List Bool) : ℕ :=
  ((List.range (w.length+1-pattern.length)).filter
    (fun i => ((w.drop i).take pattern.length)=pattern)).length

noncomputable def enumerator (m n k : ℕ) : Polynomial ℝ := by
  classical
  exact ∑ a : Fin (n+m*n) → Bool,
    let w := List.ofFn a
    if IsDyck m n w ∧ occurrences [true,false] w=k then
      Polynomial.X^(occurrences [true,true,false] w) else 0

end Prove2MeAlexanderssonFussCatalanSimpleRoots
