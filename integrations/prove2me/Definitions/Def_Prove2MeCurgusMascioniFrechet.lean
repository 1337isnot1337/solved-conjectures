import Mathlib

namespace Prove2MeCurgusMascioniFrechet

open Polynomial
open scoped BigOperators

noncomputable def differential {n : ℕ} (a : Fin (n+1) → ℂ)
    (f : Polynomial ℂ) : Polynomial ℂ :=
  ∑ j, C (a j) * (derivative^[j.val]) f

noncomputable def bottleneck (f g : Polynomial ℂ) : ℝ :=
  sInf {r : ℝ | ∃ u v : Fin f.natDegree → ℂ,
    (List.ofFn u : Multiset ℂ)=f.roots ∧
    (List.ofFn v : Multiset ℂ)=g.roots ∧
    r=sSup (Set.range fun i => ‖u i-v i‖)}

noncomputable def maxShift (T : Polynomial ℂ → Polynomial ℂ) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ f : Polynomial ℂ,
    0 < f.natDegree ∧ f.natDegree ≤ n ∧ r=bottleneck f (T f)}

noncomputable def diameter (f : Polynomial ℂ) : ℝ :=
  sSup {d : ℝ | ∃ u ∈ f.roots, ∃ v ∈ f.roots, d=‖u-v‖}

end Prove2MeCurgusMascioniFrechet
