import Mathlib

namespace Prove2MeSparseNormal

open Filter
open scoped Classical

noncomputable section

def digit (b : ℕ) (x : ℝ) (i : ℕ) : ℕ :=
  ⌊(b : ℝ) * Int.fract ((b : ℝ)^i * x)⌋₊

def gauss (x : ℝ) : ℝ := Int.fract x⁻¹

def partialQuotient (x : ℝ) (i : ℕ) : ℕ :=
  ⌊(gauss^[i] (Int.fract x))⁻¹⌋₊

def Occurs {k : ℕ} (x : ℝ) (w : Fin k → ℕ) (i : ℕ) : Prop :=
  ∀ j, partialQuotient x (i+j.val) = w j

def endpoint {k : ℕ} (w : Fin k → ℕ) (t : ℝ) : ℝ :=
  (List.ofFn w).foldr (fun a y => ((a : ℝ) + y)⁻¹) t

def NormalCF (x : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ w : Fin k → ℕ, (∀ j, 0 < w j) →
    Tendsto (fun n : ℕ => (((Finset.range n).filter fun i => Occurs x w i).card : ℝ) / n)
      atTop (nhds (|Real.log (1 + endpoint w 1) - Real.log (1 + endpoint w 0)| / Real.log 2))

def complexity (b : ℕ) (x : ℝ) (k : ℕ) : ℕ :=
  (Set.range fun i : ℕ => fun j : Fin k => digit b x (i+j.val)).ncard

end

end Prove2MeSparseNormal
