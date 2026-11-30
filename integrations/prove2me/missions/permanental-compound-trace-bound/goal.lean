import Definitions.Def_Prove2MeCompoundTrace

open Prove2MeCompoundTrace

open scoped BigOperators

theorem Prove2MeCompoundTrace.compound_trace_bounds {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (t : ℕ) (ht : 0 < t) :
    let r := (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty
      (fun k => spectralRadius (compound A k.val))
    let traces := ∑ k : Fin (n+1), Matrix.trace (compound A k.val ^ t)
    (n.factorial : ℝ) / (n : ℝ)^n * r^t ≤ traces ∧ traces ≤ (2 : ℝ)^n * r^t := by sorry
