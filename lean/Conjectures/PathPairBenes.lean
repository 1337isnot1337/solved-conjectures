import Conjectures.PathPairStage

namespace PathPair
open Finset Function
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [Fintype I] {b d n : ℕ} {f : I → X} {g : I → Y}

theorem benes {q : Fin d → ℕ} (hd : 0 < d) (x y : I → Word q)
    (hx : Injective x) (hy : Injective y) :
    ∃ w : ℕ → I → Word q, w 0 = x ∧ w (2*d-1) = y ∧
      (∀ j < 2*d, Injective (w j)) ∧
      ∀ j < 2*d-1, ∀ i k, k.val ≠ min j (2*d-2-j) → w j i k = w (j+1) i k := by
  obtain ⟨u,v,r,s,h,g,t⟩ := sweep x y hx hy (Nat.sub_le d 1)
  let w (j : ℕ) := if j < d then u j else v (2*d-1-j)
  have left (j : ℕ) (hj : j < d) : w j = u j := ite_eq_left hj
  have right (j : ℕ) (hj : d ≤ j) : w j = v (2*d-1-j) := ite_eq_right (by omega)
  refine ⟨w,(left 0 hd).trans r,?_,?_,?_⟩
  · rw [right _ (by omega),Nat.sub_self,s]
  · intro j hj
    by_cases e : j < d
    · rw [left _ e]
      exact (h j (by omega)).1
    rw [right _ (by omega)]
    exact (h _ (by omega)).2
  · intro j hj i k hk
    by_cases e : j+1 < d
    · rw [left j (by omega),left _ e]
      exact (g j (by omega) i k (by omega)).1
    rw [right (j+1) (by omega)]
    by_cases e' : j < d
    · rw [left _ e',show 2*d-1-(j+1) = d-1 by omega,show j = d-1 by omega]
      exact t i k (by omega)
    rw [right _ (by omega),show 2*d-1-j = 2*d-1-(j+1)+1 by omega]
    exact (g (2*d-1-(j+1)) (by omega) i k (by omega)).2.symm
end
end PathPair
