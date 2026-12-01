import Mathlib

namespace Prove2MeJohnsonPfaffian

noncomputable def kernel {m : ℕ} (x : Fin (2*m) → ℝ) (f : ℝ → ℝ) :
    Matrix (Fin (2*m)) (Fin (2*m)) ℝ :=
  fun i j => if i < j then f (x j-x i) else if j < i then -f (x i-x j) else 0

noncomputable def pfaffian {m : ℕ} (A : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin (2*m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ i : Fin m, A (σ ⟨2*i.val, by omega⟩) (σ ⟨2*i.val+1, by omega⟩)) /
    ((2 : ℝ)^m * m.factorial)

end Prove2MeJohnsonPfaffian
