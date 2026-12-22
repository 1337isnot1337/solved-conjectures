import Mathlib

namespace Prove2MeDrinfeldStabilization

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

noncomputable def additivePoly (q : ℕ) {s : ℕ} (u : Fin (s+1) → K) (x : K) : K :=
  ∑ i, u i * x ^ (q ^ i.val)

def supersingular (P : Polynomial F) {r : ℕ} (a : Fin (r+1) → K) : Prop :=
  a (Fin.last r) ≠ 0 ∧ ∃ c : K, c ≠ 0 ∧ ∀ x : K,
    (∑ i ∈ Finset.range (P.natDegree + 1),
      algebraMap F K (P.coeff i) * ((additivePoly (Fintype.card F) a)^[i]) x) =
      c * x ^ ((Fintype.card F) ^ (r * P.natDegree))

def homSpace (q s : ℕ) {r : ℕ} (a b : Fin (r+1) → K) : Set (Fin (s+1) → K) :=
  {u | ∀ x, additivePoly q u (additivePoly q a x) = additivePoly q b (additivePoly q u x)}

end Prove2MeDrinfeldStabilization
