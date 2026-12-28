import Mathlib

namespace Prove2MeTorusSpine

def Step {d : ℕ} (x y : Fin d → ℤ) : Prop :=
  ∃ i, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j, j ≠ i → y j = x j

def project {d : ℕ} (m : ℕ) (x : Fin d → ℤ) : Fin d → ZMod m :=
  fun i => (x i : ZMod m)

def Spine (m d : ℕ) (S : Finset (Fin d → ZMod m)) : Prop :=
  ∀ (l : ℕ) (p : ℕ → Fin d → ℤ), 3 ≤ l →
    (∀ i < l, Step (p i) (p (i+1))) →
    Function.Injective (fun i : Fin l => project m (p i.val)) →
    project m (p l) = project m (p 0) → p l ≠ p 0 →
    ∃ i < l, project m (p i) ∈ S

end Prove2MeTorusSpine
