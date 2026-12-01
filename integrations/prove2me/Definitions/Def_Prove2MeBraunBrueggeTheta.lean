import Mathlib

namespace Prove2MeBraunBrueggeTheta

open scoped BigOperators

noncomputable def edgeVector {V : Type*} (u v : V) : V → ℝ := by
  classical
  exact Pi.single u 1 - Pi.single v 1

noncomputable def polytope {V : Type*} (G : SimpleGraph V) : Set (V → ℝ) :=
  convexHull ℝ {z | ∃ u v, G.Adj u v ∧ z = edgeVector u v}

def IsFacet {V : Type*} (G : SimpleGraph V) (F : Set (V → ℝ)) : Prop :=
  IsExposed ℝ (polytope G) F ∧ F.Nonempty ∧ F ≠ polytope G ∧
    ∀ S : Set (V → ℝ), IsExposed ℝ (polytope G) S →
      S ≠ polytope G → F ⊆ S → F = S

noncomputable def facetCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {F // IsFacet G F}

abbrev ThetaVertex (length : Fin 3 → ℕ) := Bool ⊕ (Σ p : Fin 3, Fin (length p-1))

def thetaPosition {length : Fin 3 → ℕ} (p : Fin 3) (i : Fin (length p+1)) :
    ThetaVertex length :=
  if h₀ : i.val=0 then .inl false else
    if h₁ : i.val=length p then .inl true else .inr ⟨p, ⟨i.val-1, by
      have hi := i.isLt
      omega⟩⟩

def thetaGraph (length : Fin 3 → ℕ) : SimpleGraph (ThetaVertex length) where
  Adj u v := u ≠ v ∧ ∃ (p : Fin 3) (i : Fin (length p)),
    (thetaPosition p i.castSucc = u ∧ thetaPosition p i.succ = v) ∨
    (thetaPosition p i.castSucc = v ∧ thetaPosition p i.succ = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨p, i, h⟩ := h.2
    exact ⟨p, i, h.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def optimalLengths (n : ℕ) : Fin 3 → ℕ :=
  if n%2=0 then
    let k := n/2
    if k%2=0 then ![1,k,k] else ![1,k-1,k+1]
  else
    let k := (n+1)/2
    if k%2=0 then ![2,k-1,k-1] else ![2,k-2,k]

end Prove2MeBraunBrueggeTheta
