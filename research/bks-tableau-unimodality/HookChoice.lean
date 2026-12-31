import HookFree
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Simultaneous avoidance

For every ideal generated from the current finite pool, keep the
new form away from each associated prime that can be avoided.
-/

namespace HookAudit.Forms

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℚ R]

def Avoids (pool : Finset R) (W : Submodule ℚ R) (x : R) :=
  ∀ l : List R, (∀ y ∈ l, y ∈ pool) →
    ∀ Q ∈ associatedPrimes R (R ⧸ Ideal.ofList l), x ∈ Q → ∀ y ∈ W, y ∈ Q

theorem choose (pool : Finset R) (W : Submodule ℚ R) :
    ∃ x ∈ W, Avoids pool W x := by
  classical
  let A := ⋃ s ∈ (↑pool.powerset : Set (Finset R)),
    associatedPrimes R (R ⧸ Ideal.span (s : Set R))
  have finiteA : A.Finite :=
    pool.powerset.finite_toSet.biUnion (fun s _ => associatedPrimes.finite _ _)
  let B := {Q ∈ A | ¬ ∀ y ∈ W, y ∈ Q}
  have : B.Finite := finiteA.subset (fun _ h => h.1)
  let := this.fintype
  let U (Q : B) : Submodule ℚ W := (Q.val.restrictScalars ℚ).comap W.subtype
  have proper (Q : B) : U Q ≠ ⊤ := by
    intro e
    apply Q.property.2
    intro y hy
    have mem : (⟨y,hy⟩ : W) ∈ U Q := by rw [e]; exact Submodule.mem_top
    exact mem
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U proper
  refine ⟨x,x.property,?_⟩
  intro l hl Q hQ h
  have qa : Q ∈ A := by
    simp only [A,Set.mem_iUnion,exists_prop,Finset.mem_coe]
    exact ⟨l.toFinset,Finset.mem_powerset.mpr (fun y hy => hl y (List.mem_toFinset.mp hy)),
      by
        have eq : (↑l.toFinset : Set R) = {y | y ∈ l} := by ext; simp
        rw [eq]
        exact hQ⟩
  by_contra no
  exact hx ⟨Q,qa,no⟩ h

theorem near_of_visible {pool : Finset R} {W : Submodule ℚ R} {x : R} {P : Ideal R}
    [P.IsPrime] (hx : Avoids pool W x) (h : ¬ ∀ y ∈ W, y ∈ P)
    (l : List R) (hl : ∀ y ∈ l, y ∈ pool) : Near P (Ideal.ofList l) x := by
  by_contra bad
  obtain ⟨Q,hQ,le,m⟩ := local_obstruction bad
  exact h fun y hy => le (hx l hl Q hQ m y hy)

end HookAudit.Forms
