import Conjectures.CompoundTraceJoin

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}


open Function.Embedding

/-- A block for every possible pair of deleted subsets. -/
def allDegrees (E : I → I → ℝ) : Matrix (Finset I) (Finset I) ℝ :=
  transfer E (Function.Embedding.refl I) (Function.Embedding.refl I)

def Sized (E : I → I → ℝ) (A : J → J → ℝ) :=
  ∀ i j, A i j = 0 ∨ A i j = 1 ∨ ∃ k l, A i j = E k l

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem Sized.pos {A : J → J → ℝ} (ha : Sized E A) (he : Positive E) : Positive A := by
  intro i j
  rcases ha i j with h|h|⟨k,l,h⟩ <;> rw [h]
  · exact zero_le_one
  exact he _ _

omit [Fintype J] in
theorem joined_size {A : J → J → ℝ} (ha : Sized E A) (a : I ↪ J) :
    Sized E (connect a (Function.Embedding.refl I) A E) := by
  rintro (i|i) (j|j)
  · simpa [connect,wires,block] using ha i j
  · left
    simp [connect,wires,block]
  · by_cases h : j = a i
    · right;left
      simp [connect,wires,block,h]
    left
    simp [connect,wires,block]
    exact h
  exact .inr (.inr ⟨i,j,by simp [connect,wires,block]⟩)

theorem layers {t : ℕ} (ht : 0 < t) (E : I → I → ℝ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (A : J → J → ℝ) (u v : I ↪ J),
      Fintype.card J = t*Fintype.card I ∧ Sized E A ∧
        transfer A u v = allDegrees E ^ t := by
  induction t,ht using Nat.le_induction with
  | base =>
    exact ⟨I,inferInstance,inferInstance,E,Function.Embedding.refl I,Function.Embedding.refl I,(one_mul _).symm,
      fun i j => .inr (.inr ⟨i,j,rfl⟩), (pow_one (allDegrees E)).symm⟩
  | succ t ht ih =>
    obtain ⟨D,fD,dD,A,u,v,hD,hA,ha⟩ := ih
    refine ⟨D ⊕ I,inferInstance,inferInstance,connect v (Function.Embedding.refl I) A E,u.trans inl,
      (Function.Embedding.refl I).trans inr,?_,joined_size hA v,?_⟩
    · rw [Fintype.card_sum,hD,Nat.succ_mul]
    rw [multiply,ha,pow_succ]
    rfl

end
end CompoundTrace
