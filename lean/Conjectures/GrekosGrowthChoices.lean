import Conjectures.GrekosGrowthRows
import Mathlib.Data.Fintype.Pi

/-! A choice picks one position in each labelled row. Indexing
places by a list of choices lets us work directly with congruences
modulo successive powers of the base. -/

namespace GrekosOrderGrowth.RowDevice
open Finset
noncomputable section

variable {I : Type} {a : Scheme I} {F : ℕ}

abbrev Choice (a : Scheme I) := (i : I) → Fin (a.len i)

def Permit (a : Scheme I) (F : ℕ) (L : List (Choice a))
    (i : I) (j : Fin (a.len i)) (q : ℕ) : Prop :=
  ∀ A u B, L = A ++ u :: B → u i ≠ j →
    ∃ z < F^A.length, q ≡ z [MOD F^A.length * F]

theorem small {x H z v : ℕ} (hx : x < H) (hz : z < v) : x + H*z < H*v := by
  have h := Nat.mul_le_mul_left H (Nat.succ_le_of_lt hz)
  rw [Nat.mul_succ] at h
  omega

theorem total {J : Type} {m : ℕ} {x y : J → ℕ} (s : Finset J)
    (eq : ∀ j, x j ≡ y j [MOD m]) :
    (∑ j ∈ s, x j) ≡ ∑ j ∈ s, y j [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]
  | insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (eq j).add ih

theorem extend {L : List (Choice a)} {i : I} {j : Fin (a.len i)} {q d : ℕ}
    (u : Choice a) (hd : d < F) (other : u i ≠ j → d = 0) (h : Permit a F L i j q) :
    Permit a F (u::L) i j (d + F*q) := by
  intro A v B e ne
  cases A with
  | nil =>
    have hv : u = v := (List.cons.inj e).1
    subst v
    refine ⟨0,by simp,?_⟩
    simp [other ne,Nat.ModEq]
  | cons w A =>
    have hv : L = A ++ v::B := (List.cons.inj e).2
    obtain ⟨z,hz,eq⟩ := h A v B hv ne
    refine ⟨d+F*z,?_,?_⟩
    · rw [List.length_cons,pow_succ']
      exact small hd hz
    rw [List.length_cons,pow_succ',mul_assoc]
    exact (eq.mul_left' F).add_left d

theorem distribute (hF : 0 < F) (L : List (Choice a)) (i : I) (hi : 0 < a.len i) (Q : ℕ) :
    ∃ q : Fin (a.len i) → ℕ, (∀ j, Permit a F L i j (q j)) ∧ ∑ j, q j = Q := by
  induction L generalizing Q with
  | nil =>
    refine ⟨fun j => if j = ⟨0,hi⟩ then Q else 0,?_,by simp⟩
    intro j A u B e
    simp at e
  | cons u L ih =>
    obtain ⟨q,hq,eq⟩ := ih (Q/F)
    refine ⟨fun j => (if u i = j then Q%F else 0) + F*q j,?_,?_⟩
    · intro j
      apply extend u _ (fun he => ite_eq_right he) (hq j)
      split
      · exact Nat.mod_lt _ hF
      exact hF
    rw [sum_add_distrib,← mul_sum,eq]
    simpa using Nat.mod_add_div Q F

theorem choices [Fintype I] (a : Scheme I) (hi : ∀ i, 0 < a.len i) :
    ∃ L : List (Choice a), 0 < L.length ∧ ∀ u, u ∈ L := by
  classical
  have h (u : Choice a) : u ∈ (univ : Finset (Choice a)).toList := by simp
  exact ⟨_,List.length_pos_of_mem (h fun i => ⟨0,hi i⟩),h⟩

end
end GrekosOrderGrowth.RowDevice
