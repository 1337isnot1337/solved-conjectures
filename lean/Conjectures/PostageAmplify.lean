import Conjectures.PostageCompose

namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

omit [Fintype T]

def blank (h : ℕ) (T : Type) : Code h T Unit where
  mark _ _ := 0
  q := 1
  good := univ
  pos := by simp
  size := by simp
  recover _ x y _ _ _ := Subsingleton.elim x y

omit [DecidableEq T] in
theorem blank_dense (h : ℕ) (T : Type) (Q : ℕ) : (blank h T).Dense Q := by
  simp [Code.Dense,blank]

def Possible (h : ℕ) (s : Finset (Finset T)) :=
  ∀ Q, ∃ (X : Type) (_ : Fintype X) (A : Code h T X), A.Dense Q ∧ Save s A

theorem Possible.iterate (hp : Possible h s) (n Q : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (A : Code h T X) (L : Finset (Words s X)),
      A.Dense Q ∧ Represents s A L ∧ 4^n*L.card ≤ 3^n*Fintype.card (Words s X) := by
  induction n generalizing Q with
  | zero => exact ⟨Unit,_,blank h T,univ,blank_dense _ _ _,trivial _ _,by simp⟩
  | succ n ih =>
    obtain ⟨X,fx,A,L,hA,hl,hu⟩ := ih (3*Q+2)
    obtain ⟨Y,fy,B,hB,K,hk,hv⟩ := hp (3*Q+2)
    refine ⟨X×Y,_,A.tensor B,pairs L K,Code.dense _ _ hA hB,hl.pair hk,?_⟩
    rw [pairs_size,tensor_size,pow_succ,pow_succ,mul_mul_mul_comm,
      mul_mul_mul_comm (3^n)]
    exact Nat.mul_le_mul hu hv

theorem Possible.shrink (hp : Possible h s) (Q R : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (A : Code h T X), A.Dense Q ∧ Shrink s A R := by
  obtain ⟨X,fx,A,L,hA,hl,hu⟩ := hp.iterate (3*R) Q
  refine ⟨X,fx,A,hA,L,hl,?_⟩
  let n := 3*R
  have hc : R*3^n ≤ 4^n := by
    have he := power_cost n
    dsimp only [n] at he ⊢
    nlinarith [Nat.zero_le (3^(3*R))]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < 3) n)
  rw [← mul_assoc,mul_comm (3^n) R]
  exact (Nat.mul_le_mul_right _ hc).trans hu

theorem combine (H : Finset (Finset (Finset T))) (hp : ∀ s ∈ H, Possible h s)
    (Q R : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (A : Code h T X),
      A.Dense Q ∧ ∀ s ∈ H, Shrink s A R := by
  induction H using Finset.induction_on generalizing Q with
  | empty => exact ⟨Unit,_,blank h T,blank_dense _ _ _,by simp⟩
  | @insert s H _ ih =>
    obtain ⟨X,fx,A,hA,ha⟩ := (hp s (mem_insert_self _ _)).shrink (3*Q+2) R
    obtain ⟨Y,fy,B,hB,hb⟩ := ih (fun t ht => hp _ (mem_insert_of_mem ht)) (3*Q+2)
    refine ⟨X×Y,_,A.tensor B,Code.dense _ _ hA hB,fun t ht => ?_⟩
    rcases mem_insert.mp ht with rfl|ht
    · exact ha.left B
    exact (hb t ht).right A

end
end Postage.Joint
