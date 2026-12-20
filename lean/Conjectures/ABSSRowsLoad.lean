import Conjectures.ABSSRowsInternal
import Conjectures.ABSSFlowPairs

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {c r t : ℝ} {P Q : Perm V → Prop}

/-- A property enforced by local permutation tests of width c, with
combined probability charge at most r at any position or image. -/
def Priced (c r : ℝ) (P : Perm V → Prop) :=
  ∃ (I : Type) (T : Finset I) (S : I → Finset V) (B : I → Finset (Perm V)),
    Local T S B ∧ (∀ i ∈ T, (S i).Nonempty ∧ vol (S i) ≤ c) ∧
    (∀ x, (∑ i ∈ T, if x ∈ S i then vol (B i) else 0) ≤ r * Fintype.card (Perm V)) ∧
    (∀ x, (∑ i ∈ T, vol ((B i).filter fun σ : Perm V => x ∈ (S i).image σ)) ≤
      r * Fintype.card (Perm V)) ∧
    ∀ σ, (∀ i ∈ T, σ ∉ B i) → P σ

theorem Priced.possible (h : Priced c r P) (hr : 0 ≤ r) (fee : 8*c*r ≤ 1) : ∃ σ, P σ := by
  obtain ⟨I,T,S,B,l,size,row,col,out⟩ := h
  have small (i) (m : i ∈ T) :
      8 * vol (S i) * (r * Fintype.card (Perm V)) ≤ Fintype.card (Perm V) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (size i m).2 (by norm_num : (0:ℝ) ≤ 8)) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right fee (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Perm V)))]
  obtain ⟨σ,m⟩ := permutation_lll T S B l (fun i a => (size _ a).1) row col small
  exact ⟨σ,out _ m⟩

theorem Priced.combine (h : Priced c r P) (q : Priced c t Q) :
    Priced c (r+t) (fun σ => P σ ∧ Q σ) := by
  obtain ⟨I,T,S,B,l,size,row,col,out⟩ := h
  obtain ⟨J,U,A,D,L,sz,rw',cl,done⟩ := q
  refine ⟨I ⊕ J,T.disjSum U,Sum.elim S A,Sum.elim B D,?_,?_,?_,?_,?_⟩
  · rintro (i|j) m
    · exact l i (inl_mem_disjSum.mp m)
    exact L j (inr_mem_disjSum.mp m)
  · rintro (i|j) m
    · exact size i (inl_mem_disjSum.mp m)
    exact sz j (inr_mem_disjSum.mp m)
  · intro x
    rw [sum_disjSum,add_mul]
    exact add_le_add (row x) (rw' x)
  · intro x
    rw [sum_disjSum,add_mul]
    exact add_le_add (col x) (cl x)
  exact fun σ h => ⟨out _ (fun i m => h _ (inl_mem_disjSum.mpr m)),
    done _ (fun j m => h _ (inr_mem_disjSum.mpr m))⟩

theorem Priced.of_total {I : Type} (T : Finset I) (S : I → Finset V)
    (B : I → Finset (Perm V)) (l : Local T S B)
    (size : ∀ i ∈ T, (S i).Nonempty ∧ vol (S i) ≤ c)
    (small : ∑ i ∈ T, vol (B i) ≤ r * Fintype.card (Perm V))
    (out : ∀ σ, (∀ i ∈ T, σ ∉ B i) → P σ) : Priced c r P := by
  refine ⟨I,T,S,B,l,size,?_,?_,out⟩
  · intro x
    refine (sum_le_sum ?_).trans small
    intro i _
    split
    · exact le_rfl
    exact vol_nonneg _
  exact fun _ => (sum_le_sum fun _ _ => vol_mono (filter_subset _ _)).trans small
end
end ABSS.Rows
