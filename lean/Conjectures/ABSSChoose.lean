import Conjectures.ABSSMatrix
import Conjectures.ABSSFlowFractional

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace State
variable {S : State G} {m K : ℝ}

theorem choose_matrix
    (h : ∀ A, Block (S.part false A) (S.part true A) (curry S.w) m K) :
    ∃ P, Matrix S m P := by
  have single (A : V) :
      let X := S.part false A
      let I := S.part true A
      ∃ P : V → V → ℝ,
        (∀ x i, x ∉ X ∨ i ∉ I → P x i = 0) ∧ (∀ x i, 0 ≤ P x i) ∧
        (∀ x ∈ X, ∀ i ∈ I, m*P x i ≤ 16*S.w (x,i)) ∧
        (∀ x ∈ X, ∑ i ∈ I, P x i = 1) ∧ (∀ i ∈ I, ∑ x ∈ X, P x i = 1) := by
    dsimp only
    have b := h A
    by_cases he : (S.part false A).Nonempty
    · obtain ⟨P,off,pos,cap,row,col⟩ := fractional (w := curry S.w) b.size
        (card_pos.mpr he) (fun x hx i hi => (b.entry x hx i hi).1) b.row b.col b.excess
      exact ⟨P,off,pos,fun x hx i hi => (mul_le_mul_of_nonneg_right (b.enough he)
        (pos x i)).trans (cap x hx i hi),row,col⟩
    · have eq := not_nonempty_iff_eq_empty.mp he
      have eq' : S.part true A = ∅ := card_eq_zero.mp (b.size.symm.trans (by simp [eq]))
      exact ⟨fun _ _ => 0,by simp [eq,eq']⟩
  dsimp only at single
  choose P off pos cap row col using single
  refine ⟨fun x => P (G.g x) x,fun x i => pos _ x i,?_,?_,?_,?_⟩
  · intro x i n
    have mem : x ∈ S.part false (G.g x) ∧ i ∈ S.part true (G.g x) := by
      by_contra bad
      exact n (off _ _ _ (not_and_or.mp bad))
    exact ⟨(G.mem_pool.mp mem.1).1,(G.mem_pool.mp mem.2).1,(G.mem_pool.mp mem.2).2.symm⟩
  · intro x i a
    exact cap _ x (G.mem_pool.mpr ⟨a.1,rfl⟩) i (G.mem_pool.mpr ⟨a.2.1,a.2.2.symm⟩)
  · intro x hx
    rw [← row (G.g x) x (G.mem_pool.mpr ⟨hx,rfl⟩)]
    exact (sum_subset (subset_univ _) fun i _ hi => off _ _ _ (.inr hi)).symm
  · intro i hi
    have eq (x : V) : P (G.g x) x i = P (G.g i) x i := by
      by_cases e : G.g x = G.g i
      · rw [e]
      rw [off _ _ _ (.inr (fun t => e (G.mem_pool.mp t).2.symm)),
        off _ _ _ (.inl (fun t => e (G.mem_pool.mp t).2))]
    simp_rw [eq]
    rw [← col (G.g i) i (G.mem_pool.mpr ⟨hi,rfl⟩)]
    exact (sum_subset (subset_univ _) fun x _ hx => off _ _ _ (.inl hx)).symm

end State

end
end ABSS
