import Conjectures.PackingBoundedCodegree

/-! Count pairs of neighbors inside a fixed neighborhood, then include the diagonal. -/

namespace PackingBoundedCodegree
open Finset
open scoped Classical
noncomputable section

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj]
  {t : ℕ}

private theorem local_pairs (h : TripleCodegreeLE F t) (x : V) :
    ∑ y ∈ F.neighborFinset x, ((F.neighborFinset x ∩ F.neighborFinset y).card).choose 2 ≤
    t*(F.neighborFinset x).card.choose 2 := by
  let X := F.neighborFinset x
  have eq (y : V) : ((F.neighborFinset x ∩ F.neighborFinset y).card).choose 2 =
      ∑ p ∈ X.powersetCard 2, if ∀ z ∈ p, F.Adj y z then 1 else 0 := by
    rw [← card_powersetCard,← card_filter]
    congr 1
    ext p
    simp only [X,mem_powersetCard,mem_filter,subset_iff,mem_inter,mem_neighborFinset]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨⟨fun z hz => (a hz).1,b⟩,fun z hz => (a hz).2⟩
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨fun z hz => ⟨a hz,c z hz⟩,b⟩
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _p ∈ X.powersetCard 2, t := by
      refine sum_le_sum fun p hp => ?_
      rw [← card_filter]
      obtain ⟨sub,pc⟩ := mem_powersetCard.mp hp
      obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp pc
      have xa : F.Adj x a := (F.mem_neighborFinset _ _).mp (sub (by simp))
      have xb : F.Adj x b := (F.mem_neighborFinset _ _).mp (sub (by simp))
      apply le_trans _ (h x a b xa.ne xb.ne ab)
      apply card_le_card
      intro y hy
      obtain ⟨yx,both⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨yx,(F.mem_neighborFinset _ _).mpr (both a (by simp)).symm⟩,
        (F.mem_neighborFinset _ _).mpr (both b (by simp)).symm⟩
    _ = _ := by rw [sum_const,smul_eq_mul,card_powersetCard,mul_comm]

theorem overlap_squares (h : TripleCodegreeLE F t) (x : V) :
    ∑ y ∈ F.neighborFinset x, (F.neighborFinset x ∩ F.neighborFinset y).card^2 ≤
    (t+1)*(F.neighborFinset x).card^2 := by
  let X := F.neighborFinset x
  calc
    _ ≤ ∑ y ∈ X, (((X ∩ F.neighborFinset y).card).choose 2 * 2 + X.card) := by
      apply sum_le_sum
      intro y _
      have le : (X ∩ F.neighborFinset y).card ≤ X.card := card_le_card inter_subset_left
      change (X ∩ F.neighborFinset y).card^2 ≤ _
      rw [choose_two_mul_two]
      have fac (a : ℕ) : a^2 = a*(a-1) + a := by
        cases a with
        | zero => norm_num
        | succ n => rw [Nat.succ_sub_one]; ring
      rw [fac]
      exact Nat.add_le_add_left le _
    _ ≤ t*X.card.choose 2*2 + X.card*X.card := by
      rw [sum_add_distrib,← sum_mul,sum_const,smul_eq_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right 2 (local_pairs h x)) _
    _ ≤ (t+1)*X.card^2 := by nlinarith only [Nat.mul_le_mul_left t (choose_two_mul_two_le X.card)]

end
end PackingBoundedCodegree
