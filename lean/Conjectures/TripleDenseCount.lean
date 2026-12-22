import Conjectures.PackingBoundedCodegree

open Finset

namespace PackingBoundedCodegree
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem le_two_add_choose_three (j : ℕ) : j ≤ 2 + j.choose 3 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.choose_succ_succ]
    change j+1 ≤ 2+(j.choose 2+j.choose 3)
    by_cases h : 2 ≤ j
    · have := Nat.choose_pos h
      omega
    omega

theorem triple_moment {t : ℕ} (F : SimpleGraph V) [DecidableRel F.Adj]
    (hc : TripleCodegreeLE F t) (C : Finset V) :
    ∑ v, ((C.filter (fun c => F.Adj v c)).card).choose 3 ≤ t * C.card.choose 3 := by
  have count (v : V) : ((C.filter (fun c => F.Adj v c)).card).choose 3 =
      ∑ p ∈ C.powersetCard 3, if (∀ c ∈ p, F.Adj v c) then 1 else 0 := by
    rw [← card_powersetCard, ← card_filter]
    congr 1
    ext p
    simp only [mem_powersetCard,mem_filter,subset_iff]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨⟨fun x hx => (h1 hx).1,h2⟩,fun x hx => (h1 hx).2⟩
    rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨fun x hx => ⟨h1 hx,h3 x hx⟩,h2⟩
  simp only [count]
  rw [sum_comm,← card_powersetCard,card_eq_sum_ones,mul_sum,mul_one]
  apply sum_le_sum
  intro p hp
  rw [← card_filter]
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp hp).2
  apply le_trans _ (hc x y z xy xz yz)
  apply card_le_card
  intro a ha
  have h := (mem_filter.mp ha).2
  rw [mem_inter,mem_inter]
  exact ⟨⟨(F.mem_neighborFinset _ _).mpr (h x (by simp)).symm,
    (F.mem_neighborFinset _ _).mpr (h y (by simp)).symm⟩,
    (F.mem_neighborFinset _ _).mpr (h z (by simp)).symm⟩

theorem triple_sum_degree {t : ℕ} (F : SimpleGraph V) [DecidableRel F.Adj]
    (hc : TripleCodegreeLE F t) (C : Finset V) :
    ∑ c ∈ C, F.degree c ≤ 2 * Fintype.card V + t * C.card.choose 3 := by
  let j (v : V) := (C.filter (fun c => F.Adj v c)).card
  have degrees : ∑ c ∈ C, F.degree c = ∑ v, j v := by
    simp only [j,← F.card_neighborFinset_eq_degree,card_filter,F.neighborFinset_eq_filter]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun c _ => by simp [F.adj_comm]
  rw [degrees]
  apply (sum_le_sum fun v _ => le_two_add_choose_three (j v)).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,mul_comm]
  exact Nat.add_le_add_left (triple_moment F hc C) _
end
end PackingBoundedCodegree
