import Conjectures.UlamManyHigh
import Conjectures.UlamCodegree

/-! Losing the pairs of small codegree costs at most one threshold per candidate pair. There are at most the square of the support size many candidates. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}
open Duo
variable {V : Type} [DecidableEq V] [Fintype V] {Q R : System V} {T e : Finset V}
  {q : ℕ} {f g : Fin q × Fin 2 ↪ V} {D : Fin q → Finset V} {i : Fin q} {v : V}


omit [Fintype V] in
theorem abundant (tr : Triple Q) (nn : 0 ≤ z) :
    (Q.card:ℝ) ≤ (Q.filter (largePair Q z)).card +
      ((supp Q).card:ℝ)^2 * z := by
  let U := powersetCard 2 (supp Q)
  let L := U.filter fun u => (codegree Q u:ℝ) < z
  let D := fun u => Q.filter fun e => u ⊆ e
  have sub : Q ⊆ Q.filter (largePair Q z) ∪ L.biUnion D := by
    intro e he
    by_cases h : largePair Q z e
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
    obtain ⟨u,ue,hu⟩ := exists_subset_card_eq (show 2 ≤ e.card by rw [tr _ he]; decide)
    have sm : (codegree Q u:ℝ) < z := lt_of_not_ge (fun a => h ⟨u,ue,hu,a⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨ue.trans (cover he),hu⟩,sm⟩,mem_filter.mpr ⟨he,ue⟩⟩)
  have size : L.card ≤ (supp Q).card^2 :=
    (card_filter_le _ _).trans (by unfold U; rw [card_powersetCard]; exact Nat.choose_le_pow _ _)
  have cnt : Q.card ≤ (Q.filter (largePair Q z)).card + ∑ u ∈ L, codegree Q u :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have cap := sum_le_sum (s:=L) (fun u hu => (show (codegree Q u:ℝ) < z from
    (mem_filter.mp hu).2).le)
  rw [sum_const,nsmul_eq_mul] at cap
  refine ((Nat.cast_le (α:=ℝ)).mpr cnt).trans ?_
  rw [Nat.cast_add,Nat.cast_sum]
  exact add_le_add le_rfl (cap.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast size) nn))

theorem supply_pairs (tr : Triple Q) (hV : 0 < Fintype.card V)
    (many : m ≤ 8*(Q.filter (largePair Q z)).card) (room : 16*q*Fintype.card V^2 ≤ m) :
    ∃ P : System V, Matching P ∧ q ≤ P.card ∧
      ∀ u ∈ P, u.card = 2 ∧ z ≤ (codegree Q u:ℝ) := by
  let L := (powersetCard 2 (univ : Finset V)).filter fun u => z ≤ (codegree Q u:ℝ)
  let D := fun u => Q.filter fun e => u ⊆ e
  have sub : Q.filter (largePair Q z) ⊆ L.biUnion D := by
    intro e he
    obtain ⟨eq,u,ue,hu,d⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hu⟩,d⟩,
      mem_filter.mpr ⟨eq,ue⟩⟩
  have pair : Duo.Pairs L := fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  have cap : (Q.filter (largePair Q z)).card ≤ L.card*Fintype.card V := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    have upper (u) (hu : u ∈ L) : (D u).card ≤ Fintype.card V := by
      change codegree Q u ≤ _
      rw [tr.codegree_eq (pair u hu)]
      exact card_le_univ _
    simpa only [sum_const,smul_eq_mul] using sum_le_sum upper
  obtain ⟨P,ps,dis,maximal⟩ := maximum_matching L
  refine ⟨P,dis,?_,fun u hu => ⟨pair _ (ps hu),(mem_filter.mp (ps hu)).2⟩⟩
  have ub := pair.size pair.cap ps dis maximal
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 16*Fintype.card V^2 by positivity)
  linarith only [room,many,cap,Nat.mul_le_mul_right (Fintype.card V) ub]

end
end Ulam.Many
