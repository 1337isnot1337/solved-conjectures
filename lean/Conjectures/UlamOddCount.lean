import Conjectures.UlamOddCover
import Conjectures.UlamOddDensity

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

open Duo
variable [DecidableEq V] [Fintype V] {T U : Finset V}

/-- Count steps where an unrestricted choice is necessary. -/
theorem budget (S D : Finset ℕ) (n b : ℕ) :
    (∏ j ∈ S, if j ∈ D then n else b) =
      n^(S.filter (· ∈ D)).card * b^(S.card-(S.filter (· ∈ D)).card) := by
  rw [← prod_filter_mul_prod_filter_not S (· ∈ D)]
  have cnt := card_filter_add_card_filter_not (s := S) (p := (· ∈ D))
  congr 1
  · rw [← prod_const]
    exact prod_congr rfl fun _ hj => ite_eq_left (mem_filter.mp hj).2
  rw [show S.card-(S.filter (· ∈ D)).card = (S.filter (· ∉ D)).card by omega,← prod_const]
  exact prod_congr rfl fun _ hj => ite_eq_right (mem_filter.mp hj).2

theorem budget_mono {x y u v b : ℕ} (lt : b ≤ n) (le : x ≤ u) (same : x+y = u+v) :
    n^x * b^y ≤ n^u * b^v := by
  have eq : y = u-x+v := by omega
  rw [eq,pow_add,← mul_assoc]
  have a : n^x * b^(u-x) ≤ n^u := by
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lt _)).trans
      (by rw [← pow_add,Nat.add_sub_of_le le])
  exact Nat.mul_le_mul_right _ a

omit [DecidableEq V] in
theorem Uniform.capacity (a : Uniform r A) :
    A.card ≤ (Fintype.card V)^r := by
  have s : A ⊆ powersetCard r univ :=
    fun _ he => mem_powersetCard.mpr ⟨subset_univ _,a _ he⟩
  have t := card_le_card s
  rw [card_powersetCard,card_univ] at t
  exact t.trans (Nat.choose_le_pow _ _)

theorem few_sizes (a : Uniform (arity d) A) (few : (sizes A (arity d) h).card ≤ d) :
    A.card ≤ (Fintype.card V)^d * (arity d * (h-1))^(d+1) := by
  rcases le_total (arity d*(h-1)) (Fintype.card V) with small|big
  · have b := branches_aux a ∅ (by simp) h (le_refl _)
    rw [card_empty,Nat.Ico_zero_eq_range,budget,card_range,← around_card,around_empty] at b
    refine b.trans (budget_mono small ?_ ?_)
    · exact (card_le_card (show (range (arity d)).filter (· ∈ sizes A (arity d) h) ⊆
        sizes A (arity d) h from fun _ hx => (mem_filter.mp hx).2)).trans few
    have le := card_filter_le (range (arity d)) (· ∈ sizes A (arity d) h)
    rw [card_range] at le
    rw [Nat.add_sub_of_le le]
    unfold arity
    omega
  apply a.capacity.trans
  nth_rw 1 [show arity d = d+(d+1) by unfold arity; omega]
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _)

theorem product (a : Uniform r A) (b : Uniform r B) (eq : T.card = U.card)
    (no : ¬ Hit A B h) :
    codegree A T * codegree B U ≤ h * (Fintype.card V)^(r-T.card) := by
  have u := b.around U
  rw [← eq] at u
  obtain ⟨p,G,g,j,k⟩ := overlap (a.around T) u
  rw [around_card,around_card] at k
  have small : G.card ≤ h := le_of_not_gt fun l => no
    (restore eq ⟨G,g,p,j,by exact_mod_cast l.le⟩)
  exact k.trans (Nat.mul_le_mul small (Nat.choose_le_pow _ _))

end
end Ulam.Odd
