import Conjectures.UlamOddDefs
import Conjectures.UlamLogTail

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

/-- All edges with a prescribed common kernel. -/
def family (r : ℕ) (P U : Finset (Fin n)) : System (Fin n) :=
  (U.powersetCard r).filter fun e => P ⊆ e

theorem family_count {P U : Finset (Fin n)} (sub : P ⊆ U) (c : P.card = h) (q : ℕ) :
    (family (h+q) P U).card = (U.card-h).choose q := by
  rw [family,card_filter_powersetCard_subset _ _ _ sub (by omega),c,Nat.add_sub_cancel_left]

theorem family_small {P U : Finset (Fin n)} (c : P.card = h) (q : ℕ) :
    (family (h+q) P U).card ≤ U.card^q := by
  by_cases hv : P ⊆ U
  · rw [family_count hv c]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have e : family (h+q) P U = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro e he
    obtain ⟨g,b⟩ := mem_filter.mp he
    exact hv (b.trans (mem_powersetCard.mp g).1)
  simp [e]

theorem link_tail {P : Finset (Fin n)} (c : P.card = h) (hs : s ≤ n) (hu : 0 < u)
    (ht : 0 < (n-h).choose q) (hm : 2*m ≤ (n-h).choose q)
    (space : (n:ℝ)^s < exp (u*z)) (mean : 3*(s:ℝ)^q*(2*m/((n-h).choose q:ℝ))*exp z ≤ u) :
    ∃ A : System (Fin n), Uniform (h+q) A ∧ A.card = m ∧ (∀ e ∈ A, P ⊆ e) ∧
      ∀ U : Finset (Fin n), U.card ≤ s → ∀ B ⊆ A, (∀ e ∈ B, e ⊆ U) → B.card ≤ u := by
  let T := family (h+q) P univ
  let J := (univ : Finset (Fin n)).powersetCard s
  have size : T.card = (n-h).choose q := by
    unfold T
    rw [family_count (subset_univ _) c,card_univ,Fintype.card_fin]
  have small (U) (hU : U ∈ J) : family (h+q) P U ⊆ T ∧ (family (h+q) P U).card ≤ s^q := by
    refine ⟨?_,(family_small c q).trans_eq (congrArg (·^q) (mem_powersetCard.mp hU).2)⟩
    intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp a).2⟩,b⟩
  have sp : (J.card:ℝ) < exp (u*z) := by
    refine lt_of_le_of_lt ?_ space
    unfold J
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow n s
  obtain ⟨A,sub,w,g⟩ := Ulam.Examples.sparse_sets T J (family (h+q) P) hu
    (by rwa [size]) (by rwa [size]) small sp (by simpa only [size,Nat.cast_pow] using mean)
  have tr : Uniform (h+q) A := fun e he => (mem_powersetCard.mp (mem_filter.mp (sub he)).1).2
  refine ⟨A,tr,w,fun e he => (mem_filter.mp (sub he)).2,?_⟩
  intro U hU B hB l
  obtain ⟨W,a,b,e⟩ := exists_subsuperset_card_eq (subset_univ U) hU (by
    rw [card_univ,Fintype.card_fin]
    exact hs)
  refine g W (mem_powersetCard.mpr ⟨b,e⟩) B hB ?_
  intro e he
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(l e he).trans a,tr _ (hB he)⟩,
    (mem_filter.mp (sub (hB he))).2⟩

end
end Ulam.Odd.Construction
