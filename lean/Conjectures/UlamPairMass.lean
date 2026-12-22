import Conjectures.UlamPairSource

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

variable [Fintype V]

/-- Count triples according to two vertices inside the small set. -/
theorem contact (tr : Triple A) (T : Finset V) :
    (A.filter fun e => 2 ≤ (e ∩ T).card).card ≤
      T.card^3 + ∑ e ∈ powersetCard 2 T, (options A T e).card := by
  let P (e : Finset V) := (options A T e).image fun x => insert x e
  have sub : (A.filter fun e => 2 ≤ (e ∩ T).card) ⊆
      powersetCard 3 T ∪ (powersetCard 2 T).biUnion P := by
    intro e he
    obtain ⟨i,l⟩ := mem_filter.mp he
    by_cases inside : e ⊆ T
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨inside,tr e i⟩)
    obtain ⟨p,hp,c⟩ := exists_subset_card_eq l
    have a : p ⊆ e := hp.trans inter_subset_left
    have b : p ⊆ T := hp.trans inter_subset_right
    have one : (e \ p).card = 1 := by rw [card_sdiff_of_subset a,tr e i,c]
    obtain ⟨x,hx⟩ := card_eq_one.mp one
    have eq : insert x p = e := by
      simpa only [hx,singleton_union] using sdiff_union_of_subset a
    have fresh : x ∉ T := fun h => inside (eq ▸ insert_subset h b)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_powersetCard.mpr ⟨b,c⟩,
      mem_image.mpr ⟨x,option_iff.mpr ⟨fresh,eq.symm ▸ i⟩,eq⟩⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))))
  rw [card_powersetCard]
  exact Nat.choose_le_pow _ _

theorem mass (tr : Triple A) (T : Finset V) (h : ℕ)
    (many : m ≤ 2*(A.filter fun e => 2 ≤ (e ∩ T).card).card) :
    ∃ Q, Rich A Q T h ∧
      m ≤ 2*(T.card^3 + T.card^2*h + Q.card*Fintype.card V) := by
  let P := powersetCard 2 T
  let f (e) := (options A T e).card
  let Q := P.filter fun e => h ≤ f e
  refine ⟨Q,?_,many.trans (Nat.mul_le_mul_left _ ((contact tr T).trans ?_))⟩
  · intro e he
    obtain ⟨i,l⟩ := mem_filter.mp he
    exact ⟨(mem_powersetCard.mp i).2,(mem_powersetCard.mp i).1,l⟩
  rw [add_assoc]
  refine Nat.add_le_add_left ?_ _
  calc
    _ ≤ ∑ e ∈ P, (h + (if h ≤ f e then 1 else 0) * Fintype.card V) := by
      refine sum_le_sum fun e _ => ?_
      change f e ≤ _
      split
      · exact le_trans (card_le_univ _) (by simp)
      · omega
    _ = P.card*h + Q.card*Fintype.card V := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_mul]
      simp only [Q,card_filter]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right h
      (by unfold P; rw [card_powersetCard]; exact Nat.choose_le_pow _ _)) _

end Pairs

end
end Ulam
