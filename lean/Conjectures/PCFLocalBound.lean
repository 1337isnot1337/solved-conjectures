import Conjectures.PCFLocalGraph

/-! A radius-r test depends on at most Q^(6r+2) tests. This bound
includes the original test when its coordinate set is nonempty. -/

namespace PCF
open Finset

variable {V C : Type} [DecidableEq V] {N : V → Finset V}
  {A : V → Finset C} {B T : Finset (Finset V)} {Q L M : ℕ} {K ξ : ℝ}

theorem Data.near_card (h : Data N A T B Q L M K ξ) (hq : 2 ≤ Q) (S : Finset V) :
    (near N B S).card ≤ S.card * Q^3 := by
  have hs (x : V) : ((incidence B x).biUnion id).card ≤ Q^2 := by
    rw [sq]
    refine (card_biUnion_le_card_mul _ _ Q ?_).trans
      (Nat.mul_le_mul_right Q ((h.small_inc x).trans h.count))
    exact fun D hD => (h.small D (mem_filter.mp hD).1).trans h.size
  refine (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le_card_mul S N Q (fun i _ => h.degree i)) _))
    (card_biUnion_le_card_mul _ _ (Q^2) (fun i _ => hs i))).trans ?_)
  have hp : 1 + Q + Q^2 ≤ Q^3 := by
    have h₂ : 1 + Q ≤ Q^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (Q^2) hq]
  exact le_trans (by ring_nf; exact le_rfl) (Nat.mul_le_mul_left S.card hp)

theorem Data.reach_card (h : Data N A T B Q L M K ξ) (hq : 2 ≤ Q) (r : ℕ) (S : Finset V) :
    (reach N B r S).card ≤ S.card * Q^(3*r) := by
  induction r with
  | zero => simp [reach]
  | succ r ih =>
    rw [reach,Nat.mul_succ,pow_add,← mul_assoc]
    exact (h.near_card hq _).trans (Nat.mul_le_mul_right _ ih)

theorem Data.dependency_card (h : Data N A T B Q L M K ξ) (hq : 2 ≤ Q) (r : ℕ) (S : T) :
    (dependencies N B T r S).card ≤ Q^(6*r+2) := by
  let X := reach N B r (reach N B r S)
  have hc : (dependencies N B T r S).card ≤ (X.biUnion (incidence T)).card := by
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ e => Subtype.ext e)
    exact fun _ hu => dependency_incidence h.simple B T r S hu
  calc
    _ ≤ X.card * Q := hc.trans (card_biUnion_le_card_mul X _ Q (fun x _ => h.test_inc x))
    _ ≤ (S.val.card * Q^(3*r) * Q^(3*r)) * Q := Nat.mul_le_mul_right Q
      ((h.reach_card hq r _).trans (Nat.mul_le_mul_right _ (h.reach_card hq r _)))
    _ ≤ Q * Q^(3*r) * Q^(3*r) * Q := by
      have hs := (h.tests S.val S.property).2
      gcongr
    _ = Q^(6*r+2) := by
      rw [← pow_succ',← pow_add,← pow_succ]
      congr 1
      omega

end PCF
