import StarTenDefs

/-!
# Four-cliques inside six vertices with missing triples

Each missing triple forbids three four-sets. When another missing triple
is included, at most one of its forbidden four-sets coincides with one
from each earlier triple.
-/

namespace Stars.Ten
open Finset

variable {A : Type*} [DecidableEq A] {C : Finset A} {M : Finset (Finset A)}

/-- The four-sets in C ruled out by a missing triple T. -/
private def forbidden (C T : Finset A) : Finset (Finset A) :=
  (powersetCard 4 C).filter (T ⊆ ·)

private theorem overlap {T U : Finset A} (st : T.card = 3) (su : U.card = 3) (ne : T ≠ U) :
    (forbidden C T ∩ forbidden C U).card ≤ 1 := by
  have large : 4 ≤ (T ∪ U).card := by
    have strict : T ⊂ T ∪ U := ⟨subset_union_left, fun sub =>
      ne (eq_of_subset_of_card_le (subset_union_right.trans sub) (by omega)).symm⟩
    have := card_lt_card strict
    omega
  have only (F) (hf : F ∈ forbidden C T ∩ forbidden C U) : T ∪ U = F := by
    obtain ⟨ht,hu⟩ := mem_inter.mp hf
    exact eq_of_subset_of_card_le (union_subset (mem_filter.mp ht).2 (mem_filter.mp hu).2)
      ((mem_powersetCard.mp (mem_filter.mp ht).1).2.trans_le large)
  exact card_le_one.mpr fun F hf G hg => (only F hf).symm.trans (only G hg)

private theorem forbidden_count (size : C.card = 6) (sub : M ⊆ powersetCard 3 C) :
    3*M.card ≤ (M.biUnion (forbidden C)).card + M.card.choose 2 := by
  induction M using Finset.induction_on with
  | empty => simp
  | @insert T M fresh ih =>
    obtain ⟨ht,inc⟩ := insert_subset_iff.mp sub
    obtain ⟨tc,st⟩ := mem_powersetCard.mp ht
    have three : (forbidden C T).card = 3 := by
      rw [forbidden, card_filter_powersetCard_subset T C 4 tc (by omega), size, st]
      decide
    have cover : forbidden C T ∩ M.biUnion (forbidden C) ⊆
        M.biUnion fun U => forbidden C T ∩ forbidden C U := by
      intro F hf
      obtain ⟨t,h⟩ := mem_inter.mp hf
      obtain ⟨U,hu,u⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨U,hu,mem_inter.mpr ⟨t,u⟩⟩
    have cap := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ 1 fun U hu =>
      overlap st (mem_powersetCard.mp (inc hu)).2 (fun e => fresh (e.symm ▸ hu)))
    have count := card_union_add_card_inter (forbidden C T) (M.biUnion (forbidden C))
    have prev := ih inc
    rw [card_insert_of_notMem fresh, biUnion_insert, Nat.choose_succ_succ,
      Nat.choose_one_right, show Nat.succ 1 = 2 by rfl]
    omega

variable [Fintype A] {E H : Finset (Finset A)}

/-- A six-set with h missing triples contains at most 15 − 3h + choose(h,2)
four-cliques. Add 3h on the left to avoid truncated subtraction. -/
theorem inside_bound (six : C.card = 6) (sub : E ⊆ cliques H 2 4) :
    (E.filter fun T => T ⊆ C).card + 3 * (missingInside H C 3).card ≤
      15 + (missingInside H C 3).card.choose 2 := by
  let I := E.filter fun T => T ⊆ C
  let M := missingInside H C 3
  let B := M.biUnion (forbidden C)
  have lower : 3 * M.card ≤ B.card + M.card.choose 2 :=
    forbidden_count six sdiff_subset
  have dis : Disjoint I B := by
    apply disjoint_left.mpr
    intro F hf hb
    obtain ⟨T,ht,h⟩ := mem_biUnion.mp hb
    have full := (mem_filter.mp (sub (mem_filter.mp hf).1)).2
    have size := (mem_powersetCard.mp (mem_sdiff.mp ht).1).2
    exact (mem_sdiff.mp ht).2 (full (mem_powersetCard.mpr ⟨(mem_filter.mp h).2,size⟩))
  have upper : I ∪ B ⊆ powersetCard 4 C := by
    apply union_subset
    · intro F hf
      obtain ⟨h,fc⟩ := mem_filter.mp hf
      exact mem_powersetCard.mpr ⟨fc, cliques_uniform _ _ _ _ (sub h)⟩
    intro F hf
    obtain ⟨T,_,h⟩ := mem_biUnion.mp hf
    exact (mem_filter.mp h).1
  have count := card_le_card upper
  rw [card_union_of_disjoint dis, card_powersetCard, six, show Nat.choose 6 4 = 15 by decide] at count
  change I.card + 3 * M.card ≤ 15 + M.card.choose 2
  omega

end Stars.Ten
