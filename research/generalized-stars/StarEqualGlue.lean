import StarEqualPeel

/-!
# Reassembling extremal families at degree eleven

Disjoint complete six-sets contribute fifteen four-sets each and leave
the same residue modulo six. Below six points equality forces the
complete family of four-sets.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {B E F H : Finset (Finset A)} {V W : Finset A}

/-- Adjoining disjoint complete six-sets preserves the rounded count. -/
theorem glue_count (blocks : ∀ C ∈ B, C ⊆ V ∧ C.card = 6)
    (apart : (B : Set (Finset A)).Pairwise Disjoint)
    (left : W = V \ B.biUnion id) (u : Uniform F 4) (inside : ∀ T ∈ F, T ⊆ W)
    (eq : F.card = rounded W.card 6 4) :
    (B.biUnion (powersetCard 4) ∪ F).card = rounded V.card 6 4 := by
  have sub : B.biUnion id ⊆ V :=
    biUnion_subset_iff_forall_subset.mpr fun C hc => (blocks C hc).1
  have vertices : W.card + B.card * 6 = V.card := by
    have dis : (B : Set (Finset A)).PairwiseDisjoint id := apart
    have count := card_sdiff_add_card_eq_card sub
    rw [← left, card_biUnion dis] at count
    simp only [id_eq] at count
    rwa [sum_const_nat (fun C hc => (blocks C hc).2)] at count
  have separate : (B : Set (Finset A)).PairwiseDisjoint (powersetCard 4) := by
    intro C hc D hd ne
    refine disjoint_left.mpr ?_
    intro T tc td
    obtain ⟨inc, four⟩ := mem_powersetCard.mp tc
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
    exact disjoint_left.mp (apart hc hd ne) (inc hx) ((mem_powersetCard.mp td).1 hx)
  have dis : Disjoint (B.biUnion (powersetCard 4)) F := by
    refine disjoint_left.mpr ?_
    intro T ht mem
    obtain ⟨C, hc, tc⟩ := mem_biUnion.mp ht
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by rw [u T mem]; decide)
    have xw := inside T mem hx
    rw [left] at xw
    exact (mem_sdiff.mp xw).2 (mem_biUnion.mpr ⟨C, hc, (mem_powersetCard.mp tc).1 hx⟩)
  have count (C) (hc : C ∈ B) : (powersetCard 4 C).card = Nat.choose 6 4 := by
    rw [card_powersetCard, (blocks C hc).2]
  rw [card_union_of_disjoint dis, card_biUnion separate, sum_const_nat count, eq, ← vertices]
  unfold rounded
  rw [Nat.add_mul_div_right _ _ (by decide), Nat.add_mul_mod_self_right, Nat.add_mul]
  ac_rfl

/-- With fewer than six vertices the target is the number of all four-sets. -/
theorem small_remainder (s : Setup E H V) (small : V.card < 6)
    (eq : E.card = rounded V.card 6 4) : E = powersetCard 4 V := by
  apply eq_of_subset_of_card_le
  · exact fun T ht => mem_powersetCard.mpr ⟨s.inside T ht, s.uniform T ht⟩
  rw [card_powersetCard, eq, rounded, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small,
    Nat.zero_mul, Nat.zero_add]

end Stars.Eleven
