import StarElevenBase

/-!
# Two partitions of four points into pairs

After ordering each pair in the first partition, the second partition
either preserves the pairs, swaps them, or groups the two first points
and the two last points.
-/

namespace Stars.Eleven.Examples
open Finset

variable {A : Type*} [DecidableEq A] {P Q R S : Finset A}

private theorem other_pair (p : P.card = 2) (q : Q.card = 2) (size : (P ∪ Q).card = 4) :
    Q = (P ∪ Q) \ P := by
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · rw [union_sdiff_left]
    exact sdiff_subset
  rw [card_sdiff_of_subset subset_union_left, size, p, q]

private theorem cut_pair (p : P.card = 2) (q : Q.card = 2) (r : R.card = 2)
    (sub : R ⊆ P ∪ Q) (left : R ≠ P) (right : R ≠ Q) :
    ∃ a b, P = {a,b} ∧ P ∩ R = {a} ∧ P \ R = {b} := by
  have pos : 0 < (P ∩ R).card := by
    by_contra! bad
    have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero bad)
    apply right
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro x hx
    exact (mem_union.mp (sub hx)).resolve_left fun h =>
      disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr empty) h hx
  have small : (P ∩ R).card < 2 := by
    by_contra! bad
    have h : P ∩ R = P := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact left (eq_of_subset_of_card_le (inter_eq_left.mp h) (by omega)).symm
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (P ∩ R).card = 1 by omega)
  have sum := card_sdiff_add_card_inter P R
  obtain ⟨b, hb⟩ := card_eq_one.mp (show (P \ R).card = 1 by omega)
  refine ⟨a, b, ?_, ha, hb⟩
  conv_lhs => rw [← sdiff_union_inter P R, hb, ha, union_comm, singleton_union]

theorem pair_partitions (p : P.card = 2) (q : Q.card = 2) (r : R.card = 2) (s : S.card = 2)
    (size : (P ∪ Q).card = 4) (part : P ∪ Q = R ∪ S) :
    ∃ a b c d, P = {a,b} ∧ Q = {c,d} ∧
      ((R = P ∧ S = Q) ∨ (R = Q ∧ S = P) ∨ (R = {a,c} ∧ S = {b,d})) := by
  have last : S = (P ∪ Q) \ R := by
    rw [part]
    exact other_pair r s (by rwa [← part])
  obtain ⟨u, v, _, h⟩ := card_eq_two.mp p
  obtain ⟨w, t, _, k⟩ := card_eq_two.mp q
  by_cases first : R = P
  · exact ⟨_, _, _, _, h, k, Or.inl ⟨first, by rw [last, first, ← other_pair p q size]⟩⟩
  by_cases second : R = Q
  · refine ⟨_, _, _, _, h, k, Or.inr (Or.inl ⟨second, ?_⟩)⟩
    rw [last, second, union_comm]
    exact (other_pair q p (by rwa [union_comm])).symm
  have sub : R ⊆ P ∪ Q := by rw [part]; exact subset_union_left
  obtain ⟨a, b, hab, ha, hb⟩ := cut_pair p q r sub first second
  obtain ⟨c, d, hcd, hc, hd⟩ := cut_pair q p r (by rwa [union_comm]) second first
  refine ⟨a, b, c, d, hab, hcd, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
  · conv_lhs => rw [← inter_eq_right.mpr sub, union_inter_distrib_right, ha, hc, singleton_union]
  rw [last, union_sdiff_distrib, hb, hd, singleton_union]

end Stars.Eleven.Examples
