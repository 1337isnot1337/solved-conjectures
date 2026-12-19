module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraTruncate.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraSegment

/-!
Section 4.2. At target n modulo Q, the first summand lies in [0,n] or
[n+1,Q) according as the ordinary sum is n or n+Q. Their lengths add to
Q. Each division by q loses or gains at most one copy.
-/

@[expose] public section

namespace Erdos66.Digit.Encoding

open Cut Remote Finset

variable {m : Fin 16 → ℕ} {p Q n : ℕ} [Fact p.Prime] (E : Encoding m p)

theorem outer_split (hn : n < Q) :
    E.outer_pairs Q n = sumPairs (E.D Q) (E.D Q) n ∪ sumPairs (E.D Q) (E.D Q) (n + Q) := by
  ext w
  rw [mem_outer_pairs, mem_union, mem_sum, mem_sum, ← and_or_left]
  apply and_congr_right
  intro h
  have hx := (E.mem_D.mp h.1).1
  have hy := (E.mem_D.mp h.2).1
  rw [mod_eq_two (by omega) hn, or_comm]

theorem outer_split_card (hn : n < Q) :
    (E.outer_pairs Q n).card =
      (sumPairs (E.D Q) (E.D Q) n).card + (sumPairs (E.D Q) (E.D Q) (n + Q)).card := by
  rw [E.outer_split hn, card_union_of_disjoint]
  rw [disjoint_left]
  intro w hx hy
  have hi := (mem_sum.mp hx).2
  have hj := (mem_sum.mp hy).2
  omega

theorem lengths (hn : n < Q) (q : ℕ) :
    ((n + 1 : ℕ) : ℝ) / q + ((Q - (n + 1) : ℕ) : ℝ) / q = (Q : ℝ) / q := by
  rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hn]

theorem outer_lower {L : ℝ} (hn : n < Q) (h0 : 0 ≤ L)
    (h : ∀ v < E.q, L ≤ ((E.outer_pairs E.q v).card : ℝ)) :
    ((Q : ℝ) / E.q - 2) * L ≤ ((E.outer_pairs Q n).card : ℝ) := by
  have h1 := E.segment_lower (left_segment hn) h0 (h _ (Nat.mod_lt _ E.q_pos))
  have h2 := E.segment_lower (right_segment hn) h0 (h _ (Nat.mod_lt _ E.q_pos))
  rw [E.outer_split_card hn, Nat.cast_add]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [← add_mul, ← lengths hn E.q]
  ring

theorem outer_bad (hn : n < Q) (T : Finset (ℕ × ℕ)) (hT : T ⊆ E.outer_pairs Q n)
    (bad : ℕ → Finset (ℕ × ℕ))
    (hm : ∀ x ∈ T, (x.1 % E.q, x.2 % E.q) ∈ bad ((x.1 + x.2) % E.q))
    {U : ℝ} (_h0 : 0 ≤ U) (h : ∀ v < E.q, ((bad v).card : ℝ) ≤ U) :
    (T.card : ℝ) ≤ ((Q : ℝ) / E.q + 2) * U := by
  let X := fun s ↦ T ∩ sumPairs (E.D Q) (E.D Q) s
  have hx (s a l : ℕ) (hs : Segment Q s a l) :
      ((X s).card : ℝ) ≤ ((l : ℝ) / E.q + 1) * U := by
    apply E.segment_upper hs (X s) (bad (s % E.q)) inter_subset_right _ (h _ (Nat.mod_lt _ E.q_pos))
    intro w hw
    obtain ⟨hwT, hwS⟩ := mem_inter.mp hw
    rw [← (mem_sum.mp hwS).2]
    exact hm w hwT
  have he : T ⊆ X n ∪ X (n + Q) := by
    intro w hw
    have hh := hT hw
    rw [E.outer_split hn, mem_union] at hh
    exact mem_union.mpr (hh.imp (fun ha ↦ mem_inter.mpr ⟨hw, ha⟩)
      (fun hb ↦ mem_inter.mpr ⟨hw, hb⟩))
  refine le_trans (Nat.cast_le.mpr ((card_le_card he).trans (card_union_le _ _))) ?_
  rw [Nat.cast_add]
  refine (add_le_add (hx _ _ _ (left_segment hn)) (hx _ _ _ (right_segment hn))).trans (le_of_eq ?_)
  rw [← add_mul, ← lengths hn E.q]
  ring

theorem outer_upper {U : ℝ} (hn : n < Q) (h0 : 0 ≤ U)
    (h : ∀ v < E.q, ((E.outer_pairs E.q v).card : ℝ) ≤ U) :
    ((E.outer_pairs Q n).card : ℝ) ≤ ((Q : ℝ) / E.q + 2) * U := by
  apply E.outer_bad hn _ (Subset.refl _) (E.outer_pairs E.q) _ h0 h
  intro w hw
  have hmem := (mem_outer_pairs.mp hw).1
  exact E.reduce_sum (Q := Q) (s := w.1 + w.2) (mem_sum.mpr ⟨hmem, rfl⟩)

end Erdos66.Digit.Encoding
