import GrekosSegmentInsert
import GrekosSegmentStart

/-!
# Ending a segment

A terminal segment pays for the fraction of active options at its pivot.
When the pivot occurs in a representation, cancelling it restores all
options in that fiber. Two common reflections then cost a factor of four.
-/

namespace GrekosScalar
open GrekosGroupOrders GrekosOrderGrowth.Uniform Finset
open Pointwise

variable {m n P Q : ℕ} {H Λ : Type*} [AddCommGroup H] [DecidableEq H]
    [Fintype Λ] [DecidableEq Λ] {A T : Set H} {pool : Finset H}
    {x : Fin m → Fin n → H} {v : Λ → H} {i : Fin m} {z : H}

/-- Each ordinary row is counted exactly n times across all fibers,
including the unused old pivot entry of the indexing row. -/
private theorem collect_rows (hn : 0 < n) (i : Fin m) (S : Finset (Row Λ m n))
    (den : Fintype.card (Row Λ m n) ≤ P*S.card) (good : Row Λ m n → Prop)
    (many : ∀ t ∈ S, ∃ U : Finset (Fin n), n ≤ Q * U.card ∧
      ∀ b ∈ U, good (swapIn t i b)) :
    ∃ V : Finset (Row Λ m n), Fintype.card (Row Λ m n) ≤ P*Q*V.card ∧
      ∀ t ∈ V, good t := by
  classical
  let V := univ.filter good
  let count (t : Row Λ m n) := (univ.filter fun b => swapIn t i b ∈ V).card
  have each (t) (ht : t ∈ S) : n ≤ Q * count t := by
    obtain ⟨U, size, valid⟩ := many t ht
    refine size.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    exact fun b hb => mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, valid b hb⟩⟩
  have total : S.card ≤ Q*V.card := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = ∑ _ ∈ S, n := by simp
      _ ≤ ∑ t ∈ S, Q*count t := sum_le_sum each
      _ ≤ ∑ t, Q*count t := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by rw [← mul_sum, show ∑ t, count t = V.card*n from segment_swap_count i V,
        mul_assoc]
  exact ⟨V, (den.trans (Nat.mul_le_mul_left _ total)).trans_eq (mul_assoc ..).symm,
    fun _ h => (mem_filter.mp h).2⟩

/-- Replacing a cancelled mark by any option restores an m-term sum.
Both reflections use one shared shift each, independently of the rows. -/
theorem segment_release (hm : 2 ≤ m) (hyp : Hyp T A m pool) (large : 4*m ≤ pool.card)
    (hn : 0 < n) (mem : ∀ j b, x j b ∈ pool) (sep : Separated x)
    (S : Finset (Row Λ m n)) (den : Fintype.card (Row Λ m n) ≤ P*S.card)
    (present : ∀ t ∈ S, ∃ b, rowValue x v z t i b - x i b ∈ Sums A (m-1)) :
    Filled A pool x v (4*P) := by
  let f (t : Row Λ m n) := z + total x t.2 - v t.1
  have all (t) (ht : t ∈ S) : ∃ U : Finset (Fin n), n ≤ 1 * U.card ∧
      ∀ b ∈ U, f (swapIn t i b) ∈ Sums A m := by
    obtain ⟨a, short⟩ := present t ht
    refine ⟨univ, by simp, ?_⟩
    intro b _
    have eq : f (swapIn t i b) = (rowValue x v z t i a - x i a) + x i b := by
      change rowValue x v z t i b = _
      rw [sub_add_eq_add_sub, row_exchange, add_sub_cancel_right]
    have succ : (m-1) • A + A = m • A := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
    rw [eq, ← nsmul_eq_sums, ← succ]
    exact Set.mem_add.mpr ⟨rowValue x v z t i a - x i a, by rwa [nsmul_eq_sums],
      x i b, (hyp.bad _ (mem i b)).1, rfl⟩
  obtain ⟨V, size, valid⟩ := collect_rows hn i S den (fun t => f t ∈ Sums A m) all
  have large' : 2*m ≤ pool.card := by omega
  obtain ⟨a, W, _, bound, first⟩ := reflect hm hyp large' V f valid
  obtain ⟨b, Y, _, bound', second⟩ :=
    reflect hm hyp large' W (fun t => a - f t) (fun t ht => (first t ht).1)
  refine ⟨b - a + z, Y, ?_, ?_⟩
  · have small : V.card ≤ 4*Y.card := by omega
    exact (size.trans (Nat.mul_le_mul_left _ small)).trans_eq (by ring)
  intro t ht
  refine ⟨fun j k eq => (sep j _ k _ eq).1, ?_⟩
  dsimp only
  rw [show b - a + z + total x t.2 - v t.1 = b - (a - f t) by unfold f; abel]
  exact second t ht

omit [DecidableEq H] in
/-- If no insertion remains, count active rows by multiplying the
two denominators for fibers and options. -/
theorem segment_finish (hn : 0 < n) (sep : Separated x) (act : Segment A pool x v i P Q) :
    Filled A pool x v (P*Q) := by
  obtain ⟨z, S, size, many⟩ := act
  let good (t : Row Λ m n) := z + total x t.2 - v t.1 ∈ Sums A m ∧
    z + total x t.2 - v t.1 ∉ Sums (↑pool : Set H) m
  obtain ⟨V, bound, active⟩ := collect_rows (Q := Q) hn i S size good many
  exact ⟨z, V, bound, fun t ht => ⟨fun j k eq => (sep j _ k _ eq).1, active t ht⟩⟩

end GrekosScalar
