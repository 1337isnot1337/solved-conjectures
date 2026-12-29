import Conjectures.CameronBiplaneExtremal.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Equality in the lower bound

Cameron's theorem: a family of blocks that satisfies (a) and (b) has as many blocks as points if and
only if it is a symmetric design, which for `lam = 2` is a biplane.
-/

namespace CameronBiplaneExtremal

open Finset

variable {α ι : Type*} [DecidableEq α] [Fintype α] [Fintype ι]

/-- A symmetric design with parameter `lam`: as many blocks as points, all blocks of the same size,
and every two different points in exactly `lam` blocks. A biplane is the case `lam = 2`. -/
structure IsSymmetricDesign (lam : ℕ) (B : ι → Finset α) : Prop where
  card_eq : Fintype.card ι = Fintype.card α
  uniform : ∃ k, ∀ i, (B i).card = k
  cover_eq : ∀ x y : α, x ≠ y → (univ.filter fun i => x ∈ B i ∧ y ∈ B i).card = lam

omit [Fintype α] in
/-- Counting pairs of a point `y ∈ S` and a block through `x` and `y`. -/
lemma count_through (B : ι → Finset α) (x : α) (S : Finset α) :
    ∑ y ∈ S, (univ.filter fun i => x ∈ B i ∧ y ∈ B i).card
      = ∑ i ∈ univ.filter fun i => x ∈ B i, (S ∩ B i).card := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S)
    (t := univ.filter fun i => x ∈ B i) (fun y i => y ∈ B i)
  simp only [bipartiteAbove, bipartiteBelow, filter_filter, filter_mem_eq_inter] at h
  exact h

variable [DecidableEq ι] {lam : ℕ} {B : ι → Finset α}

/-- If (a) and (b) hold and there are as many blocks as points, then the blocks form a symmetric
design. -/
theorem IsFamily.isSymmetricDesign (hlam : 2 ≤ lam) (h : IsFamily lam B)
    (hc : Fintype.card ι = Fintype.card α) : IsSymmetricDesign lam B := by
  have hoff : ((univ : Finset ι).offDiag).card = ((univ : Finset α).offDiag).card := by
    rw [offDiag_card, offDiag_card, card_univ, card_univ, hc]
  have hlow := card_nsmul_le_sum _ _ _ h.pair_le
  have hup := sum_le_card_nsmul _ _ _ h.block_le
  have hdc := double_count B
  rw [hoff] at hup
  have hcancel : ∀ c : ℕ, c * c - c = lam * lam - lam → c = lam := by
    intro c hcc
    rw [← Nat.mul_sub_one, ← Nat.mul_sub_one] at hcc
    rcases lt_trichotomy c lam with hl | hl | hl
    · exact absurd hcc (Nat.mul_lt_mul_of_lt_of_le hl (by omega) (by omega)).ne
    · exact hl
    · exact absurd hcc (Nat.mul_lt_mul_of_lt_of_le hl (by omega) (by omega)).ne'
  have hcov : ∀ x y : α, x ≠ y → (univ.filter fun i => x ∈ B i ∧ y ∈ B i).card = lam := by
    intro x y hxy
    have e := (sum_eq_sum_iff_of_le h.pair_le).1
      (by rw [sum_const]; exact le_antisymm hlow (hdc.trans_le hup)) (x, y)
      (mem_offDiag.2 ⟨mem_univ _, mem_univ _, hxy⟩)
    rw [offDiag_card] at e
    exact hcancel _ e.symm
  have hint : ∀ i j, i ≠ j → (B i ∩ B j).card = lam := by
    intro i j hij
    have e := (sum_eq_sum_iff_of_le h.block_le).1
      (by rw [sum_const, hoff]; exact le_antisymm hup (hlow.trans_eq hdc)) (i, j)
      (mem_offDiag.2 ⟨mem_univ _, mem_univ _, hij⟩)
    rw [offDiag_card] at e
    exact hcancel _ e
  -- the size of a block is the number of blocks through any point
  have hdeg : ∀ i x, (B i).card = (univ.filter fun j => x ∈ B j).card := by
    intro i x
    have e := count_through B x ((B i).erase x)
    rw [sum_congr rfl fun y hy => hcov x y (ne_of_mem_erase hy).symm, sum_const, smul_eq_mul] at e
    by_cases hx : x ∈ B i
    · have hi : i ∈ univ.filter fun j => x ∈ B j := mem_filter.2 ⟨mem_univ _, hx⟩
      rw [← add_sum_erase _ _ hi, inter_eq_left.2 (erase_subset _ _),
        sum_congr rfl (g := fun _ => lam - 1) fun j hj => by
          rw [erase_inter, card_erase_of_mem, hint i j (ne_of_mem_erase hj).symm]
          exact mem_inter.2 ⟨hx, (mem_filter.1 (mem_of_mem_erase hj)).2⟩,
        sum_const, smul_eq_mul, card_erase_of_mem hi, card_erase_of_mem hx] at e
      have h1 : 0 < (B i).card := card_pos.2 ⟨x, hx⟩
      have h2 : 0 < (univ.filter fun j => x ∈ B j).card := card_pos.2 ⟨i, hi⟩
      obtain ⟨l, rfl⟩ : ∃ l, lam = l + 1 := ⟨lam - 1, by omega⟩
      rw [Nat.mul_add_one, add_comm, Nat.add_left_cancel_iff, Nat.add_sub_cancel] at e
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < l) e
      omega
    · rw [erase_eq_of_notMem hx, sum_congr rfl (g := fun _ => lam) fun j hj =>
        hint i j fun h => hx (h ▸ (mem_filter.1 hj).2), sum_const, smul_eq_mul] at e
      exact Nat.eq_of_mul_eq_mul_right (by omega) e
  refine ⟨hc, ?_, hcov⟩
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x⟩⟩
  · exact ⟨0, fun i => by rw [card_eq_zero]; exact eq_empty_of_isEmpty _⟩
  · exact ⟨_, fun i => hdeg i x⟩

/-- Two blocks of a symmetric design meet in at most `lam` points. -/
theorem IsSymmetricDesign.isFamily (hlam : 0 < lam) (hα : 2 ≤ Fintype.card α)
    (h : IsSymmetricDesign lam B) : IsFamily lam B := by
  obtain ⟨hc, ⟨k, hk⟩, hcov⟩ := h
  refine ⟨?_, fun x y hxy => (hcov x y hxy).ge⟩
  -- every point is in `k` blocks
  have h1 : ∀ x : α, lam * (Fintype.card α - 1)
      = (univ.filter fun i => x ∈ B i).card * (k - 1) := by
    intro x
    have e := count_through B x (univ.erase x)
    rw [sum_congr rfl fun y hy => hcov x y (ne_of_mem_erase hy).symm, sum_const, smul_eq_mul,
      sum_congr rfl (g := fun _ => k - 1) fun i hi => by
        rw [erase_inter, univ_inter, card_erase_of_mem (mem_filter.1 hi).2, hk],
      sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, mul_comm] at e
    exact e
  have hpos : 0 < lam * (Fintype.card α - 1) := Nat.mul_pos hlam (by omega)
  obtain ⟨x₀⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have hk1 : 0 < k - 1 := Nat.pos_of_ne_zero fun h0 => by
    have := h1 x₀; rw [h0] at this; omega
  have h2 : ∀ x : α, (univ.filter fun i => x ∈ B i).card
      = (univ.filter fun i => x₀ ∈ B i).card := fun x =>
    Nat.eq_of_mul_eq_mul_right hk1 ((h1 x).symm.trans (h1 x₀))
  have h3 : ∀ x : α, (univ.filter fun i => x ∈ B i).card = k := by
    have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset α))
      (t := (univ : Finset ι)) (fun x i => x ∈ B i)
    simp only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter, univ_inter] at e
    rw [sum_congr rfl fun x _ => h2 x, sum_congr rfl fun i _ => hk i, sum_const, sum_const,
      card_univ, card_univ, hc, smul_eq_mul, smul_eq_mul] at e
    intro x
    rw [h2 x]; exact Nat.eq_of_mul_eq_mul_left (by omega) e
  have h4 : lam * (Fintype.card α - 1) = k * (k - 1) := by rw [h1 x₀, h3]
  -- the first two moments of the intersection sizes with a fixed block
  intro i j hij
  have m1 : ∑ l ∈ univ.erase i, (B i ∩ B l).card = k * (k - 1) := by
    have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B i)
      (t := (univ : Finset ι)) (fun x i => x ∈ B i)
    simp only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter] at e
    rw [sum_congr rfl fun x _ => h3 x, sum_const, hk, smul_eq_mul,
      ← add_sum_erase _ _ (mem_univ i), inter_self, hk] at e
    rw [Nat.mul_sub_one]; omega
  have m2 : ∑ l ∈ univ.erase i, (B i ∩ B l).card * (B i ∩ B l).card = k * (k - 1) * lam := by
    have e := sum_congr rfl fun x (_ : x ∈ B i) => count_through B x (B i)
    have e1 : ∀ x ∈ B i, ∑ y ∈ B i, (univ.filter fun l => x ∈ B l ∧ y ∈ B l).card
        = k + (k - 1) * lam := by
      intro x hx
      rw [← add_sum_erase _ _ hx, sum_congr rfl fun y hy => hcov x y (ne_of_mem_erase hy).symm,
        sum_const, card_erase_of_mem hx, hk, smul_eq_mul]
      simp only [and_self, h3]
    rw [sum_congr rfl e1, sum_const, hk, smul_eq_mul] at e
    have e2 : ∑ x ∈ B i, ∑ l ∈ univ.filter (fun l => x ∈ B l), (B i ∩ B l).card
        = ∑ l, (B i ∩ B l).card * (B i ∩ B l).card := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [← sum_filter, sum_const, filter_mem_eq_inter, smul_eq_mul]
    rw [e2, ← add_sum_erase _ _ (mem_univ i), inter_self, hk, Nat.mul_add] at e
    rw [Nat.mul_assoc]; omega
  have hz : ∑ l ∈ univ.erase i, (((B i ∩ B l).card : ℤ) - lam) ^ 2 = 0 := by
    have c1 : ∑ l ∈ univ.erase i, ((B i ∩ B l).card : ℤ) = lam * (Fintype.card α - 1 : ℕ) := by
      rw [← h4] at m1; exact_mod_cast m1
    have c2 : ∑ l ∈ univ.erase i, ((B i ∩ B l).card : ℤ) * (B i ∩ B l).card
        = lam * (Fintype.card α - 1 : ℕ) * lam := by
      rw [← h4] at m2; exact_mod_cast m2
    have c3 : ((univ.erase i).card : ℤ) = (Fintype.card α - 1 : ℕ) := by
      rw [card_erase_of_mem (mem_univ _), card_univ, hc]
    have e : ∀ l ∈ univ.erase i, (((B i ∩ B l).card : ℤ) - lam) ^ 2
        = ((B i ∩ B l).card : ℤ) * (B i ∩ B l).card - 2 * lam * (B i ∩ B l).card + lam ^ 2 :=
      fun l _ => by ring
    rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, c1, c2, sum_const,
      nsmul_eq_mul, c3]
    ring
  have h5 := (sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).1 hz j
    (mem_erase.2 ⟨hij.symm, mem_univ _⟩)
  have h6 : ((B i ∩ B j).card : ℤ) = lam := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 h5
    linarith
  exact (by exact_mod_cast h6 : (B i ∩ B j).card = lam).le

end CameronBiplaneExtremal
