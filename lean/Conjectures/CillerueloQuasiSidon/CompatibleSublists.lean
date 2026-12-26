import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Compatible sublists (positions.md, "A position for the retired coordinates")

At a consolidation of the bottom positions, old triples of options and new progression options
must be chosen so that every old-new pair decodes. positions.md chooses a multiplier for which at
least half of the pairs are compatible, and then extracts sublists with all cross pairs
compatible.

* `exists_biclique`: a bipartite graph between `S` and `T` with at least `|S||T|/2` edges and
  `|S| ≥ 8k`, `|T| ≥ 3k·8^k` contains a complete bipartite subgraph with `k` vertices on each
  side. The proof is the one of positions.md: at least a third of the vertices of `T` have
  degree at least `|S|/4`, and counting `k`-subsets of `S` inside neighbourhoods gives one with
  at least `|T| 8^{-k}/3 ≥ k` common neighbours.
* `exists_compatible_sublists`: if the numbers of incompatible pairs, summed over a nonempty
  finite set of multipliers, are at most half of all pairs times the number of multipliers, then
  some multiplier has sublists of size `k` with every cross pair compatible.
-/

open Finset

namespace CillerueloQuasiSidon

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma choose_mul_pow_ge {s d k : ℕ} (hs : 8 * k ≤ s) (hd : s ≤ 4 * d) :
    s.choose k ≤ 8 ^ k * d.choose k := by
  have hk : 2 * k ≤ d := by omega
  have h1 : s.descFactorial k ≤ s ^ k := Nat.descFactorial_le_pow s k
  have h2 : (d + 1 - k) ^ k ≤ d.descFactorial k := Nat.pow_sub_le_descFactorial d k
  have h3 : s ^ k ≤ (8 * (d + 1 - k)) ^ k := Nat.pow_le_pow_left (by omega) k
  rw [mul_pow] at h3
  have h4 : k.factorial * s.choose k ≤ k.factorial * (8 ^ k * d.choose k) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm,
      ← Nat.descFactorial_eq_factorial_mul_choose]
    calc s.descFactorial k ≤ 8 ^ k * (d + 1 - k) ^ k := h1.trans h3
      _ ≤ 8 ^ k * d.descFactorial k := Nat.mul_le_mul_left _ h2
  exact Nat.le_of_mul_le_mul_left h4 (Nat.factorial_pos k)

/-- **A complete bipartite subgraph in a half-dense bipartite graph** (positions.md). -/
theorem exists_biclique (S : Finset α) (T : Finset β) (E : α → β → Prop) [∀ x y, Decidable (E x y)]
    (k : ℕ) (hS : 8 * k ≤ S.card) (hT : 3 * k * 8 ^ k ≤ T.card)
    (hE : S.card * T.card ≤ 2 * ((S ×ˢ T).filter fun p => E p.1 p.2).card) :
    ∃ S' ⊆ S, ∃ T' ⊆ T, S'.card = k ∧ T'.card = k ∧ ∀ x ∈ S', ∀ y ∈ T', E x y := by
  set s := S.card
  set t := T.card
  let N : β → Finset α := fun y => S.filter fun x => E x y
  have hNS : ∀ y, N y ⊆ S := fun y => Finset.filter_subset _ _
  -- the number of edges is the sum of the degrees
  have hedges : ((S ×ˢ T).filter fun p => E p.1 p.2).card = ∑ y ∈ T, (N y).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    exact Finset.sum_congr rfl fun y _ => (Finset.card_filter _ _).symm
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = T.filter fun y => s ≤ 4 * (N y).card := ⟨_, rfl⟩
  -- a third of `T` has large degree
  have hT3 : t ≤ 3 * T₀.card := by
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · have : k = 0 := by omega
      subst this
      have : T₀ = T := hT₀ ▸ Finset.filter_true_of_mem fun y _ => by omega
      rw [this]; omega
    have hsum : 4 * ∑ y ∈ T, (N y).card ≤ 4 * T₀.card * s + (t - T₀.card) * s := by
      rw [← Finset.sum_filter_add_sum_filter_not T (fun y => s ≤ 4 * (N y).card), mul_add, ← hT₀]
      have a1 : ∑ y ∈ T₀, (N y).card ≤ T₀.card * s := by
        rw [← smul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun y _ => card_le_card (hNS y)
      have a2 : 4 * ∑ y ∈ T.filter (fun y => ¬ s ≤ 4 * (N y).card), (N y).card ≤
          (T.filter (fun y => ¬ s ≤ 4 * (N y).card)).card * s := by
        rw [Finset.mul_sum, ← smul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun y hy => by
          have := (Finset.mem_filter.1 hy).2; omega
      have a3 : (T.filter (fun y => ¬ s ≤ 4 * (N y).card)).card = t - T₀.card := by
        rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hT₀]
      rw [a3] at a2
      nlinarith
    have hle : T₀.card ≤ t := hT₀ ▸ card_le_card (Finset.filter_subset _ _)
    rw [← hedges] at hsum
    have h2 : 2 * s * t ≤ 4 * T₀.card * s + (t - T₀.card) * s := by nlinarith
    have h3 : (t - T₀.card) * s + T₀.card * s = t * s := by
      rw [← add_mul, Nat.sub_add_cancel hle]
    have : s * t ≤ s * (3 * T₀.card) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hpos
  -- double counting of `k`-subsets inside neighbourhoods
  let C : Finset α → ℕ := fun A => (T.filter fun y => A ⊆ N y).card
  have hdc : ∑ A ∈ S.powersetCard k, C A = ∑ y ∈ T, (N y).card.choose k := by
    simp only [C, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.card_filter, ← Finset.card_powersetCard]
    congr 1
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨⟨h2.trans (hNS y), h1⟩, h2⟩
  have hlow : t * s.choose k ≤ 3 * 8 ^ k * ∑ A ∈ S.powersetCard k, C A := by
    rw [hdc]
    have : T₀.card * s.choose k ≤ 8 ^ k * ∑ y ∈ T, (N y).card.choose k := by
      calc T₀.card * s.choose k = ∑ y ∈ T₀, s.choose k := by simp
        _ ≤ ∑ y ∈ T₀, 8 ^ k * (N y).card.choose k := Finset.sum_le_sum fun y hy =>
            choose_mul_pow_ge hS (by rw [hT₀] at hy; exact (Finset.mem_filter.1 hy).2)
        _ = 8 ^ k * ∑ y ∈ T₀, (N y).card.choose k := by rw [Finset.mul_sum]
        _ ≤ 8 ^ k * ∑ y ∈ T, (N y).card.choose k := Nat.mul_le_mul_left _
            (Finset.sum_le_sum_of_subset_of_nonneg (hT₀ ▸ Finset.filter_subset _ _)
              fun _ _ _ => by omega)
    nlinarith
  -- some subset has at least `k` common neighbours
  obtain ⟨A, hA, hCA⟩ : ∃ A ∈ S.powersetCard k, k ≤ C A := by
    by_contra hcon
    push Not at hcon
    have hpos : 0 < s.choose k := Nat.choose_pos (by omega)
    have h1 : ∑ A ∈ S.powersetCard k, C A < ∑ A ∈ S.powersetCard k, k :=
      Finset.sum_lt_sum_of_nonempty (by
        rw [← Finset.card_pos, Finset.card_powersetCard]; exact hpos) hcon
    rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul] at h1
    have h2 : 3 * k * 8 ^ k * s.choose k ≤ t * s.choose k := Nat.mul_le_mul_right _ hT
    have h3 : 3 * 8 ^ k * ∑ A ∈ S.powersetCard k, C A < 3 * 8 ^ k * (s.choose k * k) :=
      Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    have e : 3 * k * 8 ^ k * s.choose k = 3 * 8 ^ k * (s.choose k * k) := by ring
    omega
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hCA
  rw [Finset.mem_powersetCard] at hA
  refine ⟨A, hA.1, T', hT'sub.trans (Finset.filter_subset _ _), hA.2, hT'card, ?_⟩
  intro x hx y hy
  have := (Finset.mem_filter.1 (hT'sub hy)).2 hx
  exact (Finset.mem_filter.1 this).2

/-- **Compatible sublists for some multiplier** (positions.md). `compat λ x y` says that the old
item `x` and the new item `y` decode with the multiplier `λ`. If the incompatible pairs, summed
over the nonempty set `Λ` of multipliers, number at most `|Λ| |S| |T| / 2`, then for some
multiplier there are sublists of size `k` with all cross pairs compatible. -/
theorem exists_compatible_sublists {γ : Type*} (Λ : Finset γ) (hΛ : Λ.Nonempty)
    (S : Finset α) (T : Finset β) (compat : γ → α → β → Prop) [∀ l x y, Decidable (compat l x y)]
    (k : ℕ) (hS : 8 * k ≤ S.card) (hT : 3 * k * 8 ^ k ≤ T.card)
    (hbad : 2 * ∑ l ∈ Λ, ((S ×ˢ T).filter fun p => ¬ compat l p.1 p.2).card ≤
      Λ.card * (S.card * T.card)) :
    ∃ l ∈ Λ, ∃ S' ⊆ S, ∃ T' ⊆ T, S'.card = k ∧ T'.card = k ∧
      ∀ x ∈ S', ∀ y ∈ T', compat l x y := by
  obtain ⟨l, hl, hle⟩ : ∃ l ∈ Λ,
      2 * ((S ×ˢ T).filter fun p => ¬ compat l p.1 p.2).card ≤ S.card * T.card := by
    by_contra hcon
    push Not at hcon
    have : ∑ l ∈ Λ, S.card * T.card < ∑ l ∈ Λ, 2 * ((S ×ˢ T).filter fun p => ¬ compat l p.1 p.2).card :=
      Finset.sum_lt_sum_of_nonempty hΛ hcon
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at this
    omega
  refine ⟨l, hl, exists_biclique S T (compat l) k hS hT ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := S ×ˢ T) (fun p => compat l p.1 p.2)
  rw [Finset.card_product] at hsplit
  omega

end CillerueloQuasiSidon
