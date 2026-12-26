import Conjectures.CillerueloQuasiSidon.Options

/-!
# Differences of packed triples (positions.md, "A position for the retired coordinates")

Before a consolidation the bottom three positions, with parameters `D, L, R`, carry an option of a
progression family and two lines. A triple of options is packed in mixed radix,
`b₁ + m₁ b₂ + m₁ m₂ b₃`. positions.md bounds the number of integer differences of a packed triple by
`(4D/1000)(2L)(2R) = 16N/1000`, the product of the bounds for the three positions.

* `card_diff_packTriple`: the differences of a packed triple are at most the product of the
  numbers of differences of the three digit sets.
* `card_triple_diff`: for an option `{λ a x mod q : x < R₁}` and two lines over `𝔽_{p₂}` and
  `𝔽_{p₃}`, at most `4 R₁ · 4 p₂ · 4 p₃` differences. With `R₁ = ⌊D/1000⌋`, `L = 2p₂` and
  `R = 2p₃` this is at most `(4D/1000)(2L)(2R)`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- Mixed-radix packing of three digit sets with place values `1`, `m₁` and `m₁ m₂`. -/
def packTriple (m₁ m₂ : ℤ) (B₁ B₂ B₃ : Finset ℤ) : Finset ℤ :=
  ((B₁ ×ˢ B₂) ×ˢ B₃).image fun t => t.1.1 + m₁ * t.1.2 + m₁ * m₂ * t.2

lemma card_packTriple_le (m₁ m₂ : ℤ) (B₁ B₂ B₃ : Finset ℤ) :
    (packTriple m₁ m₂ B₁ B₂ B₃).card ≤ B₁.card * B₂.card * B₃.card := by
  unfold packTriple
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_product]

/-- The differences of a packed triple are differences of digits packed in the same way, so their
number is at most the product of the numbers of differences of the three digit sets. -/
theorem card_diff_packTriple (m₁ m₂ : ℤ) (B₁ B₂ B₃ : Finset ℤ) :
    (diffSet (packTriple m₁ m₂ B₁ B₂ B₃)).card ≤
      (diffSet B₁).card * (diffSet B₂).card * (diffSet B₃).card := by
  refine le_trans (Finset.card_le_card ?_)
    (card_packTriple_le m₁ m₂ (diffSet B₁) (diffSet B₂) (diffSet B₃))
  intro d hd
  obtain ⟨b, hb, b', hb', rfl⟩ := mem_diffSet.1 hd
  obtain ⟨⟨⟨x₁, x₂⟩, x₃⟩, hx, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨⟨⟨y₁, y₂⟩, y₃⟩, hy, rfl⟩ := Finset.mem_image.1 hb'
  simp only [Finset.mem_product] at hx hy
  refine Finset.mem_image.2 ⟨⟨⟨x₁ - y₁, x₂ - y₂⟩, x₃ - y₃⟩, ?_, by ring⟩
  simp only [Finset.mem_product]
  exact ⟨⟨mem_diffSet.2 ⟨x₁, hx.1.1, y₁, hy.1.1, rfl⟩, mem_diffSet.2 ⟨x₂, hx.1.2, y₂, hy.1.2, rfl⟩⟩,
    mem_diffSet.2 ⟨x₃, hx.2, y₃, hy.2, rfl⟩⟩

/-- **Packed triples.** An option `{λ a x mod q : x < R₁}` and two lines over `𝔽_{p₂}` and
`𝔽_{p₃}`, packed with any place values, have at most `4 R₁ · 4 p₂ · 4 p₃` integer differences. -/
theorem card_triple_diff (q p₂ p₃ : ℕ) [NeZero q] [NeZero p₂] [NeZero p₃] (lam : ZMod q)
    (a R₁ : ℕ) (s₂ : ZMod p₂) (s₃ : ZMod p₃) (m₁ m₂ : ℤ) :
    (diffSet (packTriple m₁ m₂ ((range R₁).image fun x => (optDigit q lam a x : ℤ))
      (lineSet p₂ s₂) (lineSet p₃ s₃))).card ≤ (4 * R₁) * (4 * p₂) * (4 * p₃) := by
  refine (card_diff_packTriple _ _ _ _ _).trans ?_
  exact Nat.mul_le_mul (Nat.mul_le_mul (card_option_diff q lam a R₁) (card_line_diff p₂ s₂))
    (card_line_diff p₃ s₃)

/-- With `N = D L R`, `R₁ = ⌊D / 1000⌋`, `L = 2 p₂` and `R = 2 p₃`, the packed triple has at most
`⌊16 N / 1000⌋` integer differences, the bound `D` of `exists_consolidation_params`. -/
theorem card_triple_diff_le (q p₂ p₃ : ℕ) [NeZero q] [NeZero p₂] [NeZero p₃] (lam : ZMod q)
    (a D L R : ℕ) (hL : L = 2 * p₂) (hR : R = 2 * p₃) (s₂ : ZMod p₂) (s₃ : ZMod p₃)
    (m₁ m₂ : ℤ) :
    (diffSet (packTriple m₁ m₂ ((range (D / 1000)).image fun x => (optDigit q lam a x : ℤ))
      (lineSet p₂ s₂) (lineSet p₃ s₃))).card ≤ 16 * (D * L * R) / 1000 := by
  refine (card_triple_diff q p₂ p₃ lam a (D / 1000) s₂ s₃ m₁ m₂).trans ?_
  have e : 4 * (D / 1000) * (4 * p₂) * (4 * p₃) = (D / 1000) * (16 * L * R) := by
    subst hL hR
    ring
  rw [e]
  have h1 : (D / 1000) * (16 * L * R) ≤ 16 * (D * L * R) / 1000 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc (D / 1000) * (16 * L * R) * 1000 = (D / 1000 * 1000) * (16 * L * R) := by ring
      _ ≤ D * (16 * L * R) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = 16 * (D * L * R) := by ring
  exact h1

end CillerueloQuasiSidon
