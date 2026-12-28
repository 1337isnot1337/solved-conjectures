import Conjectures.AbelianMinimumCovers.Families
import Conjectures.AbelianMinimumCovers.ProductExclusion

/-!
# The bound `p ^ f m` for small `m`

For every prime `p` a finite group that contains all abelian groups of order `p ^ m` has order at
least `p ^ (2 * m - 1)`, for `m ≥ 1`. This is `p ^ f m` for `m = 1, 2, 3`. For odd `p` and `m ≥ 4`,
and for `p = 2` and `m = 5`, the analysis of the case of equality gives the bound `p ^ (2 * m)`. This
is `p ^ f m` for `m = 4, 5`.
-/

namespace AbelianMinimumCovers

open Subgroup

universe u

variable {p m : ℕ} {G : Type u} [Group G]

/-- The image of an embedding of `C_p ^ m`. -/
lemma exists_elementary_of_embeds (h : Embeds (Fin m → C (p ^ 1)) G) :
    ∃ E : Subgroup G, IsElementary p E ∧ Nat.card E = p ^ m := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.range, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [← map_pow, ← map_one φ]
    congr 1
    funext i
    show p • Multiplicative.toAdd (x i) = 0
    have h3 : ((p : ℕ) : ZMod (p ^ 1)) = 0 := by rw [ZMod.natCast_eq_zero_iff, pow_one]
    rw [nsmul_eq_mul, h3, zero_mul]
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · rw [← Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv, card_pi_C p (fun _ => 1)]
    simp

lemma ContainsAllAbelian.exists_pair (h : ContainsAllAbelian (p ^ m) G) :
    (∃ x : G, orderOf x = p ^ m) ∧ ∃ E : Subgroup G, IsElementary p E ∧ Nat.card E = p ^ m := by
  refine ⟨(h (C (p ^ m)) (Nat.card_zmod _)).exists_orderOf, ?_⟩
  have h1 := h.homocyclic 0
  rw [zero_add, Nat.div_one] at h1
  exact exists_elementary_of_embeds h1

/-- The product bound. -/
theorem card_ge_product (hp : p.Prime) (hm : 1 ≤ m) [Finite G]
    (h : ContainsAllAbelian (p ^ m) G) : p ^ (2 * m - 1) ≤ Nat.card G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨x, hx⟩, E, hE, hEc⟩ := h.exists_pair
  rw [show 2 * m - 1 = m - 1 + m by omega]
  exact card_ge_of_cyclic_elementary hm hx hE hEc

theorem card_ge_of_le_three (hp : p.Prime) (hm : m ≤ 3) [Finite G]
    (h : ContainsAllAbelian (p ^ m) G) : p ^ f m ≤ Nat.card G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simpa [f] using Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'
  · have h1 := card_ge_product hp hm0 h
    have : f m = 2 * m - 1 := by interval_cases m <;> decide
    rwa [this]

lemma tight_of_lt [Finite G] [Fact p.Prime] (hG : IsPGroup p G) (hm : 4 ≤ m)
    (hpm : m < p ^ (m - 2)) (h : ContainsAllAbelian (p ^ m) G) (hlt : Nat.card G < p ^ (2 * m)) :
    ∃ (x : G) (E : Subgroup G), Tight p m x E := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨⟨x, hx⟩, E, hE, hEc⟩ := h.exists_pair
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hG
  refine ⟨x, E, hG, hm, hpm, hx, hE, hEc, ?_⟩
  rw [hk] at hlt ⊢
  have := (Nat.pow_lt_pow_iff_right hp.one_lt).1 hlt
  exact Nat.pow_le_pow_right hp.pos (by omega)

lemma add_four_lt_pow (n : ℕ) : n + 4 < 3 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [show n + 1 + 2 = n + 2 + 1 by ring, pow_succ]; omega

/-- For odd `p` and `m ≥ 4` the bound of `card_ge_product` is not attained. -/
theorem card_ge_of_odd (hp : p.Prime) (hodd : p ≠ 2) (hm : 4 ≤ m) (G : Type u) [Group G]
    [Finite G] (h : ContainsAllAbelian (p ^ m) G) : p ^ (2 * m) ≤ Nat.card G := by
  refine card_ge_of_pGroup hp (fun G _ _ hG h => ?_) G h
  have : Fact p.Prime := ⟨hp⟩
  by_contra hlt
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpm : m < p ^ (m - 2) := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
    exact (add_four_lt_pow n).trans_le (Nat.pow_le_pow_left hp3 _)
  obtain ⟨x, E, hT⟩ := tight_of_lt hG hm hpm h (not_le.1 hlt)
  -- a subgroup `C_{p^2} × C_{p^2}`
  have h1 : Embeds (C (p ^ 2) × C (p ^ 2)) G := by
    refine Embeds.trans (B := (C (p ^ 2) × C (p ^ 2)) × C (p ^ (m - 4)))
      ⟨MonoidHom.inl _ _, fun a b hab => (Prod.mk.inj hab).1⟩ (h _ ?_)
    rw [Nat.card_prod, Nat.card_prod, show Nat.card (C (p ^ 2)) = p ^ 2 from Nat.card_zmod _,
      show Nat.card (C (p ^ (m - 4))) = p ^ (m - 4) from Nat.card_zmod _, ← pow_add, ← pow_add]
    congr 1; omega
  obtain ⟨φ, hφ⟩ := h1
  obtain ⟨g, hg⟩ := (Embeds.refl (C (p ^ 2))).exists_orderOf
  have hgp : g ^ p ≠ 1 := by
    intro h2
    have := Nat.le_of_dvd hp.pos (hg ▸ orderOf_dvd_of_pow_eq_one h2)
    nlinarith
  have hab : Commute (φ (g, 1)) (φ (1, g)) := by
    show φ (g, 1) * φ (1, g) = φ (1, g) * φ (g, 1)
    rw [← map_mul, ← map_mul, mul_comm]
  rcases hT.odd hodd hab with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [← map_pow, ← map_pow] at hn
    exact hgp (by simpa using congrArg Prod.snd (hφ hn))
  · rw [← map_pow, ← map_pow] at hn
    exact hgp (by simpa using congrArg Prod.fst (hφ hn))

/-- For odd `p` and `m ≤ 5` no group of order less than `p ^ f m` contains all abelian groups of
order `p ^ m`. -/
theorem card_ge_of_odd_of_le_five (hp : p.Prime) (hodd : p ≠ 2) (hm : m ≤ 5) (G : Type u) [Group G]
    [Finite G] (h : ContainsAllAbelian (p ^ m) G) : p ^ f m ≤ Nat.card G := by
  by_cases h3 : m ≤ 3
  · exact card_ge_of_le_three hp h3 h
  · have h1 := card_ge_of_odd hp hodd (by omega) G h
    have : f m = 2 * m := by
      have : 4 ≤ m := by omega
      interval_cases m <;> decide
    rwa [this]

/-- **The case `m = 5` of Theorem 2.** A finite group that contains all abelian groups of order `32`
has order at least `2 ^ 10`. -/
theorem card_ge_two_five (G : Type u) [Group G] [Finite G] (h : ContainsAllAbelian (2 ^ 5) G) :
    2 ^ 10 ≤ Nat.card G := by
  refine card_ge_of_pGroup Nat.prime_two (fun G _ _ hG h => ?_) G h
  by_contra hlt
  obtain ⟨x, E, hT⟩ := tight_of_lt hG (by norm_num) (by norm_num) h (not_le.1 hlt)
  have h1 : Embeds (C (2 ^ 3) × C (2 ^ 2)) G := h _ (by
    rw [Nat.card_prod, show Nat.card (C (2 ^ 3)) = 2 ^ 3 from Nat.card_zmod _,
      show Nat.card (C (2 ^ 2)) = 2 ^ 2 from Nat.card_zmod _]
    norm_num)
  obtain ⟨φ, hφ⟩ := h1
  obtain ⟨g, hg⟩ := (Embeds.refl (C (2 ^ 3))).exists_orderOf
  obtain ⟨l, hl⟩ := (Embeds.refl (C (2 ^ 2))).exists_orderOf
  have hg4 : g ^ 4 ≠ 1 := fun h2 => by
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hg] at this
    norm_num at this
  have hl2 : l ^ 2 ≠ 1 := fun h2 => by
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hl] at this
    norm_num at this
  have hab : Commute (φ (g, 1)) (φ (1, l)) := by
    show φ (g, 1) * φ (1, l) = φ (1, l) * φ (g, 1)
    rw [← map_mul, ← map_mul]; simp
  refine hT.two hab ?_ ?_ ?_ ?_
  · intro h2
    rw [← map_pow, ← map_one φ] at h2
    exact hg4 (by simpa using congrArg Prod.fst (hφ h2))
  · have h2 : l ^ 4 = 1 := by have := pow_orderOf_eq_one l; rwa [hl] at this
    rw [← map_pow, ← map_one φ]
    congr 1
    simp [h2]
  · intro n h2
    rw [← map_pow, ← map_pow, ← map_pow] at h2
    exact hl2 (by simpa using congrArg Prod.snd (hφ h2))
  · intro n h2
    rw [← map_pow, ← map_pow, ← map_pow] at h2
    exact hg4 (by simpa [← pow_mul] using congrArg Prod.fst (hφ h2))

end AbelianMinimumCovers
