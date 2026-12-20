import Conjectures.GrekosUniformArray
import Conjectures.GrekosUniformRamsey

/-! The unused position argument of GrekosGroupOrders.step with
an a priori bound on the number of shifts. Reserve one more point
than the number of summands used by the smaller array. -/

namespace GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums ent npos Wseq Wseq_card)
open Pointwise
universe u
noncomputable section

open GrekosGroupOrders (avoid_offsets sums_finite card_filter_le_of_not_mem
  card_filter_eq_npos ent_update mem_sums_diff)

theorem Avail.reserve {m n d j : ℕ} {σ : Fin n → ℤ} (hav : Avail.{u} m σ d j)
    (pos : (m-1)*d^j < npos σ 1) (N : ℕ) :
    ∃ L : ℕ, ∀ {G : Type u} [AddCommGroup G] [DecidableEq G]
      {T A : Set G} {pool : Finset G}, Hyp T A m pool → L ≤ pool.card →
      ∀ D : Finset G, D.card ≤ d → (∀ x ∈ D, x ∈ A) →
      ∃ S : Fin n → Finset G, GoodSides T A m n N S ∧ ∃ c, Bad T A m c ∧
      ∃ z : G, (∀ p ∈ Fintype.piFinset S ×ˢ Wseq D j, z + ent σ p.1 p.2 ∈ Sums (A \ {c}) m) ∧
        (∀ p ∈ Fintype.piFinset S ×ˢ Wseq D j, z + ent σ p.1 p.2 + c ∈ Sums (A \ {c}) (m+1)) := by
  set M := N + N^n * d^j * m + 1 with hM
  obtain ⟨L,hL⟩ := product_bound.{u} n n M
  obtain ⟨B,hB⟩ := hav L
  refine ⟨B, ?_⟩
  intro G _ _ T A pool H size D hd ha
  let W := Wseq D j
  have hwc : W.card ≤ d^j := (Wseq_card D j).trans (Nat.pow_le_pow_left hd j)
  have hpos : (m - 1) * W.card < npos σ 1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hwc) pos
  obtain ⟨Tb, ⟨hTcard, hTbad, hTdisj⟩, hTz⟩ := hB H size D hd ha
  set U := Finset.univ.biUnion Tb with hU
  obtain ⟨F0, hF0, hF0z⟩ := avoid_offsets (sums_finite U m)
    ((Fintype.piFinset Tb ×ˢ W).image (fun p => ent σ p.1 p.2))
  obtain ⟨z, hzF, hz⟩ := hTz F0 hF0
  have hrep : ∀ p ∈ Fintype.piFinset Tb ×ˢ W, z + ent σ p.1 p.2 ∈ Sums A m := fun p hp =>
    hz p.1 (Finset.mem_product.1 hp).1 p.2 (Finset.mem_product.1 hp).2
  choose! ρ hρ using hrep
  have hsmall : ∀ p ∈ Fintype.piFinset Tb ×ˢ W,
      Multiset.card ((ρ p).filter (· ∈ U)) ≤ m - 1 := by
    intro p hp
    obtain ⟨hc, -, hs⟩ := hρ p hp
    refine card_filter_le_of_not_mem hc ?_
    rw [hs]
    exact hF0z z hzF _ (Finset.mem_image_of_mem _ hp)
  have hTU : ∀ i, ∀ x ∈ Tb i, x ∈ U := fun i x hx =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩
  -- existence of an unused positive position
  have hex : ∀ τ ∈ Fintype.piFinset Tb, ∃ i, σ i = 1 ∧ ∀ w ∈ W, τ i ∉ ρ (τ, w) := by
    intro τ hτ
    by_contra hcon
    push Not at hcon
    have hτ' := Fintype.mem_piFinset.1 hτ
    have hsub : (Finset.univ.filter (fun i => σ i = 1)).image τ ⊆
        W.biUnion (fun w => ((ρ (τ, w)).filter (· ∈ U)).toFinset) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨w, hw, hiw⟩ := hcon i (Finset.mem_filter.1 hi).2
      exact Finset.mem_biUnion.2 ⟨w, hw, Multiset.mem_toFinset.2
        (Multiset.mem_filter.2 ⟨hiw, hTU i _ (hτ' i)⟩)⟩
    have hinj : Set.InjOn τ (Finset.univ.filter (fun i => σ i = 1) : Set (Fin n)) := by
      intro i _ j _ hij
      by_contra hne
      exact Finset.disjoint_left.1 (hTdisj i j hne) (hτ' i) (hij ▸ hτ' j)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, card_filter_eq_npos] at h1
    have h2 : (W.biUnion (fun w => ((ρ (τ, w)).filter (· ∈ U)).toFinset)).card ≤
        W.card * (m - 1) := by
      refine Finset.card_biUnion_le.trans ?_
      refine Finset.sum_le_card_nsmul _ _ _ fun w hw => ?_
      exact (Multiset.toFinset_card_le _).trans
        (hsmall (τ, w) (Finset.mem_product.2 ⟨hτ, hw⟩))
    rw [mul_comm] at h2
    omega
  have hn : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    simp [npos] at hpos
  let i₀ : Fin n := ⟨0, hn⟩
  let col : (Fin n → G) → Fin n := fun τ =>
    if hτ : τ ∈ Fintype.piFinset Tb then (hex τ hτ).choose else i₀
  have hcol : ∀ τ ∈ Fintype.piFinset Tb, σ (col τ) = 1 ∧ ∀ w ∈ W, τ (col τ) ∉ ρ (τ, w) := by
    intro τ hτ
    simp only [col, hτ, dite_true]
    exact (hex τ hτ).choose_spec
  obtain ⟨S', hS'T, hS'c, k, hk⟩ := hL Tb (fun i => (hTcard i).ge) col
  have hNS' : ∀ i, ∃ t ⊆ S' i, t.card = N := fun i =>
    Finset.exists_subset_card_eq (by rw [hS'c i]; omega)
  choose S hSS' hSc using hNS'
  have hSTb : ∀ i, S i ⊆ Tb i := fun i => (hSS' i).trans (hS'T i)
  have hPi : Fintype.piFinset S ⊆ Fintype.piFinset Tb :=
    Fintype.piFinset_subset _ _ hSTb
  set R := (Fintype.piFinset S ×ˢ W).biUnion (fun p => (ρ p).toFinset) with hR
  have hRcard' : R.card ≤ N ^ n * W.card * m := by
    refine Finset.card_biUnion_le.trans ?_
    have : (Fintype.piFinset S ×ˢ W).card = N ^ n * W.card := by
      rw [Finset.card_product, Fintype.card_piFinset]; simp [hSc]
    rw [← this]
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
    have hp' : p ∈ Fintype.piFinset Tb ×ˢ W :=
      Finset.mem_product.2 ⟨hPi (Finset.mem_product.1 hp).1, (Finset.mem_product.1 hp).2⟩
    exact (Multiset.toFinset_card_le _).trans (hρ p hp').1.le
  have hRcard : R.card < (S' k \ S k).card := by
    rw [Finset.card_sdiff_of_subset (hSS' k), hS'c k, hSc k]
    have hb := hRcard'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwc))
    omega
  obtain ⟨c, hcR, hcU⟩ := Finset.exists_mem_notMem_of_card_lt_card hRcard
  obtain ⟨hcS', hcS⟩ := Finset.mem_sdiff.1 hcR
  have hcbad : Bad T A m c := hTbad k c (hS'T k hcS')
  refine ⟨S, ⟨hSc, fun i x hx => hTbad i x (hSTb i hx),
    fun i j hij => Finset.disjoint_of_subset_left (hSTb i)
      (Finset.disjoint_of_subset_right (hSTb j) (hTdisj i j hij))⟩, c, hcbad, z, ?_⟩
  have hnotc : ∀ p ∈ Fintype.piFinset S ×ˢ W, ∀ x ∈ ρ p, x ≠ c := by
    rintro p hp x hx rfl
    exact hcU (Finset.mem_biUnion.2 ⟨p, hp, Multiset.mem_toFinset.2 hx⟩)
  have H1 : ∀ p ∈ Fintype.piFinset S ×ˢ W, z + ent σ p.1 p.2 ∈ Sums (A \ {c}) m := by
    intro p hp
    have hp' : p ∈ Fintype.piFinset Tb ×ˢ W :=
      Finset.mem_product.2 ⟨hPi (Finset.mem_product.1 hp).1, (Finset.mem_product.1 hp).2⟩
    obtain ⟨hc1, hc2, hc3⟩ := hρ p hp'
    rw [← hc3]
    exact mem_sums_diff hc1 hc2 (hnotc p hp)
  have H2 : ∀ p ∈ Fintype.piFinset S ×ˢ W, z + ent σ p.1 p.2 + c ∈ Sums (A \ {c}) (m + 1) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    have hp1' := Fintype.mem_piFinset.1 hp1
    set τ' := Function.update p.1 k c with hτ'
    have hτ'S' : τ' ∈ Fintype.piFinset S' := by
      rw [Fintype.mem_piFinset]
      intro j
      by_cases hj : j = k
      · subst hj; simp [τ', hcS']
      · simp only [τ', Function.update_of_ne hj]; exact hSS' j (hp1' j)
    have hτ'Tb : τ' ∈ Fintype.piFinset Tb :=
      Fintype.piFinset_subset _ _ hS'T hτ'S'
    have hcolk : col τ' = k := hk τ' hτ'S'
    obtain ⟨hσk, hunused⟩ := hcol τ' hτ'Tb
    rw [hcolk] at hσk hunused
    have hτ'k : τ' k = c := by simp [τ']
    rw [hτ'k] at hunused
    have hq : (τ', p.2) ∈ Fintype.piFinset Tb ×ˢ W := Finset.mem_product.2 ⟨hτ'Tb, hp2⟩
    obtain ⟨hc1, hc2, hc3⟩ := hρ _ hq
    have hpk : p.1 k ∈ S k := hp1' k
    have hpkA : p.1 k ∈ A := (hTbad k _ (hSTb k hpk)).1
    have hpkc : p.1 k ≠ c := by rintro h; exact hcS (h ▸ hpk)
    have := mem_sums_diff (A := A) (c := c) (s := p.1 k ::ₘ ρ (τ', p.2)) (k := m + 1)
      (by rw [Multiset.card_cons, hc1])
      (fun x hx => (Multiset.mem_cons.1 hx).elim (fun h => h ▸ hpkA) (hc2 x))
      (fun x hx => (Multiset.mem_cons.1 hx).elim (fun h => h ▸ hpkc)
        (fun h => by rintro rfl; exact hunused p.2 hp2 h))
    rw [Multiset.sum_cons, hc3, ent_update σ p.1 k hσk] at this
    convert this using 1; abel
  exact ⟨H1,H2⟩

end
end GrekosOrderGrowth.Uniform
