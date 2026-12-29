import Conjectures.HouWangSharedNeighbors.PairCount
import Conjectures.HouWangSharedNeighbors.Arith

/-!
# The pair counting lemma

An `r`-uniform family without a linear `(2l+1)`-star has at most `U * C(n, r-2) + O(n^(r-3))`
members if every graph `linkG v` has at most `U` edges. Near equality, all but boundedly many of
these graphs coincide with one graph with `U` edges.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

noncomputable section

/-- **Counting lemma.** -/
theorem counting_lemma {r l : ℕ} (hr : 4 ≤ r) (hl : 1 ≤ l) (L : ℕ)
    (hL : (2 * l + 2) * (r + 3) ≤ L) (C' : ℕ) : ∃ C n₀ B, ∀ n ≥ n₀,
    ∀ (F : Finset (Finset (Fin n))) (U : ℕ), (∀ E ∈ F, E.card = r) → ¬ HasLinStar F (2 * l + 1) →
      2 * l * (2 * l) + l ≤ U → (∀ v, (prs (linkG F L v)).card ≤ U) →
      F.card ≤ U * n.choose (r - 2) + C * n ^ (r - 3) ∧
      (U * n.choose (r - 2) ≤ F.card + C' * n ^ (r - 3) →
        ∃ H : SimpleGraph (Fin n), (prs H).card = U ∧ (∀ x y, H.Adj x y → (richG F L).Adj x y) ∧
          ∃ X : Finset (Fin n), X.card ≤ B ∧ ∀ v ∉ X, linkG F L v = H) := by
  set C := 3 * (2 ^ r * (L + 2 * l)) ^ 3 with hC
  obtain ⟨n₀, B, hconc⟩ := concentration.{0} hr hl C C'
  refine ⟨C, n₀ + 2 * (2 * l + 1) + B * B + 1, B * B, fun n hn F U hFr hF hU hlink => ?_⟩
  set G := prs (richG F L) with hG
  have hV : 2 * (2 * l + 1) ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have h1 : ∀ e ∈ G, (pts F L e).card ≤ n := fun e _ => by
    simpa using card_le_univ (pts F L e)
  have h2 : ∑ e ∈ G, (pts F L e).card + 2 * l * G.card ≤ U * n := by
    rw [sum_pts]
    have hs : l * ∑ v, (nb (richG F L) v).card = 2 * l * G.card := by rw [handshake]; ring
    rw [← hs, mul_sum, ← sum_add_distrib]
    refine (sum_le_card_nsmul univ _ U fun v _ => ?_).trans (by
      rw [smul_eq_mul, card_univ, Fintype.card_fin, mul_comm])
    have h := linkG_edges hFr hF hL hl hV v
    rcases Nat.eq_zero_or_pos (nb (richG F L) v).card with h0 | h0
    · rw [h0, mul_zero, add_zero]; exact hlink v
    · nlinarith [Nat.mul_le_mul_left l h0]
  have h3 : G.card ≤ l * n := by
    have h := sum_le_card_nsmul univ _ _ (fun v (_ : v ∈ univ) => richG_deg hFr hF hL v)
    rw [handshake, smul_eq_mul, card_univ, Fintype.card_fin] at h
    nlinarith
  have h4 : F.card ≤ ∑ e ∈ G, (pts F L e).card.choose (r - 2) +
      (if r = 4 then G.card.choose 2 else 0) + C * n ^ (r - 3) := by
    have := card_le_pts hFr hr hF hL
    rw [Fintype.card_fin, ← mul_assoc] at this; exact this
  obtain ⟨hA, hB⟩ := hconc n (by omega) G (fun e => (pts F L e).card) U F.card h1 h2 h3 h4
  refine ⟨hA, fun hlow => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hB hlow
  set big := G.filter fun e => n ≤ (pts F L e).card + B with hbig
  let H : SimpleGraph (Fin n) :=
    { Adj := fun x y => (richG F L).Adj x y ∧ n ≤ (pts F L {x, y}).card + B
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
      loopless := ⟨fun x h => h.1.ne rfl⟩ }
  have hHbig : prs H = big := by
    ext e; rw [hbig, mem_filter, hG]
    constructor
    · intro he
      obtain ⟨x, y, h, rfl⟩ := mem_prs.mp he
      exact ⟨pair_mem_prs.mpr h.1, h.2⟩
    · rintro ⟨he, h⟩
      obtain ⟨x, y, hxy, rfl⟩ := mem_prs.mp he
      exact pair_mem_prs.mpr ⟨hxy, h⟩
  let X := G.biUnion fun e => if e ∈ big then univ \ pts F L e else pts F L e
  have hX : X.card ≤ B * B := by
    refine (card_biUnion_le_card_mul _ _ B fun e he => ?_).trans (Nat.mul_le_mul_right _ b1)
    split_ifs with h
    · have := (mem_filter.mp h).2
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    · exact (b2 e he).resolve_right fun h' => h (mem_filter.mpr ⟨he, h'⟩)
  have hXH : ∀ v ∉ X, linkG F L v = H := by
    intro v hv
    have key : ∀ e ∈ G, (e ∈ big ↔ e ∈ prs (linkG F L v)) := by
      intro e he
      have : v ∉ (if e ∈ big then univ \ pts F L e else pts F L e) := fun h =>
        hv (mem_biUnion.mpr ⟨e, he, h⟩)
      split_ifs at this with h
      · simp only [mem_sdiff, mem_univ, true_and, not_not, pts, mem_filter] at this
        exact iff_of_true h this
      · simp only [mem_univ, true_and, pts, mem_filter] at this
        exact iff_of_false h this
    ext x y
    constructor
    · intro h
      have hg := linkG_le v _ _ h
      exact pair_mem_prs.mp (hHbig ▸ (key _ (pair_mem_prs.mpr hg)).mpr (pair_mem_prs.mpr h))
    · intro h
      exact pair_mem_prs.mp ((key _ (pair_mem_prs.mpr h.1)).mp (hHbig ▸ pair_mem_prs.mpr h))
  refine ⟨H, ?_, fun x y h => h.1, X, hX, hXH⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∉ X := by
    by_contra hcon; push Not at hcon
    have := card_le_card (show univ ⊆ X from fun v _ => hcon v)
    rw [card_univ, Fintype.card_fin] at this; omega
  have := hlink v
  rw [hXH v hv] at this
  refine le_antisymm this ?_
  rw [hHbig]; exact b3

end

end HouWangSharedNeighbors
