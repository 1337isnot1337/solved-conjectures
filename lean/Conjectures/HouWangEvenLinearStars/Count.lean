import Conjectures.HouWangEvenLinearStars.Matching
import Conjectures.HouWangSharedNeighbors.CountingLemma

/-!
# Pair counting without an even linear star

An `r`-uniform family without a linear `(2l + 2)`-star has at most
`((2l+1)² + l) * C(n, r-2) + O(n^(r-3))` members, and near equality all but boundedly many of the
graphs `linkG v` coincide with one graph with `(2l+1)² + l` edges.
-/

open Finset

namespace HouWangEvenLinearStars

open scoped Classical
open HouWangSharedNeighbors

set_option linter.unusedSectionVars false

noncomputable section

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : Finset (Finset V)} {L r l : ℕ}

/-- Rich pairs `{v, x}` for `x ∈ N` and rich triples `{v, f i, g i}` as petals at `v`. -/
lemma petals {v : V} (N : Finset V) (hN : ∀ x ∈ N, x ≠ v ∧ Rich F L {v, x}) {j : ℕ} {f g : Fin j → V}
    (hfg : ∀ i, f i ∉ N ∧ g i ∉ N ∧ Rich F L {v, f i, g i})
    (hd : ∀ i i', i ≠ i' → Disjoint ({f i, g i} : Finset V) {f i', g i'}) {s : ℕ}
    (hs : s ≤ N.card + j) :
    ∃ P : Fin s → Finset V, (∀ i, Rich F L (P i)) ∧ (∀ i, v ∈ P i) ∧
      (∀ i i', i ≠ i' → P i ∩ P i' = {v}) ∧ (∀ i, (P i).card ≤ 3) ∧
      ∀ i, ∀ y ∈ P i, y = v ∨ y ∈ N ∨ ∃ a, y = f a ∨ y = g a := by
  let e := N.equivFin.symm
  let P : Fin N.card ⊕ Fin j → Finset V := Sum.elim (fun a => {v, (e a : V)})
    (fun a => {v, f a, g a})
  have hv : ∀ s, v ∈ P s := by rintro (a | a) <;> simp [P]
  have hPP : ∀ s s', s ≠ s' → ∀ w ∈ P s, w ∈ P s' → w = v := by
    rintro (a | a) (b | b) hab w hw hw' <;>
      simp only [P, Sum.elim_inl, Sum.elim_inr, mem_insert, mem_singleton] at hw hw'
    · rcases hw with h | rfl
      · exact h
      · rcases hw' with h | h
        · exact h
        · exact absurd (congrArg Sum.inl (e.injective (Subtype.ext h))) hab
    · rcases hw with h | rfl
      · exact h
      · rcases hw' with h | h | h
        exacts [h, ((hfg b).1 (h ▸ (e a).2)).elim, ((hfg b).2.1 (h ▸ (e a).2)).elim]
    · rcases hw' with h | rfl
      · exact h
      · rcases hw with h | h | h
        exacts [h, ((hfg a).1 (h ▸ (e b).2)).elim, ((hfg a).2.1 (h ▸ (e b).2)).elim]
    · by_contra hwv
      exact disjoint_left.mp (hd _ _ fun h => hab (congrArg Sum.inr h))
        (by simpa using hw.resolve_left hwv) (by simpa using hw'.resolve_left hwv)
  have hR : ∀ s, Rich F L (P s) := by
    rintro (b | b)
    exacts [(hN _ (e b).2).2, (hfg b).2.2]
  have h3 : ∀ s, (P s).card ≤ 3 := by
    rintro (b | b)
    exacts [(card_le_two).trans (by norm_num), card_le_three]
  have hm : ∀ s, ∀ y ∈ P s, y = v ∨ y ∈ N ∨ ∃ a, y = f a ∨ y = g a := by
    rintro (b | b) y hy <;>
      simp only [P, Sum.elim_inl, Sum.elim_inr, mem_insert, mem_singleton] at hy
    · exact hy.imp id fun h => Or.inl (by rw [h]; exact (e b).2)
    · exact hy.imp id fun h => Or.inr ⟨b, h⟩
  let q : Fin s → Fin N.card ⊕ Fin j := fun a => finSumFinEquiv.symm (Fin.castLE hs a)
  have hq : Function.Injective q := finSumFinEquiv.symm.injective.comp (Fin.castLE_injective hs)
  refine ⟨fun a => P (q a), fun a => hR _, fun a => hv _, fun a b hab => ?_, fun a => h3 _,
    fun a => hm _⟩
  ext w; rw [mem_inter, mem_singleton]
  exact ⟨fun h => hPP _ _ (fun h => hab (hq h)) w h.1 h.2, fun h => h ▸ ⟨hv _, hv _⟩⟩

/-- The petals give a star. -/
lemma star_split (hr : ∀ E ∈ F, E.card = r) {v : V} (N : Finset V)
    (hN : ∀ x ∈ N, x ≠ v ∧ Rich F L {v, x}) {j : ℕ} {f g : Fin j → V}
    (hfg : ∀ i, f i ∉ N ∧ g i ∉ N ∧ Rich F L {v, f i, g i})
    (hd : ∀ i i', i ≠ i' → Disjoint ({f i, g i} : Finset V) {f i', g i'}) {s : ℕ}
    (hs : s ≤ N.card + j) (hL : s * (r + 3) ≤ L) : HasLinStar F s := by
  obtain ⟨P, h1, h2, h3, h4, -⟩ := petals N hN hfg hd hs
  obtain ⟨E, h5, h6⟩ := star_of_rich (fun E hE => (hr E hE).le) v P h1 h2 h3 h4 ∅ (by simpa)
  exact ⟨v, E, fun i => ⟨(h5 i).1, (h5 i).2.1 (h2 i)⟩, h6⟩

/-- The petals and a member that meets them only in `v` give a star. -/
lemma star_split_cons (hr : ∀ E ∈ F, E.card = r) {v : V} (N : Finset V)
    (hN : ∀ x ∈ N, x ≠ v ∧ Rich F L {v, x}) {j : ℕ} {f g : Fin j → V}
    (hfg : ∀ i, f i ∉ N ∧ g i ∉ N ∧ Rich F L {v, f i, g i})
    (hd : ∀ i i', i ≠ i' → Disjoint ({f i, g i} : Finset V) {f i', g i'}) {s : ℕ}
    (hs : s ≤ N.card + j) (hL : (s + 1) * (r + 3) ≤ L) {E₀ : Finset V} (hE : E₀ ∈ F)
    (hv : v ∈ E₀) (hNE : ∀ x ∈ N, x ∉ E₀) (hfE : ∀ i, f i ∉ E₀ ∧ g i ∉ E₀) :
    HasLinStar F (s + 1) := by
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := petals N hN hfg hd hs
  refine star_of_rich_cons (fun E hE => (hr E hE).le) v P h1 h2 h3 h4 hE hv (fun i => ?_) hL
  ext y; rw [mem_inter, mem_singleton]
  refine ⟨fun ⟨hy, hy'⟩ => ?_, fun h => h ▸ ⟨h2 i, hv⟩⟩
  rcases h5 i y hy with h | h | ⟨a, h | h⟩
  exacts [h, absurd hy' (hNE y h), absurd hy' (h ▸ (hfE a).1), absurd hy' (h ▸ (hfE a).2)]

variable (hr : ∀ E ∈ F, E.card = r) (hF : ¬ HasLinStar F (2 * l + 2))
  (hL : (2 * l + 4) * (r + 3) ≤ L)
include hr hF hL

lemma no_split (v : V) {j : ℕ} (hj : 2 * l + 2 ≤ (nb (richG F L) v).card + j) :
    ¬ HasMatching (linkG F L v) j := by
  rintro ⟨f, g, h1, h2⟩
  exact hF (star_split hr (v := v) (nb (richG F L) v)
    (fun x hx => ⟨(mem_nb.mp hx).1.symm, (mem_nb.mp hx).2⟩)
    (fun i => ⟨fun h => (h1 i).2.2.2.1 (mem_nb.mp h), fun h => (h1 i).2.2.2.2.1 (mem_nb.mp h),
      (h1 i).2.2.2.2.2⟩) h2 hj ((Nat.mul_le_mul_right _ (by omega)).trans hL))

lemma rich_deg (v : V) : (nb (richG F L) v).card ≤ 2 * l + 1 := by
  by_contra h
  exact no_split hr hF hL v (j := 0) (by omega)
    ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma link_edges (hV : 2 * (2 * l + 2) ≤ Fintype.card V) (v : V) :
    (prs (linkG F L v)).card + (2 * l + 1) * (nb (richG F L) v).card ≤
      (2 * l + 1) * (2 * l + 1) + l := by
  have hd := rich_deg hr hF hL v
  obtain ⟨h, hh⟩ : ∃ h, 2 * l + 1 = (nb (richG F L) v).card + h :=
    ⟨_, (Nat.add_sub_cancel' hd).symm⟩
  have h1 := edge_le (l := l) (h := h) (fun w => (card_le_card fun _ hx =>
    mem_nb.mpr (linkG_le v _ _ (mem_nb.mp hx))).trans (rich_deg hr hF hL w)) (by omega)
    (no_split hr hF hL v (by omega)) (by omega)
  have h2 : (2 * l + 1) * (2 * l + 1) =
      (2 * l + 1) * (nb (richG F L) v).card + (2 * l + 1) * h := by rw [← mul_add, ← hh]
  split_ifs at h1 <;> omega

end

/-- **Counting lemma for even stars.** -/
theorem counting (r l : ℕ) (hr : 4 ≤ r) (L : ℕ) (hL : (2 * l + 4) * (r + 3) ≤ L)
    (C' : ℕ) : ∃ C n₀ B, ∀ n ≥ n₀, ∀ F : Finset (Finset (Fin n)), (∀ E ∈ F, E.card = r) →
      ¬ HasLinStar F (2 * l + 2) →
      F.card ≤ ((2 * l + 1) * (2 * l + 1) + l) * n.choose (r - 2) + C * n ^ (r - 3) ∧
      (((2 * l + 1) * (2 * l + 1) + l) * n.choose (r - 2) ≤ F.card + C' * n ^ (r - 3) →
        ∃ H : SimpleGraph (Fin n), (prs H).card = (2 * l + 1) * (2 * l + 1) + l ∧
          (∀ x y, H.Adj x y → (richG F L).Adj x y) ∧
          ∃ X : Finset (Fin n), X.card ≤ B ∧ ∀ v ∉ X, linkG F L v = H) := by
  set C := 3 * (2 ^ r * (L + 2 * (l + 1))) ^ 3 with hC
  obtain ⟨n₀, B, hconc⟩ := concentration.{0} (l := 2 * l + 1) hr (by omega) C C'
  refine ⟨C, n₀ + 2 * (2 * l + 2) + B * B + 1, B * B, fun n hn F hFr hF => ?_⟩
  set U := (2 * l + 1) * (2 * l + 1) + l with hU
  set G := prs (richG F L) with hG
  have hV : 2 * (2 * l + 2) ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have hF' : ¬ HasLinStar F (2 * (l + 1) + 1) := fun ⟨c, E, h1, h2⟩ =>
    hF ⟨c, fun i => E (Fin.castLE (by omega) i), fun i => h1 _,
      fun i j h => h2 _ _ fun e => h (Fin.castLE_injective _ e)⟩
  have h1 : ∀ e ∈ G, (pts F L e).card ≤ n := fun e _ => by
    simpa using card_le_univ (pts F L e)
  have h2 : ∑ e ∈ G, (pts F L e).card + 2 * (2 * l + 1) * G.card ≤ U * n := by
    rw [sum_pts]
    have hs : (2 * l + 1) * ∑ v, (nb (richG F L) v).card = 2 * (2 * l + 1) * G.card := by
      rw [handshake]; ring
    rw [← hs, mul_sum, ← sum_add_distrib]
    exact (sum_le_card_nsmul univ _ U fun v _ => link_edges hFr hF hL hV v).trans (by
      rw [smul_eq_mul, card_univ, Fintype.card_fin, mul_comm])
  have h3 : G.card ≤ (2 * l + 1) * n := by
    have h := sum_le_card_nsmul univ _ _ (fun v (_ : v ∈ univ) => rich_deg hFr hF hL v)
    rw [handshake, smul_eq_mul, card_univ, Fintype.card_fin] at h
    nlinarith
  have h4 : F.card ≤ ∑ e ∈ G, (pts F L e).card.choose (r - 2) +
      (if r = 4 then G.card.choose 2 else 0) + C * n ^ (r - 3) := by
    have := card_le_pts hFr hr hF' (by linarith [show 2 * (l + 1) + 2 = 2 * l + 4 by ring] :
      (2 * (l + 1) + 2) * (r + 3) ≤ L)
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
  have := link_edges hFr hF hL hV v
  rw [hXH v hv] at this
  refine le_antisymm (by omega) ?_
  rw [hHbig]; exact b3

end

end HouWangEvenLinearStars
