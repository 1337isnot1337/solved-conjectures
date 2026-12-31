import WildTwoExchanges
import Mathlib.Data.Finset.Max
import WildExchangeMass
import WildExchangeChoices

/-! Summing the charges and applying the simultaneous test. Prices and
scores are in units of 1/72. The input still needed from the finite
calculation is an aggregate bound on charges, not a local repair guarantee. -/

namespace WildExchange
open Finset WildFour

variable {C M V : Type*} [Fintype C] [DecidableEq C]

/-- Double count incidences of a move with a failed colour. -/
theorem sum_hits (R : Finset M) (fail : M → Finset C) :
    total R fail = ∑ d, (hit R fail d).card := by
  have eq (s : M) : (fail s).card = ∑ d : C, if d ∈ fail s then 1 else 0 := by
    simp
  unfold total
  simp_rw [eq]
  rw [sum_comm]
  simp [hit]

/-- The failed colour is included with price and damage zero. The other
prices may be any nonnegative integers, as in the three tests. -/
def score (R : Finset M) (D Q : C → ℕ) (σ u w b : ℕ) :=
  (σ + (∑ d, Q d) + 72 * b - 144 * R.card) +
    ∑ d, (72 * D d + 72 * w * (D d - u) - Q d)

variable {R : Finset M} {fail : M → Finset C}

theorem sum_score (D Q : C → ℕ) (σ u w b : ℕ)
    (caps : ∀ d, (hit R fail d).card ≤ D d) :
    σ + 72 * total R fail + 72 * b + 72 * w * (∑ d, (D d - u)) ≤
      score R D Q σ u w b + 144 * R.card := by
  have h : ∑ d, (72 * (hit R fail d).card + 72 * w * (D d - u)) ≤
      ∑ d, ((72 * D d + 72 * w * (D d - u) - Q d) + Q d) := by
    refine sum_le_sum fun d _ => ?_
    have := caps d
    omega
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_hits, sum_add_distrib] at h
  unfold score
  omega

variable (F : Factorization V C)

/-- Include all cross-cut moves hitting a successful colour, even if they
do not repair the original failure. -/
noncomputable def damage (L : Layout V) (c : C) (X : Finset Block) (d : C) :=
  if d = c then 0 else (hit (cross X) (after F L) d).card

theorem damage_bound (L : Layout V) (c : C) (X : Finset Block) (d : C) :
    (hit (repairs F L c X) (after F L) d).card ≤ damage F L c X d := by
  unfold damage
  split
  · subst d
    have e : hit (repairs F L c X) (after F L) c = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hr, hc⟩ := mem_filter.mp hs
      exact (repaired hr).2 hc
    simp [e]
  · exact card_le_card (filter_subset_filter _ (filter_subset _ _))

/-- Definition of a centre with nine choices of the first move (to be
reversed), fifteen continuations for each and a further set of moves with
pairwise protection as in the theorem further. -/
def Centre (g : ℕ) (L : Layout V) (c : C) (X : Finset Block) : Prop :=
  bad F L = {c} ∧ (∀ s ∈ repairs F L c X, 0 < (after F L s).card) ∧
    Paired (repairs F L c X) (after F L) g ∧
    9 ≤ (cheap (repairs F L c X) (after F L)).card ∧
    ∀ s ∈ cheap (repairs F L c X) (after F L), ∃ d : C, ∃ T : Finset Move,
      15 ≤ T.card ∧ ∀ t ∈ T, Separate s t ∧
        (Path F (change L s) s t d c 1 ∨ Path F (change L s) s t d c 2)

def adjustment (g u n : ℕ) := max (91 + 2 * u) (g + 4 * u - 9) - n

noncomputable def simultaneous (g : ℕ) (L : Layout V) (c : C) (X : Finset Block)
    (Q : C → ℕ) (σ u : ℕ) :=
  let S := repairs F L c X
  score S (damage F L c X) Q σ u 2 (adjustment g u S.card)

theorem centre_of_score (g : ℕ) (L : Layout V) (c : C) (X : Finset Block)
    (Q : C → ℕ) (σ u : ℕ) (start : bad F L = {c})
    (hp : ∀ s ∈ repairs F L c X, 0 < (after F L s).card)
    (small : simultaneous F g L c X Q σ u < σ - 72 * 8) :
    Centre F g L c X := by
  have caps := damage_bound F L c X
  let n := (repairs F L c X).card
  let b := adjustment g u n
  let value := simultaneous F g L c X Q σ u
  have h := sum_score _ Q σ u 2 b caps
  change σ + 72 * _ + 72 * b + 144 * _ ≤ value + 144 * n at h
  have hlow : value + 72 * 8 < σ := by unfold value; omega
  have hpair := paired_of_score (g := g) _ σ value u 8 b caps h hlow (by
    change g + 4 * u ≤ n + b + 8 + 1
    unfold b adjustment
    omega)
  have hb := of_score _ σ value u 8 91 b caps h hlow (by
    change 91 + 2 * u ≤ n + b
    unfold b adjustment
    omega)
  obtain ⟨h9, next⟩ := separated_paths start hp hb
  refine ⟨start, hp, hpair, h9, ?_⟩
  intro s hs
  obtain ⟨d, T, hn, hv⟩ := next s hs
  exact ⟨d, T, by omega, hv⟩

def pairsOfBlocks : Finset (Block × Block) := univ.filter fun p => p.1 < p.2

theorem pairs_card : pairsOfBlocks.card = 55 := by decide +kernel

noncomputable def beside (W : Finset (Layout V)) : Finset (Layout V) := by
  classical
  exact (W ×ˢ (pairsOfBlocks ×ˢ (univ : Finset (Fin 3 × Fin 3)))).image fun z =>
    change z.1 ((z.2.1.1, z.2.2.1), (z.2.1.2, z.2.2.2))

theorem beside_card (W : Finset (Layout V)) : (beside W).card ≤ 495 * W.card := by
  classical
  unfold beside
  apply card_image_le.trans
  simp only [card_product, pairs_card, card_univ, Fintype.card_prod, Fintype.card_fin]
  omega

theorem beside_of_change (W : Finset (Layout V)) {L : Layout V} {s : Move}
    {X : Finset Block} (crossing : s ∈ cross X) (win : change L s ∈ W) : L ∈ beside W := by
  classical
  have ht : s.1.1 ≠ s.2.1 := by
    obtain ⟨a, b⟩ := mem_product.mp crossing
    have hi := (mem_product.mp a).1
    have ho := (mem_sdiff.mp (mem_product.mp b).1).2
    exact fun e => ho (e ▸ hi)
  simp only [beside, mem_image, mem_product, pairsOfBlocks, mem_filter, mem_univ, true_and, and_true]
  rcases lt_or_gt_of_ne ht with h | h
  · exact ⟨(change L s, (s.1.1, s.2.1), s.1.2, s.2.2), ⟨win, h⟩, undo L s⟩
  · refine ⟨(change L s, (s.2.1, s.1.1), s.2.2, s.1.2), ⟨win, h⟩, ?_⟩
    change change (change L s) (s.2, s.1) = L
    have comm (P : Layout V) : change P (s.2, s.1) = change P s := by
      simp only [change, Equiv.swap_comm (some s.2) (some s.1)]
    rw [comm, undo]

/-- The aggregate estimate is external. W contains all wins at the fixed
root. Removing their one-move neighbours costs at most 495 per win. -/
theorem centres_of_mass (g ppm : ℕ) (E W : Finset (Layout V)) (root : V)
    (c : Layout V → C) (X : Layout V → Finset Block)
    (Q : Layout V → C → ℕ) (σ u : Layout V → ℕ) (N scale : ℕ)
    (fixed : ∀ L ∈ E, L none = root)
    (start : ∀ L ∈ E, bad F L = {c L})
    (wins : ∀ P : Layout V, P none = root → bad F P = ∅ → P ∈ W)
    (pos : 0 < scale)
    (divide : ∀ L ∈ E, scale / (σ L - 72 * 8) * (σ L - 72 * 8) = scale)
    (mass : ppm * N * scale + 1000000 * ∑ L ∈ E,
      (scale / (σ L - 72 * 8) * simultaneous F g L (c L) (X L) (Q L) (σ L) (u L)) ≤
        1000000 * scale * (2 * W.card + E.card)) :
    ∃ T ⊆ E, ppm * N ≤ 1000000 * (497 * W.card + T.card) ∧
      ∀ L ∈ T, Centre F g L (c L) (X L) := by
  classical
  let f := fun L => simultaneous F g L (c L) (X L) (Q L) (σ L) (u L)
  let t := fun L => σ L - 72 * 8
  let good := E.filter fun L => f L < t L
  have hn : ppm * N ≤ 1000000 * (2 * W.card + good.card) :=
    pass_count E f t W.card N scale ppm pos divide mass
  refine ⟨good \ beside W, sdiff_subset.trans (filter_subset _ _), ?_, ?_⟩
  · have := le_card_sdiff (beside W) good
    have := beside_card W
    omega
  intro L hL
  obtain ⟨hg, hm⟩ := mem_sdiff.mp hL
  obtain ⟨he, hs⟩ := mem_filter.mp hg
  apply centre_of_score F g L (c L) (X L) (Q L) (σ L) (u L) (start L he) _ hs
  intro s hr
  apply card_pos.mpr
  apply nonempty_iff_ne_empty.mpr
  intro e
  exact hm (beside_of_change W (repaired hr).1
    (wins (change L s) ((change_root L s).trans (fixed L he)) e))

/-- Starting with any cost-one repair, take a cheapest repair avoiding
its new failure. At least eighteen choices of a third move remain. -/
theorem three_repairs (L : Layout V) (c : C) (X : Finset Block)
    (h : Centre F 36 L c X)
    {s : Move} (hs : s ∈ cheap (repairs F L c X) (after F L)) :
    ∃ t ∈ repairs F L c X, (after F L t).card ≤ 2 ∧
      Disjoint (after F L s) (after F L t) ∧
      ∃ U ⊆ repairs F L c X, 18 ≤ U.card ∧
        ((after F L t).card = 2 → 36 ≤ U.card) ∧
        ∀ v ∈ U, (after F L v).card ≤ 2 ∧ Disjoint (after F L s) (after F L v) ∧
          Disjoint (after F L t) (after F L v) := by
  let R := repairs F L c X
  have hp := h.2.1
  have hpair := h.2.2.1
  obtain ⟨hr, hc⟩ := mem_filter.mp hs
  obtain ⟨d, hd⟩ := card_eq_one.mp hc
  have ne : d ≠ c := by
    intro e
    exact (repaired hr).2 (by simp [hd, e])
  have ample : 36 ≤ (keep R (after F L) d 1).card + (keep R (after F L) d 2).card :=
    saving hp d (by have := hpair d c ne; omega)
  have live : (keep R (after F L) d 2).Nonempty := by
    have := card_le_card (keep_mono R (after F L) d)
    exact card_pos.mp (by omega)
  obtain ⟨t, ht, hmin⟩ := exists_min_image _ (fun v => (after F L v).card) live
  obtain ⟨U, hU, hn, htwo, dis⟩ := further hpair hp ht hmin
  obtain ⟨htr, htd, htc⟩ := mem_filter.mp ht
  rw [hd]
  refine ⟨t, htr, htc, disjoint_singleton_left.mpr htd, U, ?_, by omega, htwo, ?_⟩
  · exact hU.trans (filter_subset _ _)
  intro v hv
  obtain ⟨_, he, hue⟩ := mem_filter.mp (hU hv)
  exact ⟨hue, disjoint_singleton_left.mpr he, dis v hv⟩

end WildExchange
