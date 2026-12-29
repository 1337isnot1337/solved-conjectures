import Conjectures.HouWangSharedNeighbors.Patterns
import Conjectures.HouWangSharedNeighbors.GraphBound
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Families without a linear star: the basic count

For an `r`-uniform family without a linear `(2l+1)`-star, all members but `O(n^(r-3))` consist of a
rich pair and points `v` forming rich triples with it, or of two rich pairs when `r = 4`. For each
`v` the graph `linkG` of these pairs has bounded degree and matching number.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph of rich pairs. -/
def richG (F : Finset (Finset V)) (L : ℕ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ Rich F L {x, y}
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The rich pairs `xy` not adjacent to `v` for which `vxy` is rich. -/
def linkG (F : Finset (Finset V)) (L : ℕ) (v : V) : SimpleGraph V where
  Adj x y := (richG F L).Adj x y ∧ v ≠ x ∧ v ≠ y ∧ ¬ (richG F L).Adj v x ∧ ¬ (richG F L).Adj v y ∧
    Rich F L {v, x, y}
  symm := ⟨fun x y ⟨h, h1, h2, h3, h4, h5⟩ =>
    ⟨h.symm, h2, h1, h4, h3, by rw [pair_comm y x]; exact h5⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable {F : Finset (Finset V)} {L r l : ℕ}

lemma not_rich_singleton (hr : ∀ E ∈ F, E.card = r) (hF : ¬ HasLinStar F (2 * l + 1))
    (hL : (2 * l + 2) * (r + 3) ≤ L) (v : V) : ¬ Rich F L {v} := by
  intro h
  obtain ⟨E, h1, h2⟩ := star_of_rich (j := 2 * l + 1) (fun E hE => (hr E hE).le) v (fun _ => {v})
    (fun _ => h) (fun _ => by simp) (fun _ _ _ => by simp) (fun _ => by simp) ∅
    (by simp only [card_empty]; nlinarith)
  exact hF ⟨v, E, fun i => ⟨(h1 i).1, (h1 i).2.1 (by simp)⟩, h2⟩

/-- Rich neighbours of `v` and disjoint edges of `linkG v` give a star. -/
lemma no_star_split (hr : ∀ E ∈ F, E.card = r) (hF : ¬ HasLinStar F (2 * l + 1))
    (hL : (2 * l + 2) * (r + 3) ≤ L) (v : V) {j : ℕ} (hj : 2 * l + 1 ≤ (nb (richG F L) v).card + j) :
    ¬ HasMatching (linkG F L v) j := by
  rintro ⟨f, g, h1, h2⟩
  obtain ⟨i, j', hij, hi, hj'⟩ : ∃ i j', i + j' = 2 * l + 1 ∧ i ≤ (nb (richG F L) v).card ∧ j' ≤ j :=
    ⟨min (nb (richG F L) v).card (2 * l + 1), 2 * l + 1 - min (nb (richG F L) v).card (2 * l + 1),
      by omega, by omega, by omega⟩
  let e := (nb (richG F L) v).equivFin.symm
  let x : Fin i → V := fun a => e (Fin.castLE hi a)
  have hx : ∀ a, (richG F L).Adj v (x a) := fun a => mem_nb.mp (e (Fin.castLE hi a)).2
  have hxi : ∀ a b, a ≠ b → x a ≠ x b := fun a b hab h =>
    hab (Fin.castLE_injective hi (e.injective (Subtype.ext h)))
  let P : Fin i ⊕ Fin j' → Finset V := Sum.elim (fun a => {v, x a})
    (fun a => {v, f (Fin.castLE hj' a), g (Fin.castLE hj' a)})
  have hv : ∀ s, v ∈ P s := by rintro (a | a) <;> simp [P]
  have hR : ∀ s, Rich F L (P s) := by
    rintro (a | a)
    · exact (hx a).2
    · exact (h1 (Fin.castLE hj' a)).2.2.2.2.2
  have h3 : ∀ s, (P s).card ≤ 3 := by
    rintro (a | a)
    · exact (card_le_two).trans (by norm_num)
    · exact card_le_three
  have hx' : ∀ a b, x a ≠ f b ∧ x a ≠ g b := fun a b =>
    ⟨fun h => (h1 b).2.2.2.1 (h ▸ hx a), fun h => (h1 b).2.2.2.2.1 (h ▸ hx a)⟩
  have hPP : ∀ s s', s ≠ s' → P s ∩ P s' = {v} := by
    have key : ∀ s s', s ≠ s' → ∀ w ∈ P s, w ∈ P s' → w = v := by
      rintro (a | a) (b | b) hab w hw hw' <;>
        simp only [P, Sum.elim_inl, Sum.elim_inr, mem_insert, mem_singleton] at hw hw'
      · rcases hw with h | rfl
        · exact h
        · exact hw'.resolve_right (hxi a b (fun h => hab (by rw [h])))
      · rcases hw with h | rfl
        · exact h
        · rcases hw' with h | h | h
          exacts [h, absurd h (hx' _ _).1, absurd h (hx' _ _).2]
      · rcases hw' with h | rfl
        · exact h
        · rcases hw with h | h | h
          exacts [h, absurd h (hx' _ _).1, absurd h (hx' _ _).2]
      · by_contra hwv
        have hab' : Fin.castLE hj' a ≠ Fin.castLE hj' b := fun h =>
          hab (by rw [Fin.castLE_injective hj' h])
        exact disjoint_left.mp (h2 _ _ hab')
          (by simpa using hw.resolve_left hwv) (by simpa using hw'.resolve_left hwv)
    intro s s' hss; ext w
    rw [mem_inter, mem_singleton]
    exact ⟨fun h => key s s' hss w h.1 h.2, fun h => h ▸ ⟨hv s, hv s'⟩⟩
  let q : Fin (2 * l + 1) ≃ Fin i ⊕ Fin j' := (finCongr hij.symm).trans finSumFinEquiv.symm
  obtain ⟨E, h4, h5⟩ := star_of_rich (j := 2 * l + 1) (fun E hE => (hr E hE).le) v (fun a => P (q a))
    (fun _ => hR _) (fun _ => hv _) (fun a b hab => hPP _ _ (fun h => hab (q.injective h)))
    (fun _ => h3 _) ∅ (by simp only [card_empty]; nlinarith)
  exact hF ⟨v, E, fun a => ⟨(h4 a).1, (h4 a).2.1 (hv _)⟩, h5⟩

lemma richG_deg (hr : ∀ E ∈ F, E.card = r) (hF : ¬ HasLinStar F (2 * l + 1))
    (hL : (2 * l + 2) * (r + 3) ≤ L) (v : V) : (nb (richG F L) v).card ≤ 2 * l := by
  by_contra h
  exact no_star_split hr hF hL v (j := 0) (by omega)
    ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma linkG_le (v : V) : ∀ x y, (linkG F L v).Adj x y → (richG F L).Adj x y := fun _ _ h => h.1

lemma prs_mono {G G' : SimpleGraph V} (h : ∀ x y, G.Adj x y → G'.Adj x y) : prs G ⊆ prs G' := by
  intro P hP
  obtain ⟨x, y, hxy, rfl⟩ := mem_prs.mp hP
  exact pair_mem_prs.mpr (h _ _ hxy)

lemma linkG_deg (hr : ∀ E ∈ F, E.card = r) (hF : ¬ HasLinStar F (2 * l + 1))
    (hL : (2 * l + 2) * (r + 3) ≤ L) (v w : V) : (nb (linkG F L v) w).card ≤ 2 * l :=
  (card_le_card fun _ hx => mem_nb.mpr (linkG_le v _ _ (mem_nb.mp hx))).trans (richG_deg hr hF hL w)

lemma linkG_edges (hr : ∀ E ∈ F, E.card = r) (hF : ¬ HasLinStar F (2 * l + 1))
    (hL : (2 * l + 2) * (r + 3) ≤ L) (hl : 1 ≤ l) (hV : 2 * (2 * l + 1) ≤ Fintype.card V) (v : V) :
    (prs (linkG F L v)).card + 2 * l * (nb (richG F L) v).card ≤ 2 * l * (2 * l) + 2 * l := by
  have hd := richG_deg hr hF hL v
  have h := edge_bound hl (linkG_deg hr hF hL v) (j := 2 * l - (nb (richG F L) v).card) (by omega)
    (no_star_split hr hF hL v (by omega)) (by omega)
  obtain ⟨s, hs⟩ : ∃ s, 2 * l = (nb (richG F L) v).card + s := ⟨_, (Nat.add_sub_cancel' hd).symm⟩
  rw [show 2 * l - (nb (richG F L) v).card = s by omega] at h
  have : 2 * l * (2 * l) = 2 * l * (nb (richG F L) v).card + 2 * l * s := by
    rw [← mul_add, ← hs]
  omega

/-- The points `v` for which `e` is an edge of `linkG v`. -/
def pts (F : Finset (Finset V)) (L : ℕ) (e : Finset V) : Finset V :=
  univ.filter fun v => e ∈ prs (linkG F L v)

lemma sum_pts : ∑ e ∈ prs (richG F L), (pts F L e).card = ∑ v, (prs (linkG F L v)).card := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V))
    (t := prs (richG F L)) (fun v e => e ∈ prs (linkG F L v))
  simp only [bipartiteAbove, bipartiteBelow] at this
  unfold pts; rw [← this]
  refine sum_congr rfl fun v _ => ?_
  congr 1; ext e; rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨prs_mono (linkG_le v) h, h⟩⟩

/-- **The basic count.** -/
theorem card_le_pts (hr : ∀ E ∈ F, E.card = r) (h4 : 4 ≤ r) (hF : ¬ HasLinStar F (2 * l + 1))
    (hL : (2 * l + 2) * (r + 3) ≤ L) :
    F.card ≤ ∑ e ∈ prs (richG F L), (pts F L e).card.choose (r - 2) +
      (if r = 4 then (prs (richG F L)).card.choose 2 else 0) +
      3 * ((2 ^ r * (L + 2 * l)) ^ 3 * Fintype.card V ^ (r - 3)) := by
  let c : Finset V → Finset V := fun P => cover F L P ∪
    if h : ∃ x, P = {x} then nb (richG F L) h.choose else ∅
  have hcc : ∀ P, (c P).card ≤ L + 2 * l := by
    intro P
    refine (card_union_le _ _).trans (Nat.add_le_add (cover_card _ _ _) ?_)
    split_ifs
    · exact richG_deg hr hF hL _
    · simp
  have hcov : ∀ P, cover F L P ⊆ c P := fun P => subset_union_left
  have hN : ∀ x y, x ≠ y → Rich F L {x, y} → y ∈ c {x} := by
    intro x y hxy h
    refine mem_union_right _ ?_
    have hex : ∃ z, ({x} : Finset V) = {z} := ⟨x, rfl⟩
    rw [dite_eq_left hex, ← singleton_injective hex.choose_spec]
    exact mem_nb.mpr ⟨hxy, h⟩
  let bad : ℕ → Finset (Finset V) := fun i => F.filter fun E =>
    ∃ S ⊆ E, S.card = i ∧ i + 3 ≤ (cl c E S).card
  have hbad : ∀ i, (bad i).card ≤ (2 ^ r * (L + 2 * l)) ^ 3 * Fintype.card V ^ (r - 3) := fun i =>
    card_gain_all hcc (bad i) (fun E hE => hr E (mem_filter.mp hE).1) fun E hE =>
      (mem_filter.mp hE).2
  let F₁ := (prs (richG F L)).biUnion fun e =>
    (powersetCard (r - 2) (pts F L e)).image fun Z => e ∪ Z
  let F₂ : Finset (Finset V) := if r = 4 then
    (powersetCard 2 (prs (richG F L))).image fun q => q.biUnion id else ∅
  have hsub : F ⊆ F₁ ∪ F₂ ∪ (bad 1 ∪ bad 2 ∪ bad 3) := by
    intro E hE
    by_cases hb : E ∈ bad 1 ∪ bad 2 ∪ bad 3
    · exact mem_union_right _ hb
    refine mem_union_left _ ?_
    have hgood : ∀ S ⊆ E, 1 ≤ S.card → S.card ≤ 3 → (cl c E S).card < S.card + 3 := by
      intro S hS h1 h3
      by_contra hcon; push Not at hcon
      have : E ∈ bad S.card := mem_filter.mpr ⟨hE, S, hS, rfl, hcon⟩
      apply hb
      simp only [mem_union]
      obtain h | h | h : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
      all_goals rw [h] at this; tauto
    rcases rich_pair_pattern hcov hE (by rw [hr E hE]; exact h4) hN
      (fun v _ => not_rich_singleton hr hF hL v) hgood with
      ⟨x, hx, y, hy, hxy, hR, hall⟩ | ⟨h4', x, y, u, v, hxy, huv, hR, hR', hEe⟩
    · refine mem_union_left _ (mem_biUnion.mpr ⟨{x, y}, pair_mem_prs.mpr ⟨hxy, hR⟩,
        mem_image.mpr ⟨E \ {x, y}, mem_powersetCard.mpr ⟨fun v hv => ?_, ?_⟩, ?_⟩⟩)
      · simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hv
        obtain ⟨h1, h2, h3⟩ := hall v hv.1 hv.2.1 hv.2.2
        refine mem_filter.mpr ⟨mem_univ _, pair_mem_prs.mpr ⟨⟨hxy, hR⟩, hv.2.1, hv.2.2, ?_, ?_, h1⟩⟩
        · exact fun h => h2 (by rw [pair_comm]; exact h.2)
        · exact fun h => h3 (by rw [pair_comm]; exact h.2)
      · have : ({x, y} : Finset V) ⊆ E := insert_subset hx (singleton_subset_iff.mpr hy)
        rw [card_sdiff_of_subset this, hr E hE, card_pair hxy]
      · exact union_sdiff_of_subset (insert_subset hx (singleton_subset_iff.mpr hy))
    · refine mem_union_right _ ?_
      have hr4 : r = 4 := by rw [← hr E hE]; exact h4'
      simp only [F₂, hr4, ↓reduceIte]
      refine mem_image.mpr ⟨{{x, y}, {u, v}}, mem_powersetCard.mpr ⟨?_, card_pair ?_⟩, ?_⟩
      · refine insert_subset (pair_mem_prs.mpr ⟨hxy, hR⟩) (singleton_subset_iff.mpr
          (pair_mem_prs.mpr ⟨huv, hR'⟩))
      · intro h; rw [hEe, h, union_self, card_pair huv] at h4'; omega
      · rw [hEe]; simp
  have c1 : F₁.card ≤ ∑ e ∈ prs (richG F L), (pts F L e).card.choose (r - 2) := by
    refine card_biUnion_le.trans (sum_le_sum fun e _ => ?_)
    rw [← card_powersetCard]; exact card_image_le
  have c2 : F₂.card ≤ if r = 4 then (prs (richG F L)).card.choose 2 else 0 := by
    simp only [F₂]
    split_ifs
    · rw [← card_powersetCard]; exact card_image_le
    · simp
  have h1 := card_le_card hsub
  have h2 := card_union_le (F₁ ∪ F₂) (bad 1 ∪ bad 2 ∪ bad 3)
  have h3 := card_union_le F₁ F₂
  have h5 := card_union_le (bad 1 ∪ bad 2) (bad 3)
  have h6 := card_union_le (bad 1) (bad 2)
  have := hbad 1
  have := hbad 2
  have := hbad 3
  omega

end

end HouWangSharedNeighbors
