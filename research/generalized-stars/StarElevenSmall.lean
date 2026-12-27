import StarElevenBase

/-!
# Seven-point groups at orders nine and ten

Outside the two five-sets, each further four-set must meet their rim.
A four-set using only one rim point also uses three outsiders.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V L R : Finset A}

/-- Charge two incidences per four-set, allowing one missing incidence for
each choice of a rim point and a triple of outsiders. -/
private theorem rim_incidences {X : Finset (Finset A)} {W Z : Finset A}
    (uniform : Uniform X 4) (outside : ∀ F ∈ X, F \ W ⊆ Z) (small : Z.card ≤ 3)
    (few : ∀ x ∈ W, linkDegree X {x} ≤ 2) :
    2 * X.card ≤ W.card * 2 + Z.card.choose 3 * W.card := by
  have singles : (X.filter fun F => (F ∩ W).card = 1).card ≤ Z.card.choose 3 * W.card := by
    let choices (T : Finset A) := W.image fun x => insert x T
    have sub : (X.filter fun F => (F ∩ W).card = 1) ⊆ (powersetCard 3 Z).biUnion choices := by
      intro F hf
      obtain ⟨mem, one⟩ := mem_filter.mp hf
      have count := card_sdiff_add_card_inter F W
      rw [uniform F mem, one] at count
      obtain ⟨x, hx⟩ := card_eq_one.mp one
      have xw := (mem_inter.mp (show x ∈ F ∩ W by rw [hx]; exact mem_singleton_self _)).2
      refine mem_biUnion.mpr ⟨F \ W, mem_powersetCard.mpr ⟨outside F mem, by omega⟩,
        mem_image.mpr ⟨x, xw, ?_⟩⟩
      rw [← singleton_union, union_comm, ← hx, sdiff_union_inter]
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _ ∈ powersetCard 3 Z, W.card := sum_le_sum fun _ _ => card_image_le
      _ = _ := by simp
  have incidences : (∑ F ∈ X, (F ∩ W).card) ≤ W.card * 2 := by
    calc
      _ = ∑ x ∈ W, linkDegree X {x} := by
        simp only [inter_comm (s₂ := W), ← filter_mem_eq_inter, linkDegree,
          singleton_subset_iff, card_filter]
        exact sum_comm
      _ ≤ ∑ _ ∈ W, (2 : ℕ) := sum_le_sum few
      _ = _ := by simp
  refine le_trans ?_ (Nat.add_le_add incidences singles)
  rw [card_filter, ← sum_add_distrib, show 2 * X.card = ∑ _ ∈ X, (2 : ℕ) by simp [mul_comm]]
  refine sum_le_sum fun F hf => ?_
  have cnt := card_sdiff_add_card_inter F W
  have fewOut := (card_le_card (outside F hf)).trans small
  rw [uniform F hf] at cnt
  split <;> omega

/-- The ten four-sets inside the two five-sets, together with all possible
further four-sets, fit the rounded bound at the two exceptional orders. -/
theorem small_group (s : Setup E H V) (g : Group H V L R)
    (size : V.card = 9 ∨ V.card = 10)
    (apart : ∀ F ∈ extra E L R, Disjoint F (L ∩ R))
    (few : ∀ x ∈ rim L R, linkDegree (extra E L R) {x} ≤ 2) :
    E.card ≤ rounded V.card 6 4 := by
  have cover : E ⊆ (powersetCard 4 L ∪ powersetCard 4 R) ∪ extra E L R := by
    intro F hf
    by_cases hl : F ⊆ L
    · exact mem_union_left _ (mem_union_left _ (mem_powersetCard.mpr ⟨hl, s.uniform F hf⟩))
    by_cases hr : F ⊆ R
    · exact mem_union_left _ (mem_union_right _ (mem_powersetCard.mpr ⟨hr, s.uniform F hf⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hf, hl, hr⟩)
  have total := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_powersetCard, card_powersetCard, g.fiveL, g.fiveR,
    show (5 : ℕ).choose 4 = 5 by decide] at total
  have seven : (L ∪ R).card = 7 := by
    have h := card_union_add_card_inter L R
    rw [g.fiveL, g.fiveR, g.three] at h
    omega
  have four : (rim L R).card = 4 := by
    rw [rim, card_sdiff_of_subset (inter_subset_left.trans subset_union_left), seven, g.three]
  have out := card_sdiff_of_subset (union_subset g.left g.right)
  rw [seven] at out
  have sub : ∀ F ∈ extra E L R, F \ rim L R ⊆ V \ (L ∪ R) := by
    intro F hf x hx
    obtain ⟨xf, away⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨s.inside F (mem_filter.mp hf).1 xf,
      fun inU => away (mem_sdiff.mpr ⟨inU, disjoint_left.mp (apart F hf) xf⟩)⟩
  have bound := rim_incidences (X := extra E L R) (fun F h => s.uniform F (mem_filter.mp h).1)
    sub (by omega) few
  rw [four, out] at bound
  rcases size with nine | ten
  · rw [nine, show rounded 9 6 4 = 15 by decide]
    rw [nine, show ((9 : ℕ) - 7).choose 3 = 0 by decide] at bound
    omega
  · rw [ten, show rounded 10 6 4 = 16 by decide]
    rw [ten, show ((10 : ℕ) - 7).choose 3 = 1 by decide] at bound
    omega

end Stars.Eleven
