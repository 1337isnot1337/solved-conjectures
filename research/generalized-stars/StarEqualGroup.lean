import StarEqualGroupRim

/-!
# The degree-eleven equality case with a pair of complete five-sets

The two sides share a triple and give ten possible four-sets. Four
points of clique degree at most six save eight incidences in the
average-degree argument of StarElevenAverage. Equality leaves orders
nine through eleven. Counting the four-sets on the rim forces order
ten and determines the remaining six members.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H X : Finset (Finset A)} {V L R W Z : Finset A}

private theorem group_order (s : Setup E H V) (g : Group H V L R)
    (cap : ∀ x ∈ V, linkDegree E {x} ≤ 8) (low : ∀ x ∈ rim L R, linkDegree E {x} ≤ 6)
    (eq : E.card = rounded V.card 6 4) : V.card = 9 ∨ V.card = 10 ∨ V.card = 11 := by
  have total : (∑ x ∈ V, linkDegree E {x}) = E.card * 4 := by
    have h := sum_linkDegree_on s.uniform 1 V s.inside
    rw [powersetCard_one, sum_map, Nat.choose_one_right] at h
    exact h
  have seven : 7 ≤ V.card := g.seven.symm.trans_le (card_le_card (union_subset g.left g.right))
  have row (x) (hx : x ∈ V) :
      linkDegree E {x} + (if x ∈ rim L R then 2 else 0) ≤ 8 := by
    split
    · exact Nat.add_le_add_right (low x ‹_›) 2
    exact cap x hx
  have inc := sum_le_sum row
  have rimSub : rim L R ⊆ V := sdiff_subset.trans (union_subset g.left g.right)
  rw [sum_add_distrib, total, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr rimSub, sum_const_nat (m := 2) (fun _ _ => rfl), g.four,
    sum_const_nat (m := 8) (fun _ _ => rfl)] at inc
  have residues : ∀ b : Fin 6, 8 * b.val ≤ 28 + 4 * b.val.choose 4 := by decide
  have slack := residues ⟨V.card % 6, Nat.mod_lt _ (by decide)⟩
  dsimp only at slack
  unfold rounded at eq
  rw [show Nat.choose 6 4 = 15 by decide] at eq
  omega

private theorem small_outside (uniform : Uniform X 4) (out : ∀ F ∈ X, F \ W ⊆ Z)
    (small : Z.card = 2) (budget : (∑ F ∈ X, (F ∩ W).card) ≤ 8) : X.card ≤ 4 := by
  have two (F) (h : F ∈ X) : 2 ≤ (F ∩ W).card := by
    have size := card_sdiff_add_card_inter F W
    have := card_le_card (out F h)
    rw [uniform F h] at size
    omega
  have le := (sum_le_sum two).trans budget
  rw [sum_const, smul_eq_mul] at le
  omega

private theorem large_outside (uniform : Uniform X 4) (out : ∀ F ∈ X, F \ W ⊆ Z)
    (size : Z.card = 4) (budget : (∑ F ∈ X, (F ∩ W).card) ≤ 8) : X.card ≤ 9 := by
  have row (F) (h : F ∈ X) : 1 ≤ (F ∩ W).card + (if F ⊆ Z then 1 else 0) := by
    split
    · omega
    next no =>
      obtain ⟨x, xf, nz⟩ := not_subset.mp no
      have xw : x ∈ W := by
        by_contra hx
        exact nz (out F h (mem_sdiff.mpr ⟨xf, hx⟩))
      have pos := card_pos.mpr (show (F ∩ W).Nonempty from ⟨x, mem_inter.mpr ⟨xf, xw⟩⟩)
      omega
  have sub : (X.filter (· ⊆ Z)) ⊆ powersetCard 4 Z := fun F h =>
    mem_powersetCard.mpr ⟨(mem_filter.mp h).2, uniform F (mem_filter.mp h).1⟩
  have atMost := card_le_card sub
  rw [card_powersetCard, size, Nat.choose_self] at atMost
  have h := sum_le_sum row
  rw [sum_const, smul_eq_mul, Nat.mul_one, sum_add_distrib, ← card_filter] at h
  omega

/-- A group in an equality family with clique degrees at most eight forces
exactly ten vertices, with a matching on the four points of the rim. -/
theorem group_equality (s : Setup E H V) (g : Group H V L R)
    (cap : ∀ x ∈ V, linkDegree E {x} ≤ 8) (eq : E.card = rounded V.card 6 4) :
    V.card = 10 ∧ ∃ M : Finset (Finset A), Matched V L R M ∧ E = groupFamily V L R M := by
  obtain ⟨apart, few, low⟩ := group_rim s g
  let X := extra E L R
  let W := rim L R
  let Z := V \ (L ∪ R)
  have uniform : Uniform X 4 := fun F h => s.uniform F (mem_filter.mp h).1
  have out : ∀ F ∈ X, F \ W ⊆ Z := by
    intro F hf x hx
    obtain ⟨xf, away⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨s.inside F (mem_filter.mp hf).1 xf,
      fun inU => away (mem_sdiff.mpr ⟨inU, disjoint_left.mp (apart F hf) xf⟩)⟩
  have cover : E ⊆ (powersetCard 4 L ∪ powersetCard 4 R) ∪ X := by
    intro F hf
    by_cases hl : F ⊆ L
    · exact mem_union_left _ (mem_union_left _ (mem_powersetCard.mpr ⟨hl, s.uniform F hf⟩))
    by_cases hr : F ⊆ R
    · exact mem_union_left _ (mem_union_right _ (mem_powersetCard.mpr ⟨hr, s.uniform F hf⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hf, hl, hr⟩)
  have total := (card_le_card cover).trans (card_union_le _ _)
  rw [g.ten] at total
  have budget : (∑ F ∈ X, (F ∩ W).card) ≤ 8 := rim_capacity g.four few
  have ten : V.card = 10 := by
    rcases group_order s g cap low eq with nine | ten | eleven
    · have bound := small_outside uniform out (by unfold Z; rw [g.outsideSize, nine]) budget
      rw [nine, show rounded 9 6 4 = 15 by decide] at eq
      omega
    · exact ten
    have bound := large_outside uniform out (by unfold Z; rw [g.outsideSize, eleven]) budget
    rw [eleven, show rounded 11 6 4 = 20 by decide] at eq
    omega
  rw [ten, show rounded 10 6 4 = 16 by decide] at eq
  have three : Z.card = 3 := by unfold Z; rw [g.outsideSize, ten]
  obtain ⟨M, sub, sets, size, two, degree⟩ := tight_rim g.four three (rim_outside_disjoint V L R)
    uniform out few (by omega : 6 ≤ X.card)
  have m : Matched V L R M := ⟨size, fun F h => ⟨uniform _ (sub h),
    s.inside _ (mem_filter.mp (sub h)).1, apart _ (sub h), two _ h⟩, degree⟩
  refine ⟨ten, M, m, eq_of_subset_of_card_le ?_ ((groupFamily_card g ten m).trans_le eq.ge)⟩
  rw [sets] at cover
  unfold groupFamily
  rw [union_assoc]
  exact cover

end Stars.Eleven
