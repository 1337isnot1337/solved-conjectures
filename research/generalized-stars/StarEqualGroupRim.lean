import StarEqualGroupDefs

/-!
# Tightness of the eight available incidences on the rim

At order ten six further four-sets force all four single choices.
All remaining four-sets have two points on the rim, and each rim
point occurs in exactly one remaining four-set.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {X M : Finset (Finset A)} {W Z : Finset A}

private theorem rim_sum (X : Finset (Finset A)) (W : Finset A) :
    (∑ F ∈ X, (F ∩ W).card) = ∑ x ∈ W, linkDegree X {x} := by
  simp only [inter_comm (s₂ := W), ← filter_mem_eq_inter, linkDegree,
    singleton_subset_iff, card_filter]
  exact sum_comm

theorem rim_capacity (four : W.card = 4)
    (few : ∀ x ∈ W, linkDegree X {x} ≤ 2) :
    (∑ F ∈ X, (F ∩ W).card) ≤ 8 := by
  rw [rim_sum]
  exact (sum_le_sum few).trans_eq (by simp [four])

private theorem other_two {F : Finset A} (size : F.card = 4) (out : F \ W ⊆ Z)
    (three : Z.card = 3) (other : F ∉ W.image (fun x => insert x Z)) :
    2 ≤ (F ∩ W).card := by
  have part := card_sdiff_add_card_inter F W
  have bound := card_le_card out
  by_contra! small
  have all := eq_of_subset_of_card_le out (by omega)
  obtain ⟨x, hit⟩ := card_eq_one.mp (show (F ∩ W).card = 1 by omega)
  have hx := (mem_inter.mp (show x ∈ F ∩ W by rw [hit]; exact mem_singleton_self _)).2
  apply other
  refine mem_image.mpr ⟨x, hx, ?_⟩
  rw [← singleton_union, union_comm, ← hit, ← all, sdiff_union_inter]

/-- Six four-sets require the four choices using just one rim point.
The remaining two must attain equality at every point. -/
theorem tight_rim (four : W.card = 4) (three : Z.card = 3) (dis : Disjoint W Z)
    (uniform : Uniform X 4) (out : ∀ F ∈ X, F \ W ⊆ Z)
    (few : ∀ x ∈ W, linkDegree X {x} ≤ 2) (many : 6 ≤ X.card) :
    ∃ M ⊆ X, X = W.image (fun x => insert x Z) ∪ M ∧
      M.card = 2 ∧ (∀ F ∈ M, (F ∩ W).card = 2) ∧
      ∀ x ∈ W, linkDegree M {x} = 1 := by
  let J := W.image fun x => insert x Z
  let M := X \ J
  let I := X ∩ J
  have two (F) (h : F ∈ M) : 2 ≤ (F ∩ W).card :=
    other_two (uniform F (mem_sdiff.mp h).1) (out F (mem_sdiff.mp h).1) three (mem_sdiff.mp h).2
  have one (F) (h : F ∈ I) : (F ∩ W).card = 1 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_inter.mp h).2
    rw [single_rim dis hx, card_singleton]
  have bound : (∑ F ∈ M, (F ∩ W).card) + I.card ≤ 8 := by
    have count := rim_capacity four few
    have eq : M ∪ I = X := sdiff_union_inter X J
    have apart : Disjoint M I := disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp h).2 (mem_inter.mp h').2
    rw [← eq, sum_union apart, sum_const_nat one, Nat.mul_one] at count
    exact count
  have low := sum_le_sum two
  rw [sum_const, smul_eq_mul] at low
  have parts : M.card + I.card = X.card := card_sdiff_add_card_inter X J
  have cap : J.card ≤ 4 := card_image_le.trans_eq four
  have inside : I ⊆ J := inter_subset_right
  have inc := card_le_card inside
  have full : I = J := eq_of_subset_of_card_le inside (by omega)
  have jx : J ⊆ X := full ▸ (show I ⊆ X from inter_subset_left)
  have cnt : ∑ F ∈ M, (F ∩ W).card = 4 := by omega
  refine ⟨M, sdiff_subset, (union_sdiff_of_subset jx).symm, by omega, ?_, ?_⟩
  · have equal := (sum_eq_sum_iff_of_le two).mp (by rw [sum_const, smul_eq_mul]; omega)
    exact fun F h => (equal F h).symm
  have atMost (x) (hx : x ∈ W) : linkDegree M {x} ≤ 1 := by
    have j : insert x Z ∈ J := mem_image_of_mem _ hx
    have missing : insert x Z ∉ M.filter ({x} ⊆ ·) :=
      fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 j
    have sub : insert (insert x Z) (M.filter ({x} ⊆ ·)) ⊆ X.filter ({x} ⊆ ·) :=
      insert_subset (mem_filter.mpr ⟨jx j, singleton_subset_iff.mpr (mem_insert_self ..)⟩)
        (filter_subset_filter _ sdiff_subset)
    have h := (card_le_card sub).trans (few x hx)
    rw [card_insert_of_notMem missing] at h
    unfold linkDegree
    omega
  exact (sum_eq_sum_iff_of_le atMost).mp (by rw [← rim_sum, cnt]; simp [four])

end Stars.Eleven
