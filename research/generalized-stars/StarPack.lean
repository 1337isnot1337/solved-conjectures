import StarCounts

/-! # Greedy packing with a separate budget for each vertex class -/

namespace Stars
open Finset

variable {A : Type*} {r : ℕ}

/-- The vertices of U assigned to coordinate y. -/
def layer (c : A → Fin r) (y : Fin r) (U : Finset A) : Finset A :=
  U.filter fun u => c u = y

/-- Pack m disjoint child subtrees. After j choices, class y contains
at most j times its individual budget. For a single child the exclusion
set is empty, so no branching estimate is needed. -/
theorem layer_pack [DecidableEq A] (c : A → Fin r) (p : A × Finset A → Prop)
    (m : ℕ) (b : Fin r → ℕ)
    (take : ∀ B : Finset A, (∀ y, (layer c y B).card ≤ m * b y) → (1 < m ∨ B = ∅) →
      ∃ u, p u ∧ (∀ y, (layer c y (used u)).card ≤ b y) ∧ Disjoint (used u) B) :
    ∃ C : Finset (A × Finset A), C.card = m ∧ (∀ u ∈ C, p u) ∧
      (↑C : Set (A × Finset A)).PairwiseDisjoint used ∧
      ∀ y, (layer c y (C.biUnion used)).card ≤ m * b y := by
  suffices build : ∀ j ≤ m, ∃ C : Finset (A × Finset A), C.card = j ∧
      (∀ u ∈ C, p u) ∧ (↑C : Set (A × Finset A)).PairwiseDisjoint used ∧
      ∀ y, (layer c y (C.biUnion used)).card ≤ j * b y from build m le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨∅, by simp [layer]⟩
  | succ j ih =>
    intro hj
    obtain ⟨C, count, good, apart, bound⟩ := ih (by omega)
    have first : 1 < m ∨ C.biUnion used = ∅ := by
      by_cases split : 1 < m
      · exact Or.inl split
      have empty : C = ∅ := card_eq_zero.mp (by omega)
      simp [empty]
    obtain ⟨u, hu, small, out⟩ := take (C.biUnion used)
      (fun y => (bound y).trans (Nat.mul_le_mul_right (b y) (by omega))) first
    have sep (v) (hv : v ∈ C) : Disjoint (used u) (used v) :=
      out.mono_right (subset_biUnion_of_mem used hv)
    have fresh : u ∉ C := by
      intro h
      have mem : u.1 ∈ used u := mem_insert_self _ _
      exact disjoint_left.mp (sep u h) mem mem
    refine ⟨insert u C, by rw [card_insert_of_notMem fresh, count], ?_, ?_, ?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hu
      exact good v hv
    · rw [coe_insert]
      exact apart.insert fun v hv _ => sep v hv
    · intro y
      rw [biUnion_insert, layer, filter_union, Nat.succ_mul, Nat.add_comm (j * b y)]
      exact (card_union_le _ _).trans (Nat.add_le_add (small y) (bound y))

end Stars

/-! # Removing used labels with a separate allowance at each level -/

namespace Stars
open Finset

/-- At a later coordinate y only the used vertices of colour y can occur.
Cancel the interval product at that coordinate before summing the losses. -/
theorem level_remove_used {r i C k : ℕ} {A : Type*} [DecidableEq A]
    {R X : Finset (Fin r → A)} {x : Fin r → A} {l : List (Fin r)}
    {d : ℕ → ℕ} {B : Finset A} (c : A → Fin r) (partite : ∀ z ∈ R, ∀ y, c (z y) = y)
    (nd : l.Nodup) (lt : i < r)
    (sub : X ⊆ fiber R (l.take i).toFinset x) (good : ∀ z ∈ X, LevelWorks R d C l z)
    (large : (k+1)*r*(fiber R (l.take i).toFinset x).card < C*X.card)
    (unused : B = ∅ ∨ (1 ≤ i ∧ 1 < d i ∧ ∀ y ∈ l.drop i,
      (layer c y B).card ≤ blockProduct d i (l.idxOf y + 1))) :
    ∃ Y ⊆ X, (∀ z ∈ Y, ∀ j ∈ l.drop i, z j ∉ B) ∧
      k*r*(fiber R (l.take i).toFinset x).card < C*Y.card := by
  by_cases empty : B = ∅
  · refine ⟨X, Subset.rfl, by simp [empty], ?_⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ k))) large
  obtain ⟨hi, branch, size⟩ := unused.resolve_left empty
  let F := fiber R (l.take i).toFinset x
  let D := (l.drop i).toFinset
  let slice (y : Fin r) (u : A) := X.filter fun z => z y = u
  let bad (y : Fin r) := (layer c y B).biUnion (slice y)
  have cost (y) (hy : y ∈ D) : C * (bad y).card ≤ F.card := by
    have later := List.mem_toFinset.mp hy
    let Q := blockProduct d i (l.idxOf y + 1)
    have bound : (layer c y B).card ≤ Q := size y later
    rcases (layer c y B).eq_empty_or_nonempty with h | ne
    · simp [bad, h]
    have pos : 0 < Q := (card_pos.mpr ne).trans_le bound
    have single (u : A) : C * Q * (slice y u).card ≤ F.card := by
      rcases (slice y u).eq_empty_or_nonempty with h | ⟨z,hz⟩
      · simp [h]
      obtain ⟨hz,eq⟩ := mem_filter.mp hz
      have h := good z hz i hi lt branch y later
      dsimp only at h
      rw [← fiber_eq R (mem_fiber.mp (sub hz)).2, eq] at h
      exact le_trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))) h
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = C * Q * (bad y).card := by ac_rfl
      _ ≤ C * Q * ∑ u ∈ layer c y B, (slice y u).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ u ∈ layer c y B, C * Q * (slice y u).card := mul_sum _ _ _
      _ ≤ ∑ _u ∈ layer c y B, F.card := sum_le_sum fun u _ => single u
      _ = (layer c y B).card * F.card := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ bound
  have loss : C * (D.biUnion bad).card ≤ r * F.card := calc
    _ ≤ C * ∑ y ∈ D, (bad y).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ y ∈ D, C * (bad y).card := mul_sum _ _ _
    _ ≤ ∑ _y ∈ D, F.card := sum_le_sum cost
    _ = D.card * F.card := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := by
      have hdrop := nd.sublist (List.drop_sublist i l)
      apply Nat.mul_le_mul_right
      simpa only [D, List.toFinset_card_of_nodup hdrop, Fintype.card_fin] using hdrop.length_le_card
  refine ⟨X \ D.biUnion bad, sdiff_subset, ?_, ?_⟩
  · intro z hz j hj used
    obtain ⟨mem,avoid⟩ := mem_sdiff.mp hz
    have colour := partite z (mem_fiber.mp (sub mem)).1 j
    exact avoid (mem_biUnion.mpr ⟨j, List.mem_toFinset.mpr hj,
      mem_biUnion.mpr ⟨z j, mem_filter.mpr ⟨used, colour⟩, mem_filter.mpr ⟨mem, rfl⟩⟩⟩)
  · have inside : D.biUnion bad ⊆ X :=
      biUnion_subset.mpr fun _ _ => biUnion_subset.mpr fun _ _ => filter_subset _ _
    rw [Nat.add_mul, one_mul, Nat.add_mul, ← card_sdiff_add_card_eq_card inside, Nat.mul_add]
      at large
    exact Nat.lt_of_add_lt_add_right (large.trans_le (Nat.add_le_add_left loss _))

end Stars
