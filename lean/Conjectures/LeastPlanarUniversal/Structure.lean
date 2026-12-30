import Conjectures.LeastPlanarUniversal.Split
import Conjectures.LeastPlanarUniversal.TubePlanar
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The structure of partial tubes (Lemma 3)

`partialTube s n` is the partial tube after `n` steps, as a graph on `Fin (5 + n)`.

* `planar_partialTube`, `card_edges_partialTube`, `connected_partialTube_compl`: Lemma 3(1), without the
  part on faces, which is in the file `Faces`.
* `not_adj_opposite`: Lemma 3(2).
* `connected_compl_triangle`: Lemma 3(3).
* `later_vertices`: Lemma 3(4).
-/

namespace LeastPlanarUniversal

open SimpleGraph Finset

variable {s : ℕ → Fin 4}

/-- The partial tube after `n` steps. -/
def partialTube (s : ℕ → Fin 4) (n : ℕ) : SimpleGraph (Fin (5 + n)) := (tube s).comap Fin.val

theorem planar_partialTube (s : ℕ → Fin 4) (n : ℕ) : Planar (partialTube s n) := fun _ =>
  (isPlanar_tube s).of_isContained
    ⟨⟨⟨fun x => x.1.1, fun h => h⟩, fun _ _ h => Subtype.ext (Fin.ext h)⟩⟩

/-! ## The number of edges -/

lemma inc_range (s : ℕ → Fin 4) (n : ℕ) :
    inc (tube s) (range (5 + n)) (range (5 + n)) = 6 * n + 16 := by
  induction n with
  | zero =>
    classical
    have h : ∑ x ∈ range 5, ((range 5).filter fun y => wheelAdj x y = true).card = 16 := by
      decide +kernel
    rw [Nat.mul_zero, Nat.zero_add, ← h]
    unfold inc
    refine sum_congr rfl fun x hx => ?_
    unfold deg
    congr 1
    exact filter_congr fun y hy => wheelAdj_iff (mem_range.1 hx) (mem_range.1 hy)
  | succ n ih =>
    have h : range (5 + (n + 1)) = range (5 + n) ∪ {5 + n} := by
      ext x
      simp only [mem_range, mem_union, mem_singleton]
      omega
    have hd : Disjoint (range (5 + n)) {5 + n} := by simp
    have h3 := deg_part_add_rest (s := s) (k := n) (X := ∅)
    have e1 : part n ∅ = ∅ := by ext x; simp [mem_part]
    have e2 : rest n ∅ = range (5 + n) := by ext x; simp [mem_rest]
    rw [e1, e2] at h3
    have h0 : deg (tube s) (5 + n) ∅ = 0 := by simp [deg]
    rw [h, inc_union_self hd, inc_comm (range (5 + n)) {5 + n}, inc_singleton_left, inc_singleton_self,
      ih]
    omega

/-- A partial tube with `m` vertices has `3 m - 7` edges. -/
theorem card_edges_partialTube (s : ℕ → Fin 4) (n : ℕ) :
    Nat.card (partialTube s n).edgeSet + 7 = 3 * (5 + n) := by
  classical
  have h1 := (partialTube s n).sum_degrees_eq_twice_card_edges
  have h2 : ∑ x, (partialTube s n).degree x = inc (tube s) (range (5 + n)) (range (5 + n)) := by
    unfold inc
    rw [← Fin.sum_univ_eq_sum_range (fun x => deg (tube s) x (range (5 + n)))]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_neighborFinset_eq_degree, deg]
    refine card_bij (fun y _ => y.1) (fun y hy => ?_) (fun y _ z _ h => Fin.ext h) fun y hy => ?_
    · rw [mem_neighborFinset] at hy
      exact mem_filter.2 ⟨mem_range.2 y.2, hy⟩
    · obtain ⟨hy, h⟩ := mem_filter.1 hy
      exact ⟨⟨y, mem_range.1 hy⟩, by rw [mem_neighborFinset]; exact h, rfl⟩
  rw [h2, inc_range] at h1
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  omega

/-! ## Opposite rim vertices -/

/-- **Lemma 3(2).** Vertices that are opposite on the rim at some moment are not adjacent. -/
theorem not_adj_opposite (s : ℕ → Fin 4) (k : ℕ) (i : Fin 4) :
    ¬ (tube s).Adj (rim s k i) (rim s k (i + 2)) := by
  induction k with
  | zero =>
    simp only [rim]
    rw [wheelAdj_iff (by omega) (by omega)]
    revert i
    decide
  | succ k ih =>
    by_cases h1 : i = s k
    · have h2 : i + 2 ≠ s k := by omega
      rw [rim_succ_of_ne h2, h1, rim_succ_self, adj_new_iff (rim_lt _ _ _)]
      rintro ⟨j, hj, h⟩
      exact hj (rim_injective s k h).symm
    by_cases h2 : i + 2 = s k
    · rw [rim_succ_of_ne h1, h2, rim_succ_self, adj_comm, adj_new_iff (rim_lt _ _ _)]
      rintro ⟨j, hj, h⟩
      have := rim_injective s k h
      omega
    · rw [rim_succ_of_ne h1, rim_succ_of_ne h2]
      exact ih

/-! ## Connectivity -/

/-- The vertices smaller than `5 + n` that are not in `T`. -/
def without (n : ℕ) (T : Finset ℕ) : Set ℕ := {x | x < 5 + n ∧ x ∉ T}

lemma without_succ_of_mem {n : ℕ} {T : Finset ℕ} (h : 5 + n ∈ T) :
    without (n + 1) T = without n (T.erase (5 + n)) := by
  ext x
  simp only [without, Set.mem_ofPred_eq, mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    have : x ≠ 5 + n := by rintro rfl; exact h2 h
    exact ⟨by omega, fun h => h2 h.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, fun h => h2 ⟨by omega, h⟩⟩

lemma without_succ_of_notMem {n : ℕ} {T : Finset ℕ} (h : 5 + n ∉ T) :
    without (n + 1) T = insert (5 + n) (without n T) := by
  ext x
  simp only [without, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hx : x = 5 + n
    exacts [.inl hx, .inr ⟨by omega, h2⟩]
  · rintro (rfl | ⟨h1, h2⟩)
    exacts [⟨by omega, h⟩, ⟨by omega, h2⟩]

/-- Two or three consecutive rim vertices of the wheel induce a connected graph. -/
lemma connected_two (i : Fin 4) : ((tube s).induce {(i : ℕ), ((i + 1 : Fin 4) : ℕ)}).Connected :=
  connected_insert (connected_singleton _) rfl (rim_adj s 0 i)

lemma connected_three (i : Fin 4) :
    ((tube s).induce {(i : ℕ), ((i + 1 : Fin 4) : ℕ), ((i + 1 + 1 : Fin 4) : ℕ)}).Connected :=
  connected_insert (connected_two _) (.inl rfl) (rim_adj s 0 i)

lemma hub_adj (i : Fin 4) : (tube s).Adj 4 (i : ℕ) := by
  have hi : (i : ℕ) < 4 := i.2
  exact (tube_adj_base (by omega) (by omega)).2 (.inr ⟨hi, .inl rfl⟩)

lemma mem_without_zero {T : Finset ℕ} {x : ℕ} :
    x ∈ without 0 T ↔ (x = 4 ∨ ∃ i : Fin 4, x = i) ∧ x ∉ T := by
  refine and_congr_left fun _ => ⟨fun h => ?_, ?_⟩
  · by_cases hx : x = 4
    · exact .inl hx
    · exact .inr ⟨⟨x, by omega⟩, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩) <;> omega

lemma connected_wheel_hub {T : Finset ℕ} (h : 4 ∉ T) :
    ((tube s).induce (without 0 T)).Connected := by
  have key : ∀ A : Finset (Fin 4), ((tube s).induce (insert 4 {x | ∃ i ∈ A, x = (i : ℕ)})).Connected := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have : (insert 4 {x | ∃ i ∈ (∅ : Finset (Fin 4)), x = (i : ℕ)} : Set ℕ) = {4} := by
        ext x; simp
      rw [this]
      exact connected_singleton 4
    | insert a A _ ih =>
      have : (insert 4 {x | ∃ i ∈ insert a A, x = (i : ℕ)} : Set ℕ) =
          insert (a : ℕ) (insert 4 {x | ∃ i ∈ A, x = (i : ℕ)}) := by
        ext x
        simp only [mem_insert, exists_eq_or_imp, Set.mem_insert_iff, Set.mem_ofPred_eq]
        tauto
      rw [this]
      exact connected_insert ih (.inl rfl) (hub_adj a).symm
  have h1 : without 0 T = insert 4 {x | ∃ i ∈ univ.filter (fun i : Fin 4 => (i : ℕ) ∉ T), x = (i : ℕ)} := by
    ext x
    rw [mem_without_zero]
    simp only [mem_filter, mem_univ, true_and, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl | ⟨i, rfl⟩, hx⟩
      exacts [.inl rfl, .inr ⟨i, hx, rfl⟩]
    · rintro (rfl | ⟨i, hx, rfl⟩)
      exacts [⟨.inl rfl, h⟩, ⟨.inr ⟨i, rfl⟩, hx⟩]
  rw [h1]
  exact key _

lemma connected_wheel_rim {T : Finset ℕ} (h : 4 ∈ T) {j : Fin 4} (hj : ∀ i ≠ j, (i : ℕ) ∉ T) :
    ((tube s).induce (without 0 T)).Connected := by
  have h1 := connected_three (s := s) (j + 1)
  have hcase : ∀ i : Fin 4, i = j ∨ i = j + 1 ∨ i = j + 1 + 1 ∨ i = j + 1 + 1 + 1 := fun i => by omega
  have hv : ∀ {i : Fin 4}, (i : ℕ) = 4 → False := fun {i} hi => by omega
  by_cases hjT : (j : ℕ) ∈ T
  · have h2 : without 0 T =
        {((j + 1 : Fin 4) : ℕ), ((j + 1 + 1 : Fin 4) : ℕ), ((j + 1 + 1 + 1 : Fin 4) : ℕ)} := by
      ext x
      rw [mem_without_zero]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | ⟨i, rfl⟩, hx⟩
        · exact absurd h hx
        · rcases hcase i with rfl | rfl | rfl | rfl
          exacts [absurd hjT hx, .inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
      · rintro (rfl | rfl | rfl)
        exacts [⟨.inr ⟨_, rfl⟩, hj _ (by omega)⟩, ⟨.inr ⟨_, rfl⟩, hj _ (by omega)⟩,
          ⟨.inr ⟨_, rfl⟩, hj _ (by omega)⟩]
    rwa [h2]
  · have h2 : without 0 T = insert (j : ℕ)
        {((j + 1 : Fin 4) : ℕ), ((j + 1 + 1 : Fin 4) : ℕ), ((j + 1 + 1 + 1 : Fin 4) : ℕ)} := by
      ext x
      rw [mem_without_zero]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | ⟨i, rfl⟩, hx⟩
        · exact absurd h hx
        · rcases hcase i with rfl | rfl | rfl | rfl
          exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]
      · rintro (rfl | rfl | rfl | rfl)
        exacts [⟨.inr ⟨_, rfl⟩, hjT⟩, ⟨.inr ⟨_, rfl⟩, hj _ (by omega)⟩,
          ⟨.inr ⟨_, rfl⟩, hj _ (by omega)⟩, ⟨.inr ⟨_, rfl⟩, hj _ (by omega)⟩]
    rw [h2]
    exact connected_insert h1 (.inl rfl) (rim_adj s 0 j)

/-- Deleting at most two vertices from a partial tube leaves a connected graph. -/
lemma connected_without (s : ℕ → Fin 4) (n : ℕ) : ∀ T : Finset ℕ, T.card ≤ 2 →
    ((tube s).induce (without n T)).Connected := by
  induction n with
  | zero =>
    intro T hT
    by_cases h : 4 ∈ T
    · have h1 : (T.erase 4).card ≤ 1 := by rw [card_erase_of_mem h]; omega
      rcases (T.erase 4).eq_empty_or_nonempty with h2 | ⟨x, hx⟩
      · exact connected_wheel_rim h (j := 0) fun i _ hi => by
          have : (i : ℕ) ∈ T.erase 4 := mem_erase.2 ⟨by omega, hi⟩
          rw [h2] at this
          simp at this
      · by_cases hx4 : x < 4
        · exact connected_wheel_rim h (j := ⟨x, hx4⟩) fun i hij hi => hij <| Fin.ext <|
            card_le_one.1 h1 _ (mem_erase.2 ⟨by omega, hi⟩) _ hx
        · exact connected_wheel_rim h (j := 0) fun i _ hi => by
            have := card_le_one.1 h1 _ (mem_erase.2 ⟨by omega, hi⟩) _ hx
            omega
    · exact connected_wheel_hub h
  | succ n ih =>
    intro T hT
    by_cases h : 5 + n ∈ T
    · rw [without_succ_of_mem h]
      exact ih _ ((card_le_card (erase_subset _ _)).trans hT)
    · rw [without_succ_of_notMem h]
      obtain ⟨i, hi, hiT⟩ : ∃ i, i ≠ s n + 2 ∧ rim s n i ∉ T := by
        by_contra! hcon
        have h1 : ((univ.erase (s n + 2)).image (rim s n)) ⊆ T := fun x hx => by
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
          exact hcon i (mem_erase.1 hi).1
        have h2 := card_le_card h1
        rw [card_image_of_injective _ (rim_injective s n), card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin] at h2
        omega
      exact connected_insert (ih T hT) ⟨rim_lt s n i, hiT⟩ (adj_new hi).symm

/-- Deleting a triangle from a partial tube leaves a connected graph. -/
lemma connected_without_triangle (s : ℕ → Fin 4) (n : ℕ) : ∀ a b c : ℕ, a < 5 + n → b < 5 + n →
    c < 5 + n → (tube s).Adj a b → (tube s).Adj a c → (tube s).Adj b c →
    ((tube s).induce (without n {a, b, c})).Connected := by
  induction n with
  | zero =>
    intro a b c ha hb hc hab hac hbc
    have key : ∀ a b c : Fin 5, wheelAdj a b = true → wheelAdj a c = true → wheelAdj b c = true →
        ∃ i : Fin 4, ∀ x : Fin 5, (x : ℕ) ∉ ({(a : ℕ), (b : ℕ), (c : ℕ)} : Finset ℕ) ↔
          (x : ℕ) = i ∨ (x : ℕ) = ((i + 1 : Fin 4) : ℕ) := by decide +kernel
    obtain ⟨i, hi⟩ := key ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ((wheelAdj_iff ha hb).1 hab) ((wheelAdj_iff ha hc).1 hac)
      ((wheelAdj_iff hb hc).1 hbc)
    have h : without 0 {a, b, c} = {(i : ℕ), ((i + 1 : Fin 4) : ℕ)} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact (hi ⟨x, h1⟩).1 h2
      · intro h
        have h1 : x < 5 := by rcases h with rfl | rfl <;> omega
        exact ⟨h1, (hi ⟨x, h1⟩).2 h⟩
    rw [h]
    exact connected_two i
  | succ n ih =>
    intro a b c ha hb hc hab hac hbc
    by_cases h : 5 + n ∈ ({a, b, c} : Finset ℕ)
    · rw [without_succ_of_mem h]
      refine connected_without s n _ ?_
      have := card_le_three (a := a) (b := b) (c := c)
      rw [card_erase_of_mem h]
      omega
    · rw [without_succ_of_notMem h]
      simp only [mem_insert, mem_singleton, not_or] at h
      -- the two outer neighbours of the new vertex are not adjacent
      obtain ⟨i, hi, hiT⟩ : ∃ i, i ≠ s n + 2 ∧ rim s n i ∉ ({a, b, c} : Finset ℕ) := by
        by_contra! hcon
        have h1 := hcon (s n + 1) (by omega)
        have h2 := hcon (s n + 1 + 2) (by omega)
        have h3 := not_adj_opposite s n (s n + 1)
        have h4 : rim s n (s n + 1) ≠ rim s n (s n + 1 + 2) := fun h => by
          have := rim_injective s n h
          omega
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] at h3 h4 <;>
          first
          | exact h4 rfl
          | exact h3 (by assumption)
          | exact h3 (Adj.symm (by assumption))
      exact connected_insert (ih a b c (by omega) (by omega) (by omega) hab hac hbc)
        ⟨rim_lt s n i, hiT⟩ (adj_new hi).symm

/-- Transfer to the graph on `Fin (5 + n)`. -/
lemma connected_compl_of_without {n : ℕ} {T : Finset (Fin (5 + n))}
    (h : ((tube s).induce (without n (T.image Fin.val))).Connected) :
    ((partialTube s n).induce {x | x ∉ T}).Connected := by
  have hpos : 0 < 5 + n := by omega
  let f : ℕ → Fin (5 + n) := fun x => if hx : x < 5 + n then ⟨x, hx⟩ else ⟨0, hpos⟩
  have hf : ∀ x (hx : x < 5 + n), f x = ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  have h1 := connected_image_on (G := partialTube s n) (f := f) h fun x hx y hy hxy => by
    rw [hf x hx.1, hf y hy.1]
    exact hxy
  have h2 : f '' without n (T.image Fin.val) = {x | x ∉ T} := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hyT⟩, rfl⟩ hx
      rw [hf y hy] at hx
      exact hyT (mem_image.2 ⟨_, hx, rfl⟩)
    · intro hx
      refine ⟨x, ⟨x.2, fun h => ?_⟩, hf _ x.2⟩
      obtain ⟨z, hz, hzx⟩ := mem_image.1 h
      exact hx (Fin.ext hzx ▸ hz)
  rwa [h2] at h1

/-- Partial tubes are 3-connected: they have at least four vertices, and deleting at most two vertices
leaves a connected graph. -/
theorem connected_partialTube_compl (s : ℕ → Fin 4) (n : ℕ) : 4 ≤ Fintype.card (Fin (5 + n)) ∧
    ∀ T : Finset (Fin (5 + n)), T.card ≤ 2 → ((partialTube s n).induce {x | x ∉ T}).Connected :=
  ⟨by rw [Fintype.card_fin]; omega, fun _ hT =>
    connected_compl_of_without (connected_without s n _ (card_image_le.trans hT))⟩

/-- **Lemma 3(3).** Deleting the vertices of a triangle leaves a connected graph. -/
theorem connected_compl_triangle {n : ℕ} {a b c : Fin (5 + n)} (hab : (partialTube s n).Adj a b)
    (hac : (partialTube s n).Adj a c) (hbc : (partialTube s n).Adj b c) :
    ((partialTube s n).induce {x | x ∉ ({a, b, c} : Finset (Fin (5 + n)))}).Connected := by
  refine connected_compl_of_without ?_
  rw [image_insert, image_insert, image_singleton]
  exact connected_without_triangle s n a b c a.2 b.2 c.2 hab hac hbc

/-- **Lemma 3(4).** Let `J` be the partial tube after `k` steps, where `k` is at most the number of steps
for `v`, and let `y` have at least two letters. The vertices of `J(vy)` that are added after `J` induce a
connected graph, and each rim vertex of `J` has a neighbour among them. -/
theorem later_vertices {v y : List Bool} {k : ℕ} (hk : k ≤ numSteps v) (hy : 2 ≤ y.length) :
    ((tube (pos (v ++ y))).induce {x | 5 + k ≤ x ∧ x < size (v ++ y)}).Connected ∧
      ∀ i, ∃ x, 5 + k ≤ x ∧ x < size (v ++ y) ∧
        (tube (pos (v ++ y))).Adj (rim (pos (v ++ y)) k i) x := by
  have h := numSteps_append_le v y
  exact ⟨connected_later (rolls_pos _) (by omega), exists_later_adj (rolls_pos _) (by omega)⟩

/-- **Lemma 5** for words. -/
theorem split_word {v : List Bool} (hv : 2 ≤ v.length) {Z X₁ X₂ : Finset ℕ} (h1 : X₁.Nonempty)
    (h2 : X₂.Nonempty) (hZ1 : Disjoint Z X₁) (hZ2 : Disjoint Z X₂) (h12 : Disjoint X₁ X₂)
    (hU : Z ∪ X₁ ∪ X₂ = range (size v)) (he : ∀ x ∈ X₁, ∀ y ∈ X₂, ¬ (tube (pos v)).Adj x y)
    (t1 : inc (tube (pos v)) X₁ X₁ + 2 * inc (tube (pos v)) X₁ Z ≤ 6 * X₁.card)
    (t2 : inc (tube (pos v)) X₂ X₂ + 2 * inc (tube (pos v)) X₂ Z ≤ 6 * X₂.card) :
    X₁ = {size v - 1} ∨ X₂ = {size v - 1} := by
  have h : size v - 1 = 4 + numSteps v := by unfold size; omega
  rw [h]
  exact split (rolls_pos v) (hv.trans (length_le_numSteps v)) h1 h2 hZ1 hZ2 h12 hU he t1 t2

end LeastPlanarUniversal
