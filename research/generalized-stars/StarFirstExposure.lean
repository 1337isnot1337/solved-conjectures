import StarFirstDefs

/-!
# Counting words from two extension rules

Begin with S. As soon as a member of X is known, read the rest of
X at cost b before continuing with Y at cost B. The first member of
X may already belong to S or may be reached by a step through Y.
In either case exactly |X| - 1 steps are charged to X.
-/

namespace Stars
open Finset

variable {r n : ℕ} {R : Finset (Fin r → Fin n)}
    {X Y S W : Finset (Fin r)} {b B : ℕ}

private theorem alphabet (R : Finset (Fin r → Fin n)) (W : Finset (Fin r)) (z : Fin r) :
    peak R W z ≤ n :=
  Finset.sup_le fun _ _ => (card_le_univ _).trans_eq (Fintype.card_fin n)

private theorem prefix_count (R : Finset (Fin r → Fin n)) (S : Finset (Fin r)) :
    (words R S.toList).card ≤ n^S.card := by
  have start : (words R []).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨_, _, rfl⟩ := mem_image.mp hp
    obtain ⟨_, _, rfl⟩ := mem_image.mp hq
    rfl
  have count := words_interval R S.toList (Nat.zero_le _) le_rfl
    (fun _ _ _ z _ => alphabet R _ z)
  rw [List.take_length, List.take_zero, Nat.sub_zero, length_toList] at count
  exact count.trans ((Nat.mul_le_mul_right _ start).trans_eq (one_mul _))

/-- Finish a prefix by reading all the unknown coordinates freely. -/
private theorem finish_count (R : Finset (Fin r → Fin n)) (l : List (Fin r))
    (known : l.toFinset = W) :
    R.card ≤ (words R l).card * n^(r-W.card) := by
  let m := l ++ Wᶜ.toList
  have all : m.toFinset = univ := by simp [m, known]
  have full : (words R m).card = R.card := by
    apply card_image_of_injective
    intro x z eq
    exact funext fun i => List.map_eq_map_iff.mp eq i
      (List.mem_toFinset.mp (by rw [all]; exact mem_univ _))
  have count := words_interval R m (show l.length ≤ m.length by simp [m]) le_rfl
    (fun _ _ _ z _ => alphabet R _ z)
  rw [List.take_length, full, show m.take l.length = l from List.take_left,
    show m.length - l.length = r-W.card by simp [m, card_compl]] at count
  exact count

/-- Number of steps still to be charged to X, excluding its first point. -/
private def unread (X W : Finset (Fin r)) : ℕ :=
  X.card - max 1 (W ∩ X).card

private theorem exposure_step (meet : ¬ Disjoint (S ∪ Y) X)
    (grow : ∀ W, ¬ Disjoint W X → ¬ X ⊆ W → firstStep R W X b)
    (more : ∀ W, S ⊆ W → ¬ Y ⊆ W → firstStep R W Y B)
    (sw : S ⊆ W) (left : ¬ X ∪ Y ⊆ W) :
    ∃ z ∈ (X ∪ Y) \ W,
      (peak R W z ≤ b ∧ unread X (insert z W) + 1 = unread X W) ∨
      (peak R W z ≤ B ∧ unread X (insert z W) = unread X W) := by
  by_cases active : ¬ Disjoint W X ∧ ¬ X ⊆ W
  · obtain ⟨z, hz, cost⟩ := grow W active.1 active.2
    obtain ⟨zx, zw⟩ := mem_sdiff.mp hz
    refine ⟨z, mem_sdiff.mpr ⟨mem_union_left _ zx, zw⟩, .inl ⟨cost, ?_⟩⟩
    obtain ⟨x, xw, xx⟩ := not_disjoint_iff.mp active.1
    have pos := card_pos.mpr (show (W ∩ X).Nonempty from ⟨x, mem_inter.mpr ⟨xw, xx⟩⟩)
    have lt := card_lt_card (show W ∩ X ⊂ X from
      ⟨inter_subset_right, fun h => zw (mem_inter.mp (h zx)).1⟩)
    unfold unread
    rw [insert_inter_of_mem zx, card_insert_of_notMem (by simp [zw])]
    omega
  have need : ¬ Y ⊆ W := by
    intro yw
    exact active ⟨fun d => meet (disjoint_of_subset_left (union_subset sw yw) d),
      fun xw => left (union_subset xw yw)⟩
  obtain ⟨z, hz, cost⟩ := more W sw need
  obtain ⟨zy, zw⟩ := mem_sdiff.mp hz
  refine ⟨z, mem_sdiff.mpr ⟨mem_union_right _ zy, zw⟩, .inr ⟨cost, ?_⟩⟩
  unfold unread
  by_cases zx : z ∈ X
  · have d : Disjoint W X := by
      by_contra h
      exact active ⟨h, fun xw => zw (xw zx)⟩
    rw [insert_inter_of_mem zx, disjoint_iff_inter_eq_empty.mp d]
    simp
  rw [insert_inter_of_notMem zx]

/-- Continue from a list recording precisely the known coordinates W.
The exponent g counts the remaining steps through Y. -/
private theorem exposure_from {W : Finset (Fin r)} (meet : ¬ Disjoint (S ∪ Y) X)
    (grow : ∀ W, ¬ Disjoint W X → ¬ X ⊆ W → firstStep R W X b)
    (more : ∀ W, S ⊆ W → ¬ Y ⊆ W → firstStep R W Y B)
    (sw : S ⊆ W) (inside : W ⊆ X ∪ Y) (l : List (Fin r)) (known : l.toFinset = W) :
    ∃ g : ℕ, unread X W + g + W.card = (X ∪ Y).card ∧
      R.card ≤ (words R l).card * n^(r-(X ∪ Y).card) * b^(unread X W) * B^g := by
  by_cases done : X ∪ Y ⊆ W
  · have eq := Subset.antisymm inside done
    have sub : X ⊆ W := subset_union_left.trans done
    have zero : unread X W = 0 := by
      rw [unread, inter_eq_right.mpr sub]
      omega
    refine ⟨0, by simp [zero, ← eq], ?_⟩
    simpa only [zero, pow_zero, mul_one, ← eq] using finish_count R l known
  obtain ⟨z, hz, step⟩ := exposure_step meet grow more sw done
  obtain ⟨zt, zw⟩ := mem_sdiff.mp hz
  have next : (l ++ [z]).toFinset = insert z W := by simp [known]
  obtain ⟨g, size, bound⟩ := exposure_from meet grow more (sw.trans (subset_insert z _))
    (insert_subset zt inside) (l ++ [z]) next
  rw [card_insert_of_notMem zw] at size
  rcases step with ⟨cost, h⟩ | ⟨cost, h⟩
  · refine ⟨g, by omega, ?_⟩
    rw [← known] at cost
    have add := words_step R l z cost
    refine bound.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ add))).trans_eq ?_)
    rw [← h, pow_succ]
    ac_rfl
  refine ⟨g+1, by omega, ?_⟩
  rw [← known] at cost
  have add := words_step R l z cost
  refine bound.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ add))).trans_eq ?_)
  rw [h, pow_succ]
  ac_rfl
termination_by ((X ∪ Y) \ W).card
decreasing_by
  rw [sdiff_insert, card_erase_of_mem hz]
  have := card_pos.mpr (show ((X ∪ Y) \ W).Nonempty from ⟨z, hz⟩)
  omega

/-- Count a weighted projection using all remaining coordinates of X
after the first and g further steps at the second cost. -/
theorem first_exposure {X Y S : Finset (Fin r)} {b B : ℕ}
    (start : S ⊆ X ∪ Y) (one : (S ∩ X).card ≤ 1)
    (meet : ¬ Disjoint (S ∪ Y) X) (nonempty : X.Nonempty)
    (grow : ∀ W, ¬ Disjoint W X → ¬ X ⊆ W → firstStep R W X b)
    (more : ∀ W, S ⊆ W → ¬ Y ⊆ W → firstStep R W Y B) :
    ∃ g : ℕ, X.card - 1 + g + S.card = (X ∪ Y).card ∧
      R.card ≤ n^(r-(X.card-1+g)) * b^(X.card-1) * B^g := by
  obtain ⟨g, size, bound⟩ := exposure_from meet grow more (Subset.refl S)
    start S.toList (toList_toFinset S)
  have h : unread X S = X.card - 1 := by rw [unread, max_eq_left one]
  rw [h] at size bound
  refine ⟨g, size, bound.trans ?_⟩
  have fit := (card_le_univ (X ∪ Y)).trans_eq (Fintype.card_fin r)
  have pos := card_pos.mpr nonempty
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (prefix_count R S)))).trans_eq ?_
  rw [← pow_add, show S.card + (r-(X ∪ Y).card) = r-(X.card-1+g) by omega]

end Stars
