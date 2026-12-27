import StarEqualNonadjTypes

/-!
# The low points adjacent to high points

The four high points have twelve low neighbors counted with
multiplicity. Every low point adjacent to a high one sees at least
three of them. If four low points see high points, each sees exactly
three and can occur in just one mixed member. This leaves too few
members, so at least three low points occur only in all-low members.
-/

namespace Stars.Eleven.Light
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)}
    {V B D F Z : Finset A} {x y : A}

private theorem adjacent_symm : x ∈ nbr E y ↔ y ∈ nbr E x := by
  simp only [mem_nbr, ne_comm (a := x) (b := y), and_comm]

private theorem neighbor_total (four : B.card = 4) (dis : Disjoint D B)
    (six : ∀ y ∈ B, (nbr E y).card = 6)
    (adj : ∀ y ∈ B, ∀ x ∈ B, x ≠ y → x ∈ nbr E y) :
    (∑ x ∈ D, (B.filter fun y => y ∈ nbr E x).card) ≤ 12 := by
  have count : (∑ x ∈ D, (B.filter fun y => y ∈ nbr E x).card) =
      ∑ y ∈ B, (D.filter fun x => x ∈ nbr E y).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    simp only [adjacent_symm (E := E) (x := y) (y := x)]
  have cost (y) (hy : y ∈ B) : (D.filter fun x => x ∈ nbr E y).card ≤ 3 := by
    have old : B.erase y ⊆ nbr E y := fun x hx =>
      adj y hy x (mem_erase.mp hx).2 (mem_erase.mp hx).1
    have sub : D.filter (fun x => x ∈ nbr E y) ⊆ nbr E y \ B.erase y := by
      intro x hx
      obtain ⟨xd, xy⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨xy, fun xb => disjoint_left.mp dis xd (mem_of_mem_erase xb)⟩
    refine (card_le_card sub).trans ?_
    rw [card_sdiff_of_subset old, card_erase_of_mem hy, four, six y hy]
  rw [count]
  refine (sum_le_sum cost).trans ?_
  rw [sum_const, smul_eq_mul, four]

private theorem high_in_member (hf : F ∈ E) (xf : x ∈ F) (xb : x ∉ B) :
    F ∩ B ⊆ B.filter fun y => y ∈ nbr E x := by
  intro y hy
  obtain ⟨yf, yb⟩ := mem_inter.mp hy
  exact mem_filter.mpr ⟨yb, mem_nbr.mpr ⟨fun e => xb (e ▸ yb), F, hf, xf, yf⟩⟩

private theorem covered_few (s : Setup E H V) (count : E.card = 16)
    (four : B.card = 4) (six : ∀ y ∈ B, (nbr E y).card = 6)
    (adj : ∀ y ∈ B, ∀ x ∈ B, x ≠ y → x ∈ nbr E y)
    (seven : (E.filter (Disjoint · B)).card = 7)
    (mixed : ∀ F ∈ E, ¬ Disjoint F B → 3 ≤ (F ∩ B).card) :
    ((V \ B).filter fun x => ¬ Disjoint (nbr E x) B).card ≤ 3 := by
  let D := (V \ B).filter fun x => ¬ Disjoint (nbr E x) B
  let N (x) := B.filter fun y => y ∈ nbr E x
  have dis : Disjoint D B := disjoint_left.mpr fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).2
  have total : (∑ x ∈ D, (N x).card) ≤ 12 := neighbor_total four dis six adj
  have many (x) (hx : x ∈ D) : 3 ≤ (N x).card := by
    obtain ⟨y, xy, yb⟩ := not_disjoint_iff.mp (mem_filter.mp hx).2
    obtain ⟨_, F, hf, xf, yf⟩ := mem_nbr.mp xy
    exact (mixed F hf (not_disjoint_iff.mpr ⟨y, yf, yb⟩)).trans
      (card_le_card (high_in_member hf xf (disjoint_left.mp dis hx)))
  change D.card ≤ 3
  by_contra! large
  have maxD := sum_le_sum many
  rw [sum_const, smul_eq_mul] at maxD
  have tight (x) (hx : x ∈ D) : (N x).card ≤ 3 := by
    by_contra! lt
    have strict := sum_lt_sum many ⟨x, hx, lt⟩
    rw [sum_const, smul_eq_mul] at strict
    omega
  have sub : E ⊆ E.filter (Disjoint · B) ∪ insert B (D.image fun x => insert x (N x)) := by
    intro F hf
    by_cases low : Disjoint F B
    · exact mem_union_left _ (mem_filter.mpr ⟨hf, low⟩)
    refine mem_union_right _ ?_
    by_cases only : F ⊆ B
    · exact mem_insert.mpr (.inl (eq_of_subset_of_card_le only (by rw [s.uniform F hf, four])))
    obtain ⟨x, xf, xb⟩ := not_subset.mp only
    obtain ⟨y, yf, yb⟩ := not_disjoint_iff.mp low
    have xy : y ∈ nbr E x := mem_nbr.mpr ⟨fun e => xb (e ▸ yb), F, hf, xf, yf⟩
    have xd : x ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨s.inside F hf xf, xb⟩,
      not_disjoint_iff.mpr ⟨y, xy, yb⟩⟩
    have same : F ∩ B = N x := eq_of_subset_of_card_le (high_in_member hf xf xb)
      ((tight x xd).trans (mixed F hf low))
    refine mem_insert_of_mem (mem_image.mpr ⟨x, xd, ?_⟩)
    rw [← same]
    apply eq_of_subset_of_card_le (insert_subset xf inter_subset_left)
    rw [card_insert_of_notMem (fun h => xb (mem_inter.mp h).2), s.uniform F hf]
    have := mixed F hf low
    omega
  have le := (card_le_card sub).trans (card_union_le _ _)
  have bound := (card_insert_le B (D.image fun x => insert x (N x))).trans
    (Nat.add_le_add_right card_image_le 1)
  omega

/-- Three points seen only in the seven all-low members would need
eighteen incidences. At most three members can use all three points. -/
private theorem isolated_three (s : Setup E H V) (ten : V.card = 10) (sub : B ⊆ V)
    (four : B.card = 4) (low : ∀ x ∈ V \ B, linkDegree E {x} = 6)
    (seven : (E.filter (Disjoint · B)).card = 7)
    (inside : Z ⊆ V \ B) (three : Z.card = 3)
    (away : ∀ x ∈ Z, Disjoint (nbr E x) B) : False := by
  let U := E.filter (Disjoint · B)
  change U.card = 7 at seven
  have degrees (x) (hx : x ∈ Z) : linkDegree U {x} = 6 := by
    have eq : U.filter ({x} ⊆ ·) = E.filter ({x} ⊆ ·) := by
      ext F
      constructor
      · intro h
        obtain ⟨hf, xf⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨(mem_filter.mp hf).1, xf⟩
      intro h
      obtain ⟨hf, xf⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hf, disjoint_left.mpr ?_⟩, xf⟩
      intro y yf yb
      have ne : y ≠ x := fun e => (mem_sdiff.mp (inside hx)).2 (e ▸ yb)
      exact disjoint_left.mp (away x hx)
        (mem_nbr.mpr ⟨ne, F, hf, singleton_subset_iff.mp xf, yf⟩) yb
    exact (congrArg Finset.card eq).trans (low x (inside hx))
  have need := sum_congr (s₁ := Z) rfl degrees
  rw [incidence_count, sum_const, smul_eq_mul, three] at need
  have cap : (U.filter (Z ⊆ ·)).card ≤ 3 := by
    have restrict : U.filter (Z ⊆ ·) ⊆ (powersetCard 4 (V \ B)).filter (Z ⊆ ·) := by
      intro F hf
      obtain ⟨mem, zf⟩ := mem_filter.mp hf
      obtain ⟨f, dis⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun x hx =>
        mem_sdiff.mpr ⟨s.inside F f hx, disjoint_left.mp dis hx⟩, s.uniform F f⟩, zf⟩
    refine (card_le_card restrict).trans ?_
    rw [card_filter_powersetCard_subset _ _ _ inside (by omega),
      card_sdiff_of_subset sub, ten, four, three]
    decide
  have limit (F : Finset A) (_ : F ∈ U) :
      (F ∩ Z).card ≤ 2 + (if Z ⊆ F then 1 else 0) := by
    split
    · exact (card_le_card inter_subset_right).trans_eq three
    next h =>
      have lt : (F ∩ Z).card < Z.card :=
        card_lt_card ⟨inter_subset_right, fun q => h (q.trans inter_subset_left)⟩
      omega
  have sum := sum_le_sum limit
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter] at sum
  omega

/-- In the remaining case of four pairwise adjacent high points,
the two available triples meeting them once cannot suffice. -/
theorem four_adjacent_impossible (s : Setup E H V) (ten : V.card = 10) (count : E.card = 16)
    (sub : B ⊆ V) (four : B.card = 4)
    (large : ∀ x ∈ B, linkDegree E {x} = 7)
    (low : ∀ x ∈ V \ B, linkDegree E {x} = 6)
    (few : (H.filter fun T => (T ∩ B).card = 1).card ≤ 2)
    (six : ∀ y ∈ B, (nbr E y).card = 6)
    (adj : ∀ y ∈ B, ∀ x ∈ B, x ≠ y → x ∈ nbr E y) : False := by
  obtain ⟨seven, mixed⟩ := high_types s count four large few
  have seen := covered_few s count four six adj seven mixed
  have split := card_filter_add_card_filter_not (s := V \ B) fun x => Disjoint (nbr E x) B
  rw [card_sdiff_of_subset sub, ten, four] at split
  obtain ⟨Z, inside, three⟩ := exists_subset_card_eq
    (show 3 ≤ ((V \ B).filter fun x => Disjoint (nbr E x) B).card by omega)
  exact isolated_three s ten sub four low seven (inside.trans (filter_subset ..)) three
    (fun _ h => (mem_filter.mp (inside h)).2)

end Stars.Eleven.Light
