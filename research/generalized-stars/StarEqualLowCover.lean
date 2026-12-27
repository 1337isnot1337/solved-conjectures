import StarEqualLight

/-!
# A low point missed by all high points

Suppose every two high points are neighbours. Each closed high
neighbourhood has at least two points with precisely that closed
neighbourhood. All such points lie in every closed high neighbourhood.
Three distinct neighbourhoods hence have at least six points in common.
Two distinct neighbourhoods must overlap in at least five points,
since otherwise their common points support too few pairs in a link.
-/

namespace Stars.Eleven.Light.Low
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)}
    {V B : Finset A}

private def closed (E : Finset (Finset A)) (x : A) := insert x (nbr E x)

private theorem symm_closed {x y : A} (h : y ∈ closed E x) : x ∈ closed E y := by
  rcases mem_insert.mp h with rfl | ne
  · exact mem_insert_self ..
  obtain ⟨ne, F, hf, xf, yf⟩ := mem_nbr.mp ne
  exact mem_insert_of_mem (mem_nbr.mpr ⟨ne.symm, F, hf, yf, xf⟩)

/-- If the union had ten or more points, a pair in the link of x
would avoid both points with neighbourhood D, or be contained in
the three or fewer common neighbours of x. -/
private theorem two_sets (s : Setup E H V) {x : A} {D Q : Finset A}
    (full : linkDegree H {x} = 11) (six : (nbr E x).card = 6)
    (seven : D.card = 7) (here : x ∈ D)
    (sub : Q ⊆ nbr E x) (many : 2 ≤ Q.card)
    (same : ∀ y ∈ Q, closed E y = D) :
    (closed E x ∪ D).card ≤ 9 := by
  let N := nbr E x
  have out : x ∉ N := fun h => (mem_nbr.mp h).1 rfl
  by_contra! big
  have small : (N ∩ D).card ≤ 3 := by
    have size := card_union_add_card_inter N D
    have eq : closed E x ∪ D = N ∪ D := by
      unfold closed
      rw [insert_union, insert_eq_of_mem (mem_union_right _ here)]
    rw [eq] at big
    change N.card = 6 at six
    omega
  have four : (N \ Q).card ≤ 4 := by
    rw [card_sdiff_of_subset sub, show N.card = 6 from six]
    omega
  have incl : linkFamily H {x} ⊆ (N \ Q).powersetCard 2 ∪ (N ∩ D).powersetCard 2 := by
    intro P hp
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hp
    obtain ⟨t, xt⟩ := mem_filter.mp ht
    have inside : T \ {x} ⊆ N := by
      intro y hy
      obtain ⟨yt, ne⟩ := mem_sdiff.mp hy
      exact (mem_insert.mp (s.host_nbr t (singleton_subset_iff.mp xt) yt)).resolve_left
        (fun e => ne (mem_singleton.mpr e))
    have sz : (T \ {x}).card = 2 := by
      rw [card_sdiff_of_subset xt, s.host_uniform T t, card_singleton]
    by_cases avoid : Disjoint (T \ {x}) Q
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨inside, avoid⟩, sz⟩)
    obtain ⟨y, hy, yq⟩ := not_disjoint_iff.mp avoid
    have td : T ⊆ D := by
      rw [← same y yq]
      exact s.host_nbr t (mem_sdiff.mp hy).1
    exact mem_union_right _ (mem_powersetCard.mpr
      ⟨subset_inter inside (sdiff_subset.trans td), sz⟩)
  have bound := (card_le_card incl).trans (card_union_le _ _)
  rw [linkFamily_card, full, card_powersetCard, card_powersetCard] at bound
  exact (by decide : ¬ 11 ≤ Nat.choose 4 2 + Nat.choose 3 2)
    (bound.trans (Nat.add_le_add (Nat.choose_le_choose 2 four) (Nat.choose_le_choose 2 small)))

/-- A common set of at least two points per distinct neighbourhood
allows at most three neighbourhoods. With three, at most one further
point is available per neighbourhood. -/
private theorem coverage {F : Finset (Finset A)} (Q : Finset A → Finset A)
    (seven : ∀ C ∈ F, C.card = 7)
    (pairs : ∀ C ∈ F, ∀ D ∈ F, C ≠ D → (C ∪ D).card ≤ 9)
    (dis : (↑F : Set (Finset A)).PairwiseDisjoint Q)
    (many : ∀ C ∈ F, 2 ≤ (Q C).card)
    (sub : ∀ C ∈ F, ∀ D ∈ F, Q C ⊆ D) : (F.biUnion id).card ≤ 9 := by
  by_cases few : F.card ≤ 2
  · rcases (show F.card = 0 ∨ F.card = 1 ∨ F.card = 2 by omega) with zero | one | two
    · simp [card_eq_zero.mp zero]
    · obtain ⟨C, rfl⟩ := card_eq_one.mp one
      simpa using (seven C (by simp)).le.trans (show 7 ≤ 9 by decide)
    obtain ⟨C, D, ne, rfl⟩ := card_eq_two.mp two
    simpa using pairs C (by simp) D (by simp) ne
  let I := F.biUnion Q
  have core (D : Finset A) (hd : D ∈ F) : I ⊆ D := by
    intro x hx
    obtain ⟨C, hc, y⟩ := mem_biUnion.mp hx
    exact sub C hc D hd y
  have lower : F.card * 2 ≤ I.card := by
    unfold I
    rw [card_biUnion dis]
    simpa using sum_le_sum many
  obtain ⟨C, hc⟩ := card_pos.mp (show 0 < F.card by omega)
  have upper := (card_le_card (core C hc)).trans_eq (seven C hc)
  have three : F.card = 3 := by omega
  have inc : F.biUnion id ⊆ I ∪ F.biUnion (fun D => D \ I) := by
    intro x hx
    obtain ⟨D, hd, xd⟩ := mem_biUnion.mp hx
    by_cases h : x ∈ I
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_biUnion.mpr ⟨D, hd, mem_sdiff.mpr ⟨xd, h⟩⟩)
  have extra := card_biUnion_le_card_mul F (fun D => D \ I) (7 - I.card) (by
    intro D hd
    rw [card_sdiff_of_subset (core D hd), seven D hd])
  rw [three] at extra
  exact ((card_le_card inc).trans (card_union_le _ _)).trans (by omega)

/-- Some point lies outside every high point's closed neighbourhood. -/
theorem missed (s : Setup E H V) (ten : V.card = 10)
    (high : ∀ x ∈ B, linkDegree H {x} = 11 ∧ (nbr E x).card = 6)
    (twins : ∀ x ∈ B, ∃ y ∈ nbr E x, insert y (nbr E y) = insert x (nbr E x))
    (adj : ∀ x ∈ B, ∀ y ∈ B, y ≠ x → y ∈ nbr E x) (sub : B ⊆ V) :
    ∃ p ∈ V \ B, nbr E p ⊆ V \ B := by
  let F := B.image (closed E)
  let Q := fun C => V.filter (fun y => closed E y = C)
  have all (C) (hc : C ∈ F) : B ⊆ C := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    intro z hz
    by_cases e : z = x
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert_of_mem (adj x hx z hz e)
  have common (C) (hc : C ∈ F) (D) (hd : D ∈ F) : Q C ⊆ D := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    intro y hy
    apply symm_closed
    rw [(mem_filter.mp hy).2]
    exact all C hc hx
  have many (C) (hc : C ∈ F) : 2 ≤ (Q C).card := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    obtain ⟨y, hy, e⟩ := twins x hx
    exact one_lt_card.mpr ⟨y, mem_filter.mpr ⟨s.nbr_subset _ hy, e⟩,
      x, mem_filter.mpr ⟨sub hx, rfl⟩, (mem_nbr.mp hy).1⟩
  have dis : (↑F : Set (Finset A)).PairwiseDisjoint Q := by
    intro C _ D _ ne
    exact disjoint_left.mpr fun _ h k => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  have seven (C) (hc : C ∈ F) : C.card = 7 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    unfold closed
    rw [card_insert_of_notMem (fun h => (mem_nbr.mp h).1 rfl), (high x hx).2]
  have pairs (C) (hc : C ∈ F) (D) (hd : D ∈ F) (ne : C ≠ D) : (C ∪ D).card ≤ 9 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    refine two_sets s (high x hx).1 (high x hx).2 (seven D hd) (all D hd hx) ?_
      (many D hd) (fun y hy => (mem_filter.mp hy).2)
    intro y hy
    refine (mem_insert.mp (common D hd _ hc hy)).resolve_left ?_
    rintro rfl
    exact ne (mem_filter.mp hy).2
  have bound := coverage Q seven pairs dis many common
  obtain ⟨p, hp, out⟩ := exists_mem_notMem_of_card_lt_card
    (show (F.biUnion id).card < V.card by omega)
  have absent (x) (hx : x ∈ B) (mem : p ∈ closed E x) : False :=
    out (mem_biUnion.mpr ⟨_, mem_image_of_mem (closed E) hx, mem⟩)
  refine ⟨p, mem_sdiff.mpr ⟨hp, fun h => absent p h (mem_insert_self ..)⟩, ?_⟩
  intro x hx
  exact mem_sdiff.mpr ⟨s.nbr_subset _ hx,
    fun h => absent x h (symm_closed (mem_insert_of_mem hx))⟩

end Stars.Eleven.Light.Low
