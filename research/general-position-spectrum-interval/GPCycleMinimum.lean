import GPCycleWeights
import GPCycleExterior
import GPCycleThird
import GPCycleShort

/-! # Excluding bidirectional passages and proving the lower bound -/

namespace GPInterval.Copies.Cycle
variable {V : Type*} {m : ℕ} (C : Cycle V m) {D : Arcs V} {i j k : ℕ}

private theorem lane_contra (force : C.Forced D i j) (both : C.DualLane D i j)
    (three : 3 ≤ cw m j i) (back : C.Lane D j i) : False := by
  rcases lt_or_ge (cw m i j) (cw m j i) with h | h
  · exact C.short_impossible force both back three h
  exact C.long_impossible force both back three h

private theorem lane_exterior (force : C.Forced D i j) (both : C.DualLane D i j)
    (three : 3 ≤ cw m j i) : False := by
  have no : ¬ (C.Lane D j i ∨ C.Lane (rev D) j i) :=
    fun h => h.elim (C.lane_contra force both three) (C.lane_contra (C.rev_forced force)
      ⟨both.2,both.1⟩ three)
  exact no (C.exterior_lane force both three (C.from_split force both no) (C.reach_split force both no))

/-- An arc of length two has a single interior position. No edge has to be
traversed between its first and last interior positions. -/
private theorem two_lane (hi : i < m) (hj : j < m) (two : cw m i j = 2) :
    C.DualLane D i j := by
  have same : post m i = prev m j := by
    unfold post prev
    unfold cw at two
    split_ifs at two ⊢ <;> omega
  unfold DualLane Lane
  rw [two,same]
  exact ⟨rfl,rfl⟩

/-- Neither arc between the forced positions can be traversable both ways. -/
theorem no_dual (force : C.Forced D i j) : ¬ C.DualLane D i j := by
  intro both
  by_cases three : 3 ≤ cw m j i
  · exact C.lane_exterior force both three
  have := cw_apart force.hi force.hj force.apart
  have := cw_total force.hi force.hj force.apart.1
  have := force.hm
  exact C.lane_exterior (C.swap_forced force) (C.two_lane force.hj force.hi (by omega)) (by omega)

private theorem no_next (force : C.Forced D i j) : ¬ Next m (post m i) j := by
  intro h
  apply C.no_dual force
  apply C.two_lane force.hi force.hj
  have hi := force.hi
  have hj := force.hj
  have hm := force.hm
  unfold Next post at h
  unfold cw
  split_ifs at h ⊢ <;> omega

theorem lower_goal [Fintype V] (hm : 5 ≤ m) (top : C.Top i j k) (o : Orients C.graph D) :
    C.goal i j k ≤ score D := by
  by_contra! low
  obtain ⟨force,fail⟩ := C.below_goal hm o top low
  rcases fail with near | ⟨sk,ik,jk⟩
  · exact near ⟨force.apart,C.no_next force,C.no_next (C.swap_forced force)⟩
  exact (C.third_split force sk top.hk ik jk).elim (C.no_dual force) (C.no_dual (C.swap_forced force))

end GPInterval.Copies.Cycle

/-! # Exact directed general position spectrum of a cycle with independent copies

For a cycle of length at least five, the three largest multiplicities and the
spacing of the two largest positions determine the lower endpoint. The upper
endpoint depends only on the order and parity of the original cycle.
-/

namespace GPInterval.Copies.Cycle
open Finset
variable {V : Type*} [Fintype V] {m : ℕ} (C : Cycle V m) {i j k : ℕ}

/-- The three largest positions can always be chosen, allowing ties. -/
theorem exists_top : ∃ i j k, C.Top i j k := by
  have m4 := C.hm
  obtain ⟨i,hi,a⟩ := exists_max_image (range m) C.size ⟨0,mem_range.mpr (by omega)⟩
  have len : ((range m).erase i).card = m - 1 := by rw [card_erase_of_mem hi,card_range]
  obtain ⟨j,hj,b⟩ := exists_max_image ((range m).erase i) C.size (card_pos.mp (by omega))
  have len' : (((range m).erase i).erase j).card = m - 2 := by
    rw [card_erase_of_mem hj,len]
    omega
  obtain ⟨k,hk,c⟩ := exists_max_image (((range m).erase i).erase j) C.size (card_pos.mp (by omega))
  obtain ⟨kj,ki⟩ := mem_erase.mp hk
  obtain ⟨ji,jm⟩ := mem_erase.mp hj
  refine ⟨i,j,k,mem_range.mp hi,mem_range.mp jm,mem_range.mp (mem_of_mem_erase ki),
    ji.symm,(mem_erase.mp ki).1.symm,kj.symm,a j jm,b k ki,?_⟩
  exact fun t ht ti tj => c t (mem_erase.mpr ⟨tj,mem_erase.mpr ⟨ti,mem_range.mpr ht⟩⟩)

private theorem size_le_top (top : C.Top i j k) (t : ℕ) (ht : t < m) : C.size t ≤ C.size i := by
  by_cases ti : t = i
  · exact ti ▸ le_rfl
  by_cases tj : t = j
  · exact tj.symm ▸ top.a
  exact ((top.rest t ht ti tj).trans top.b).trans top.a

/-- The constructions attain the proposed lower bound. A pure cycle
has minimum two. -/
theorem minimum_score (hm : 5 ≤ m) (top : C.Top i j k) :
    C.HasScore (max 2 (C.goal i j k)) := by
  by_cases big : 2 ≤ C.size i
  · obtain ⟨D,o,le⟩ := C.upper_goal top big
    exact ⟨D,o,le_antisymm (le.trans (le_max_right _ _)) (max_le (C.two_le D) (C.lower_goal hm top o))⟩
  have le := (C.cyclic_le 2).mpr ⟨le_rfl,fun t ht => (C.size_le_top top t ht).trans (by omega)⟩
  exact ⟨_,C.cyclic_orients,le_antisymm (le.trans (le_max_left _ _))
    (max_le (C.two_le _) (C.lower_goal hm top C.cyclic_orients))⟩

/-- The entire interval, including both endpoints, for any choice of three
largest positions. -/
theorem exact_spectrum (hm : 5 ≤ m) (top : C.Top i j k) (t : ℕ) :
    C.HasScore t ↔ max 2 (C.goal i j k) ≤ t ∧ t ≤ Fintype.card V - m%2 := by
  refine ⟨fun ⟨D,o,e⟩ => ⟨e ▸ max_le (C.two_le D) (C.lower_goal hm top o), e ▸ C.ceiling o⟩,
    fun ⟨lo,hi⟩ => ?_⟩
  obtain ⟨D,o,e⟩ := C.minimum_score hm top
  exact C.raise D o t (e.trans_le lo) hi

/-- The exception uses the ordinary undirected distance between the two
largest positions, expressed as the minimum of the clockwise spacings. -/
theorem formula (hm : 5 ≤ m) (top : C.Top i j k) (big : 2 ≤ C.size i) :
    max 2 (C.goal i j k) =
      if C.size j < C.size i ∧ C.size i % 2 = 0 ∧ C.size j % 2 = 0 ∧
        2 * C.size k ≤ C.size j ∧ (m = 5 ∨ 3 ≤ min (cw m i j) (cw m j i))
      then (C.size i + C.size j)/2
      else min (C.size i) ((C.size i + C.size j + 2)/2) := by
  have pos : 0 < C.size j := card_pos.mpr ⟨_,C.mem_fiber.mpr (C.at_rep j top.hj)⟩
  have equiv : C.Special i j k ↔ C.size j < C.size i ∧ C.size i % 2 = 0 ∧ C.size j % 2 = 0 ∧
      2 * C.size k ≤ C.size j ∧ (m = 5 ∨ 3 ≤ min (cw m i j) (cw m j i)) := by
    have hi := top.hi
    have hj := top.hj
    have ne := top.ij
    have far : Far m i j ↔ 3 ≤ min (cw m i j) (cw m j i) := by
      unfold Far Apart Next post cw
      split_ifs <;> omega
    unfold Special PairOK
    rw [far]
    refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩,?_⟩
    rintro ⟨lt,ei,ej,small,sep⟩
    have nonsing (t) (_ht : t < m) (gt : 2 ≤ C.size t) : ¬ C.Single t := by
      intro one
      have few : C.size t ≤ 1 := card_le_one.mpr fun x hx y hy =>
        (one x (C.mem_fiber.mp hx)).trans (one y (C.mem_fiber.mp hy)).symm
      omega
    have bi := nonsing i hi big
    have bj := nonsing j hj (by omega)
    exact ⟨lt,ei,ej,small,⟨ne,fun h => bj ((C.sparse i hi j hj h).resolve_left bi),
      fun h => bi ((C.sparse j hj i hi h).resolve_left bj)⟩,sep⟩
  unfold goal
  split
  · next h =>
      have e := equiv.mp h
      have := e.2.2.1
      rw [ite_eq_left e]
      omega
  next h =>
    rw [ite_eq_right (mt equiv.mpr h)]
    omega

theorem score_two_iff (hm : 5 ≤ m) (top : C.Top i j k) : C.HasScore 2 ↔ C.size i ≤ 2 := by
  refine ⟨fun h => ?_,fun small => ?_⟩
  · have lo := ((C.exact_spectrum hm top 2).mp h).1
    by_contra! big
    have pos : 0 < C.size j := card_pos.mpr ⟨_,C.mem_fiber.mpr (C.at_rep j top.hj)⟩
    rw [C.formula hm top (by omega)] at lo
    split at lo
    · next h => obtain ⟨_,_,_,_,_⟩ := h; omega
    omega
  have le := (C.cyclic_le 2).mpr ⟨le_rfl,fun t ht => (C.size_le_top top t ht).trans small⟩
  exact ⟨_,C.cyclic_orients,le_antisymm le (C.two_le _)⟩

theorem one_enlarged (hm : 5 ≤ m) (top : C.Top i j k) (big : 2 ≤ C.size i)
    (one : C.size j = 1) (t : ℕ) :
    C.HasScore t ↔ (C.size i + 1)/2 + 1 ≤ t ∧ t ≤ Fintype.card V - m%2 := by
  rw [C.exact_spectrum hm top t,C.formula hm top big,one]
  split <;> omega

end GPInterval.Copies.Cycle
