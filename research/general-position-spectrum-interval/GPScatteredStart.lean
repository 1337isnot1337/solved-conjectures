import GPScatteredDefs

/-!
# The minimum suffix capacity and the fifth score

The separated suffix has at least four vertices. Its first four in
reverse order contain an edge and hence admit a transitive orientation.
The last three vertices of the full order are a clique or an induced
path. In the latter case use their separation from the initial vertex.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {t : ℕ}
  {r : V → ℕ} {I M B : Finset V} {p q : V}

/-- Two successive vertices make a clique to which we can add two
further vertices while preserving transitive orientability. -/
private theorem front_four (m : MissingDegree U t) (ord : PathOrder U univ r)
    {j : ℕ} (lo : 4 ≤ j) (hi : j ≤ Fintype.card V) : 4 ≤ cap U (front r j) := by
  have cl : Clique U (front r 2) := by
    intro x hx y hy ne
    have ax := mem_front.mp hx
    have ay := mem_front.mp hy
    have diff : r x ≠ r y := fun e => ne (ord.inj x (mem_univ _) y (mem_univ _) e)
    rcases lt_or_gt_of_ne diff with lt | lt
    · exact ord.next x (mem_univ _) y (mem_univ _) (by omega)
    exact (m.sym x y).mpr (ord.next y (mem_univ _) x (mem_univ _) (by omega))
  obtain ⟨y, _, ly⟩ := ord.onto 2 (by rw [card_univ]; omega)
  obtain ⟨z, _, lz⟩ := ord.onto 3 (by rw [card_univ]; omega)
  have oy : y ∉ front r 2 := by rw [mem_front, ly]; omega
  have oz : z ∉ front r 2 := by rw [mem_front, lz]; omega
  have ne : y ≠ z := by rintro rfl; omega
  obtain ⟨D, o, tr⟩ := clique_two m.sym m.loopless cl y z oy oz ne
  have sub : insert y (insert z (front r 2)) ⊆ front r j := by
    refine insert_subset_iff.mpr ⟨mem_front.mpr (by omega), insert_subset_iff.mpr
      ⟨mem_front.mpr (by omega), ?_⟩⟩
    exact fun _ h => mem_front.mpr ((mem_front.mp h).trans_le (by omega))
  have bound := trans_bound o sub tr
  rw [card_insert_of_notMem (by simp [ne, oy]), card_insert_of_notMem oz,
    card_front ord _ (by omega)] at bound
  exact bound

theorem scattered_start (m : MissingDegree U t) (sc : Scattered U r I M B p q)
    (bd : Gap.Boundary U B p q) (ne : B.Nonempty) : 4 ≤ cap U B ∧ 6 ≤ t := by
  have large : 4 ≤ B.card := by
    by_contra! small
    exact m.miss ((traceable_three_cut_spectrum U m.sym m.loopless ⟨_, sc.ord⟩ B p q
      bd.pq bd.px bd.qx ne (by omega) bd.adj t).mpr ⟨(by have := m.low; omega), m.high.le⟩)
  have rev := reverse_order m.sym sc.ord
  have last : reverseRank r q ≤ Fintype.card V := by unfold reverseRank; omega
  rw [sc.snd, card_front rev _ last] at large
  refine ⟨by rw [sc.snd]; exact front_four m rev large last, ?_⟩
  have size : 5 ≤ Fintype.card V := by
    have := m.high.trans_le (capacity_le_card U _)
    rw [card_univ] at this
    exact m.low.trans this.le
  suffices ∃ D, Orients U D ∧ score D = 5 by
    have ne : t ≠ 5 := fun eq => m.miss (eq.symm ▸ this)
    have := m.low
    omega
  rcases clique_or_path m.sym ⟨_, front_order rev 3 (by omega)⟩ with cl | path
  · exact terminal_low m.sym m.loopless sc.ord size cl 5 (by decide) le_rfl
  refine end_five m.sym m.loopless rev size path ?_
  intro x hx y hy xy
  have first : y ∈ I := by
    have yr : r y < Fintype.card V := by simpa using sc.ord.lt y (mem_univ _)
    have h := mem_front.mp hy
    have := sc.left
    rw [sc.fst, mem_front]
    unfold reverseRank at h
    omega
  have tail : x ∈ B := by
    rw [sc.snd, mem_front]
    exact (mem_front.mp hx).trans_le (by omega)
  exact sc.sep y (mem_union_left _ first) x tail ((m.sym x y).mp xy)

end GPInterval.Rank.Pair
