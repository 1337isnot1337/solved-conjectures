import GPExtraCliqueCut

/-!
# A clique on one side of a cut vertex

For a noncomplete prefix, put the first clique vertex on the end of the
middle geodesic. It can reach no selected vertex beyond its own clique,
so it can be added to the selected set. The prefix supplies an induced
three-vertex path for the missing-score argument.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}

private theorem clique_cut_induced (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (z : V)
    (hm : r z + 1 < Fintype.card V) (C : Finset V) (mem : ∀ x, x ∈ C ↔ r z < r x)
    (sep : ∀ x ∈ front r (r z), ∀ y ∈ C, ¬ U x y)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → U x y)
    (k : ℕ) (hi : k ≤ r z) (p3 : ContainsP3 U (front r k)) :
    ∃ D, Orients U D ∧ score D = C.card + cap U (front r k) := by
  obtain ⟨v, _, hv⟩ := ord.onto (r z + 1) (by rw [card_univ]; exact hm)
  have vc := (mem v).mpr (by omega)
  let H := front r k ∪ C.erase v
  have rest (x : V) : x ∈ C.erase v ↔ r z + 1 < r x := by
    rw [mem_erase, mem]
    refine ⟨fun h => ?_, fun h => ⟨fun eq => by subst x; omega, by omega⟩⟩
    have ne : r x ≠ r v := fun e => h.1 (ord.inj x (mem_univ _) v (mem_univ _) e)
    omega
  have middle (x : V) : x ∈ univ \ H ↔ k ≤ r x ∧ r x < r z + 2 := by
    simp only [H, mem_sdiff, mem_univ, true_and, mem_union, mem_front, rest]
    omega
  have path := middle_order ord (univ \ H) k (r z + 2) (by omega) hm middle
  obtain ⟨D, R, st, rank, sub, size, gen⟩ := initial U sym loopless H path
  have zm := (middle z).mpr (by omega)
  have vm := (middle v).mpr (by omega)
  have zv := rank.next z zm v vm (by omega)
  have outside := (mem_sdiff.mp vm).2
  -- No arc can leave the clique. Only v can be outside H, and z points to v.
  have stay {x y : V} {n : ℕ} (hx : x ∈ C) (w : Walk D n x y) : y ∈ C := by
    induction n generalizing x with
    | zero => exact (show x = y from w) ▸ hx
    | succ n ih =>
      obtain ⟨a, edge, tail⟩ := w
      apply ih _ tail
      apply (mem a).mpr
      rcases lt_trichotomy (r a) (r z) with lt | eq | gt
      · exact (sep a (mem_front.mpr lt) x hx ((sym x a).mp ((st.o x a).1 edge))).elim
      · have az := ord.inj a (mem_univ _) z (mem_univ _) eq
        subst a
        by_cases xv : x = v
        · subst x
          exact ((st.o z v).2.1 zv edge).elim
        exact ((mem_sdiff.mp zm).2
          (st.closed (mem_union_right _ (mem_erase.mpr ⟨xv, hx⟩)) edge)).elim
      exact gt
  have out : ∀ x ∈ ({v} : Finset V), x ∉ H := by simpa using outside
  have large : cap U H + 1 ≤ score D := by
    have direct (a : V) (ha : a ∈ ({v} : Finset V)) (y : V) (hy : y ∈ R)
        (n : ℕ) (w : Walk D n a y) : D a y := by
      obtain rfl := mem_singleton.mp ha
      exact st.into outside (sub hy)
        (cl _ vc y (stay vc w) (fun eq => outside (eq.symm ▸ sub hy)))
    have g := bridge_enlarge st sub gen out (by simp) direct
    have lower := score_bound D _ g
    rw [singleton_union, card_insert_of_notMem (fun h => outside (sub h)), size] at lower
    exact lower
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩ := p3
  obtain ⟨E, oe, eq⟩ := cut_score U sym loopless H (mem_union_left _ ha)
    (mem_union_left _ hb) (mem_union_left _ hc) ab bc ac no st large
  have dis : Disjoint (front r k) (C.erase v) := by
    apply disjoint_left.mpr
    intro x hx hx'
    have := mem_front.mp hx
    have := (rest x).mp hx'
    omega
  have apart : ∀ x ∈ front r k, ∀ y ∈ C.erase v, ¬ U x y :=
    fun x hx y hy => sep x (mem_front.mpr ((mem_front.mp hx).trans_le hi)) y
      (mem_of_mem_erase hy)
  have count : cap U (C.erase v) = (C.erase v).card :=
    clique_cap sym loopless fun x hx y hy => cl x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
  refine ⟨E, oe, ?_⟩
  rw [eq, show H = front r k ∪ C.erase v from rfl, anticomplete_cap sym st.o dis apart, count]
  have := card_erase_add_one vc
  omega

/-- Scores above the order of the terminal clique together with the
cut vertex, up to the sum of the two component capacities. -/
theorem clique_cut_band (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r)
    (z : V) (lj : 1 ≤ reverseRank r z)
    (sep : ∀ x ∈ front r (r z), ∀ y ∈ front (reverseRank r) (reverseRank r z), ¬ U x y)
    (clique : ∀ x ∈ front (reverseRank r) (reverseRank r z),
      ∀ y ∈ front (reverseRank r) (reverseRank r z), x ≠ y → U x y)
    (t : ℕ) (lo : reverseRank r z + 2 ≤ t)
    (hi : t ≤ cap U (front r (r z)) + reverseRank r z) :
    ∃ D, Orients U D ∧ score D = t := by
  have room : r z + 1 < Fintype.card V := by unfold reverseRank at lj; omega
  let C := front (reverseRank r) (reverseRank r z)
  have mem (x : V) : x ∈ C ↔ r z < r x := by
    simp only [C, mem_front, reverseRank]
    omega
  have size : C.card = reverseRank r z :=
    card_front (reverse_order sym ord) _ (by unfold reverseRank; omega)
  obtain ⟨E, o⟩ := simple_orientation U sym loopless
  obtain ⟨k, hk, value⟩ :=
    prefix_cut ord o (r z) (t - C.card) (by omega) (by omega)
  have left := front_order ord k (by omega)
  rcases clique_or_path sym ⟨r, left⟩ with complete | triple
  · have count := clique_cap sym loopless complete
    rw [card_front ord k (by omega)] at count
    obtain ⟨D, od, eq⟩ := moved_clique_cut U sym loopless ord (r z) room C mem sep clique
      k (by omega) hk complete
    exact ⟨D, od, by omega⟩
  obtain ⟨D, od, eq⟩ :=
    clique_cut_induced U sym loopless ord z room C mem sep clique k hk triple
  exact ⟨D, od, by omega⟩

end GPInterval.Rank
