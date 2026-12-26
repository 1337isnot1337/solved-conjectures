import GPAnticompleteSmall

/-!
# Triangle-free graphs separated along a Hamilton path

Deleting an interior vertex or consecutive pair leaves two shorter paths.
If deletion disconnects the graph, no edge can join them. A singleton side gives a leaf.
A side of order two either gives a leaf or admits the second-vertex bound.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U : Arcs V} {A B H : Finset V}

/-- A partition of the indicated vertices into two nonempty sets with no
edge between them. Vertices outside H have no constraints. -/
def DisconnectedOn (U : Arcs V) (H : Finset V) : Prop :=
  ∃ C : Set V, ∃ a ∈ H, ∃ b ∈ H, a ∈ C ∧ b ∉ C ∧
    ∀ x ∈ H, ∀ y ∈ H, U x y → (x ∈ C ↔ y ∈ C)

private theorem path_side (C : Set V) (path : HasPath U A) (sub : A ⊆ H)
    (side : ∀ x ∈ H, ∀ y ∈ H, U x y → (x ∈ C ↔ y ∈ C))
    (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A) : x ∈ C ↔ y ∈ C := by
  obtain ⟨r, ord⟩ := path
  obtain ⟨z, hz, zero⟩ := ord.onto 0 (card_pos.mpr ⟨x, hx⟩)
  have same (v : V) (hv : v ∈ A) : v ∈ C ↔ z ∈ C := by
    induction eq : r v generalizing v with
    | zero => rw [ord.inj v hv z hz (eq.trans zero.symm)]
    | succ k ih =>
      obtain ⟨u, hu, rank⟩ := ord.onto k (by have := ord.lt v hv; omega)
      have uv := ord.next u hu v hv (by omega)
      exact (side u (sub hu) v (sub hv) uv).symm.trans (ih u hu rank)
  exact (same x hx).trans (same y hy).symm

private theorem split_paths [DecidableEq V] (left : HasPath U A) (right : HasPath U B)
    (cut : DisconnectedOn U (A ∪ B)) :
    A.Nonempty ∧ B.Nonempty ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ U a b := by
  obtain ⟨C, a, ha, b, hb, ac, bc, side⟩ := cut
  have l := path_side C left subset_union_left side
  have r := path_side C right subset_union_right side
  obtain ⟨x, hx, y, hy, diff⟩ : ∃ x ∈ A, ∃ y ∈ B, ¬ (x ∈ C ↔ y ∈ C) := by
    rcases mem_union.mp ha with al | ar <;> rcases mem_union.mp hb with bl | br
    · exact (bc ((l a al b bl).mp ac)).elim
    · exact ⟨a, al, b, br, fun h => bc (h.mp ac)⟩
    · exact ⟨b, bl, a, ar, fun h => bc (h.mpr ac)⟩
    exact (bc ((r a ar b br).mp ac)).elim
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, fun u hu v hv uv => diff ?_⟩
  exact (l x hx u hu).trans ((side u (mem_union_left _ hu) v (mem_union_right _ hv) uv).trans
    (r v hv y hy))

variable [Fintype V] {r : V → ℕ} {i j : ℕ}

private theorem triangle_front (sym : ∀ u v, U u v ↔ U v u)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (ord : PathOrder U univ r) (size : 3 ≤ Fintype.card V) :
    ContainsP3 U (front r 3) := by
  obtain ⟨a, ha, ra⟩ := ord.onto 0 (by rw [card_univ]; omega)
  obtain ⟨b, hb, rb⟩ := ord.onto 1 (by rw [card_univ]; omega)
  obtain ⟨c, hc, rc⟩ := ord.onto 2 (by rw [card_univ]; omega)
  have ab := ord.next a ha b hb (by omega)
  have bc := ord.next b hb c hc (by omega)
  exact ⟨a, mem_front.mpr (by omega), b, mem_front.mpr (by omega), c, mem_front.mpr (by omega),
    ab, bc, fun e => by rw [e] at ra; omega, fun h => tri a b c ab bc ((sym _ _).mp h)⟩

private theorem short_end_leaf (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x) (ord : PathOrder U univ r)
    (size : 2 ≤ Fintype.card V) (span : Fintype.card V ≤ j + 3) (pos : 1 ≤ i)
    (sep : ∀ x ∈ front r i, ∀ y ∈ front (reverseRank r) j, ¬ U x y) :
    ∃ x y, ∀ v, U x v ↔ v = y := by
  obtain ⟨x, hx, rx⟩ := ord.onto 0 (by rw [card_univ]; omega)
  obtain ⟨y, hy, ry⟩ := ord.onto 1 (by rw [card_univ]; omega)
  have xy := ord.next x hx y hy (by omega)
  refine ⟨x, y, fun v => ⟨fun xv => ?_, fun e => e.symm ▸ xy⟩⟩
  have outside := mt (fun h => sep x (mem_front.mpr (by omega)) v h) (not_not.mpr xv)
  rw [mem_front, reverseRank] at outside
  have lt : r v < Fintype.card V := by simpa using ord.lt v (mem_univ _)
  have ne : r v ≠ r x := fun h => loopless x (ord.inj v (mem_univ _) x hx h ▸ xv)
  by_cases one : r v = r y
  · exact ord.inj v (mem_univ _) y hy one
  exact (tri x y v xy (ord.next y hy v (mem_univ _) (by omega)) ((sym _ _).mp xv)).elim

variable [DecidableEq V]

/-- The only short case not immediately covered by a leaf has two
vertices on the short side and two deleted vertices. The second vertex
then has degree two by triangle-freeness. -/
private theorem short_side (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x) (ord : PathOrder U univ r)
    (li : 1 ≤ i) (lj : 1 ≤ j) (span : i + j ≤ Fintype.card V)
    (short : Fintype.card V ≤ i + j + 2) (small : i ≤ 2)
    (sep : ∀ x ∈ front r i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (t : ℕ) : (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  by_cases few : Fintype.card V ≤ j + 3
  · exact traceable_leaf_spectrum U sym loopless ⟨_, ord⟩
      (short_end_leaf sym loopless tri ord (by omega) few li sep) t
  obtain ⟨a, ha, ra⟩ := ord.onto 0 (by rw [card_univ]; omega)
  obtain ⟨b, hb, rb⟩ := ord.onto 1 (by rw [card_univ]; omega)
  obtain ⟨z, hz, rz⟩ := ord.onto 2 (by rw [card_univ]; omega)
  have pair (x : V) (edge : U b x) : x = a ∨ x = z := by
    have out : x ∉ front (reverseRank r) j :=
      fun h => sep b (mem_front.mpr (by omega)) x h edge
    rw [mem_front, reverseRank] at out
    have diff : r x ≠ r b := fun h => loopless b (ord.inj x (mem_univ _) b hb h ▸ edge)
    have far : r x ≠ 3 := fun h => tri b z x (ord.next b hb z hz (by omega))
      (ord.next z hz x (mem_univ _) (by omega)) ((sym b x).mp edge)
    exact (show r x = r a ∨ r x = r z by omega).imp (ord.inj x (mem_univ _) a ha)
      (ord.inj x (mem_univ _) z hz)
  obtain ⟨bounds, _, top, _⟩ :=
    Track.traceable_no_consecutive U sym loopless ⟨_, ord⟩ (by omega)
  constructor
  · rintro ⟨D, o, rfl⟩
    exact bounds D o
  rintro ⟨lo, hi⟩
  by_cases low : t ≤ 4
  · exact traceable_through_four U sym loopless ⟨_, ord⟩ t lo (le_min low (by omega))
  by_cases max : t = cap U univ
  · rwa [max]
  by_cases pen : t = cap U univ - 1
  · have ab := ord.next a ha b hb (by omega)
    have bz := ord.next b hb z hz (by omega)
    rw [pen]
    exact penultimate U sym loopless ab bz (by rintro rfl; omega)
      (fun az => tri a b z ab bz ((sym _ _).mp az))
  have rev := reverse_order sym ord
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  have bound := cap_growth U D o _ univ (subset_univ (front (reverseRank r) j))
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_front rev j (by omega)] at bound
  exact second_vertex_band U sym loopless ord ra rb rz pair j (by omega)
    (sep a (mem_front.mpr (by omega))) (triangle_front sym tri rev (by omega)) t
    (by omega) (by omega)

/-- A disconnected remainder after deleting a contiguous block of at most
two vertices on a triangle-free Hamilton path gives the full spectrum. -/
theorem triangle_gap_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (ord : PathOrder U univ r) (i j : ℕ) (span : i + j ≤ Fintype.card V)
    (short : Fintype.card V ≤ i + j + 2)
    (cut : DisconnectedOn U (front r i ∪ front (reverseRank r) j)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  have rev := reverse_order sym ord
  obtain ⟨left, right, sep⟩ := split_paths ⟨_, front_order ord i (by omega)⟩
    ⟨_, front_order rev j (by omega)⟩ cut
  have li := (card_pos.mpr left).trans_eq (card_front ord i (by omega))
  have lj := (card_pos.mpr right).trans_eq (card_front rev j (by omega))
  by_cases small : i ≤ 2
  · exact short_side sym loopless tri ord li lj span short small sep t
  by_cases small' : j ≤ 2
  · have back : reverseRank (reverseRank r) = r := by
      funext x
      have lt : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
      unfold reverseRank
      omega
    apply short_side sym loopless tri rev lj li (by omega) (by omega) small' _ t
    rw [back]
    exact fun x hx y hy h => sep y hy x hx ((sym x y).mp h)
  exact anticomplete_spectrum U sym loopless ord i j (by omega) (by omega) span
    short sep (triangle_front sym tri ord (by omega)) (triangle_front sym tri rev (by omega)) t

/-- Deleting a cut vertex of a triangle-free traceable graph yields two
anticomplete ends, or a short end witnessing a leaf. -/
theorem triangle_cut_vertex_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (path : HasPath U univ) (cut : ∃ z, DisconnectedOn U (univ.erase z)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  obtain ⟨r, ord⟩ := path
  obtain ⟨z, cut⟩ := cut
  let i := r z
  let j := reverseRank r z
  have lt (x : V) : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  have span : i + j + 1 = Fintype.card V := by
    have := lt z
    unfold i j reverseRank
    omega
  have union : front r i ∪ front (reverseRank r) j = univ.erase z := by
    ext x
    have same : x = z ↔ r x = r z := ⟨congrArg r, ord.inj x (mem_univ _) z (mem_univ _)⟩
    have := lt x
    have := lt z
    simp only [mem_union, mem_front, mem_erase, mem_univ, and_true, Ne, same, i, j, reverseRank]
    omega
  rw [← union] at cut
  exact triangle_gap_spectrum U sym loopless tri ord i j (by omega) (by omega) cut t

/-- Deleting a consecutive pair may leave components of any positive sizes. -/
theorem triangle_cut_pair_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (ord : PathOrder U univ r) (z w : V) (next : r z + 1 = r w)
    (cut : DisconnectedOn U ((univ.erase z).erase w)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  have lt (x : V) : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  have span : r z + reverseRank r w + 2 = Fintype.card V := by
    have := lt w
    unfold reverseRank
    omega
  have union : front r (r z) ∪ front (reverseRank r) (reverseRank r w) =
      (univ.erase z).erase w := by
    ext x
    have same (u : V) : x = u ↔ r x = r u := ⟨congrArg r, ord.inj x (mem_univ _) u (mem_univ _)⟩
    have := lt x
    have := lt w
    simp only [mem_union, mem_front, mem_erase, mem_univ, and_true, Ne, same, reverseRank]
    omega
  rw [← union] at cut
  exact triangle_gap_spectrum U sym loopless tri ord _ _ (by omega) (by omega) cut t

end GPInterval.Rank
