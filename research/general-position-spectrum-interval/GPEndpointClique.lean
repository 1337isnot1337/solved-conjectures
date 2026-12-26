import GPEndpointBase
import GPPairEnds
import GPPairTransfer

/-!
# A clique on either side of a cut after deleting an endpoint

A clique with one extra vertex at an end of the path supplies the low
scores. For the next scores read the opposite segment towards the cut
vertex and apply the clique transfer. The two sides together lose at
most two vertices of a maximum transitive set.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r h : V → ℕ}
  {p q : V} {A W : Finset V}

/-- If q misses the opposite segment then p alone disconnects the graph. -/
theorem endpoint_cut_vertex (base : Cut U A ∅ W p q h) (ne : W.Nonempty)
    (miss : ¬ ∃ x ∈ W, U x q) : DisconnectedOn U (univ.erase p) := by
  have pw := disjoint_left.mp base.aw base.hp
  have stay (x : V) (hx : x ∈ W) (y : V) (hy : y ∈ univ.erase p) (adj : U x y) : y ∈ W := by
    rcases base.cover y with ha | bad | hw | rfl
    · exact ((mem_erase.mp hy).1 (base.gate y ha x hx ((base.sym x y).mp adj))).elim
    · exact (notMem_empty _ bad).elim
    · exact hw
    exact (miss ⟨x, hx, adj⟩).elim
  obtain ⟨x, hx⟩ := ne
  have xp : x ≠ p := fun e => pw (e ▸ hx)
  have qp : q ≠ p := fun e => base.qa (e.symm ▸ base.hp)
  refine ⟨↑W, x, mem_erase.mpr ⟨xp, mem_univ _⟩, q, mem_erase.mpr ⟨qp, mem_univ _⟩,
    hx, base.qw, ?_⟩
  intro u hu v hv e
  exact ⟨fun uW => stay u uW v hv e, fun vW => stay v vW u hu ((base.sym u v).mp e)⟩

private theorem clique_segment (base : Cut U (insert p A) ∅ W p q h)
    (pa : p ∉ A) (adj : ∃ x ∈ insert p A, U x q) (meet : ∃ x ∈ W, U p x)
    (ord : PathOrder U univ r) (z : V) (out : z ∉ W)
    (suffix : ∀ x, x ∈ insert z W ↔ Fintype.card V - (W.card + 1) ≤ r x)
    (cl : Clique U W) (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ cap U W + cap U A) :
    ∃ D, Orients U D ∧ score D = t := by
  by_cases low : t ≤ W.card + 1
  · apply suffix_comparability_band U base.sym base.loopless ord (insert z W) ?_
      (clique_add_transitive U base.sym base.loopless W cl z out) t lo
    · rwa [card_insert_of_notMem out]
    · rwa [card_insert_of_notMem out]
  rw [clique_cap base.sym base.loopless cl] at hi
  exact transfer_clique base adj cl meet t (by omega) (by rwa [erase_insert pa])

/-- For a Hamilton path in the order q, A, p, W with nonempty
anticomplete segments A and W, a clique on either side suffices. -/
theorem endpoint_clique (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (p q : V) (first : r q = 0) (i j : ℕ)
    (pi : r p = i + 1) (span : i + j + 2 = Fintype.card V)
    (sep : ∀ x ∈ leftEnd r q i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (li : 1 ≤ i) (lj : 1 ≤ j)
    (cl : Clique U (leftEnd r q i) ∨ Clique U (front (reverseRank r) j))
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  let L := leftEnd r q i
  let R := front (reverseRank r) j
  have base := endpoint_base sym loopless ord p q first i j pi span sep
  have rev := reverse_order sym ord
  have lc : L.card = i := card_leftEnd ord q first (by omega)
  have rc : R.card = j := card_front rev _ (by omega)
  have ln : L.Nonempty := card_pos.mp (by omega)
  have rn : R.Nonempty := card_pos.mp (by omega)
  have pl : p ∉ L := by unfold L; rw [mem_leftEnd ord q first]; omega
  have pr : p ∉ R := disjoint_left.mp base.aw base.hp
  have ql : q ∉ L := fun h => base.qa (mem_insert_of_mem h)
  have dis : Disjoint L R := base.aw.mono_left (subset_insert _ _)
  by_cases near : ∃ x ∈ R, U x q
  case neg =>
    exact (cut_vertex_spectrum U sym loopless ⟨_, ord⟩
      ⟨p, endpoint_cut_vertex base rn near⟩ t).mpr ⟨lo, hi⟩
  by_cases small : t ≤ cap U L + cap U R
  case neg =>
    exact (finish_pair sym loopless ord ln rn dis (by omega) sep t
      (fun _ _ le => (small le).elim)).mpr ⟨lo, hi⟩
  have same (x y : V) : x = y ↔ r x = r y :=
    ⟨congrArg r, ord.inj x (mem_univ _) y (mem_univ _)⟩
  rcases cl with left | right
  · have back := endpoint_reverse_base sym loopless ord p q first i j pi span sep
    obtain ⟨x, hx, e⟩ := near
    obtain ⟨y, hy, ey⟩ := ord.onto i (by rw [card_univ]; omega)
    have yl : y ∈ L := (mem_leftEnd ord q first).mpr (by omega)
    have py := (sym y p).mp (ord.next y hy p (mem_univ _) (by omega))
    refine clique_segment back pr ⟨x, mem_insert_of_mem hx, e⟩ ⟨y, yl, py⟩ rev q ql ?_
      left t lo small
    intro z
    rw [mem_insert, same z q, mem_leftEnd ord q first, reverseRank]
    change _ ↔ Fintype.card V - (L.card + 1) ≤ _
    omega
  · obtain ⟨x, hx, ex⟩ := ord.onto 1 (by rw [card_univ]; omega)
    obtain ⟨y, hy, ey⟩ := ord.onto (i+2) (by rw [card_univ]; omega)
    have xl : x ∈ L := (mem_leftEnd ord q first).mpr (by omega)
    have yr : y ∈ R := mem_front.mpr (by unfold reverseRank; omega)
    have xq := (sym q x).mp (ord.next q (mem_univ _) x hx (by omega))
    have py := ord.next p (mem_univ _) y hy (by omega)
    refine clique_segment base pl ⟨x, mem_insert_of_mem xl, xq⟩ ⟨y, yr, py⟩ ord p pr ?_
      right t lo (by rwa [add_comm])
    intro z
    rw [mem_insert, same z p, mem_front, reverseRank]
    change _ ↔ Fintype.card V - (R.card + 1) ≤ _
    omega

end GPInterval.Rank.Pair
