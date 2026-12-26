import GPPairEnds
import GPEndpointUpper
import GPEndpointLower
import GPEndpointSingle
import GPEndpointClique

/-!
# A cut vertex after deleting the endpoint of a Hamilton path

Read the Hamilton path as q, L, p, W. If deleting p and q disconnects
the graph then L and W are nonempty and anticomplete. Their terminal
segments, read away from p, supply the upper range. For the lower
range we use a terminal clique of W and the one-side transfer with
q meeting the left segment, even when p and q are nonadjacent.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
    {i j k : ℕ} {p q : V}

private theorem left_gap (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (first : r q = 0) (size : i+1 ≤ Fintype.card V)
    (inc : ¬ Clique U (leftEnd r q i)) :
    ∃ a, 3 ≤ a ∧ a ≤ i ∧ ContainsP3 U (leftEnd r q a) ∧ a ≤ cap U (leftEnd r q i) := by
  classical
  have ex : ∃ a, ¬ Clique U (leftEnd r q a) := ⟨i, inc⟩
  let a := Nat.find ex
  have ai : a ≤ i := Nat.find_min' ex inc
  have sz : (leftEnd r q a).card = a := card_leftEnd ord q first (by omega)
  have p3 : ContainsP3 U (leftEnd r q a) :=
    (clique_or_path sym ⟨_, leftEnd_order ord q first (by omega)⟩).resolve_left (Nat.find_spec ex)
  have lo : 3 ≤ a := by
    obtain ⟨x, hx, y, hy, z, hz, xy, yz, xz, _⟩ := p3
    have ne : x ≠ y := by rintro rfl; exact loopless _ xy
    have ne' : y ≠ z := by rintro rfl; exact loopless _ yz
    have sub : ({x,y,z} : Finset V) ⊆ leftEnd r q a := by simp [insert_subset_iff, hx, hy, hz]
    simpa [ne, ne', xz] using (card_le_card sub).trans_eq sz
  have cl : Clique U (leftEnd r q (a-1)) :=
    not_not.mp (Nat.find_min ex (show a-1 < a by omega))
  obtain ⟨v, _, hv⟩ := ord.onto a (by rw [card_univ]; omega)
  have split : leftEnd r q a = insert v (leftEnd r q (a-1)) := by
    ext x
    have same : x = v ↔ r x = r v := ⟨congrArg r, ord.inj x (mem_univ _) v (mem_univ _)⟩
    rw [mem_insert, mem_leftEnd ord q first, mem_leftEnd ord q first, same]
    omega
  obtain ⟨D, o, tr⟩ := clique_add_transitive U sym loopless _ cl v
    (by rw [mem_leftEnd ord q first]; omega)
  have sub : leftEnd r q a ⊆ leftEnd r q i := by
    intro x hx
    rw [mem_leftEnd ord q first] at hx ⊢
    omega
  exact ⟨a, lo, ai, p3, sz.symm.trans_le (trans_bound o sub (by rwa [split]))⟩

/-- If only one vertex of the terminal clique meets the preceding
segment, it is the first vertex of the clique. Moving the cut there
reduces the problem to a clique on the right. -/
private theorem contacts (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (first : r q = 0)
    (pi : r p = i+1) (span : i+j+2 = Fintype.card V)
    (sep : ∀ x ∈ leftEnd r q i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (gap : Gap U (reverseRank r) j k) (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ cap U univ) :
    let W := front (reverseRank r) j
    let K := front (reverseRank r) k
    (∃ D, Orients U D ∧ score D = t) ∨
      ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧ (∃ x ∈ insert p (W \ K), U x u) ∧
        (∃ x ∈ insert p (W \ K), U x v) := by
  intro W K
  have kl := gap.lo
  have kj := gap.hi
  let d := Fintype.card V - k - 1
  have stepped : d + (k-1) + 2 = Fintype.card V := by unfold d; omega
  obtain ⟨z, _, rz⟩ := ord.onto (d+1) (by rw [card_univ]; omega)
  obtain ⟨x, _, rx⟩ := ord.onto d (by rw [card_univ]; omega)
  have hz : z ∈ K := by rw [mem_front, reverseRank]; omega
  have hx : x ∈ W \ K := by rw [mem_sdiff, mem_front, mem_front, reverseRank]; omega
  have xz := ord.next x (mem_univ _) z (mem_univ _) (by omega)
  by_cases other : ∃ v ∈ K, z ≠ v ∧ ∃ y ∈ insert p (W \ K), U y v
  · obtain ⟨v, hv, ne, adj⟩ := other
    exact .inr ⟨z, hz, v, hv, ne, ⟨x, mem_insert_of_mem hx, xz⟩, adj⟩
  have sub : front (reverseRank r) (k-1) ⊆ K :=
    fun _ h => mem_front.mpr ((mem_front.mp h).trans_le (Nat.sub_le _ _))
  have cl : Clique U (front (reverseRank r) (k-1)) :=
    fun u hu v hv => gap.cl u (sub hu) v (sub hv)
  left
  refine endpoint_clique sym loopless ord z q first d (k-1) rz stepped ?_
    (by omega) (by omega) (.inr cl) t lo hi
  intro y hy v hv e
  have rank := mem_front.mp hv
  unfold reverseRank at rank
  have ne : z ≠ v := by rintro rfl; omega
  have vw : v ∈ W := by rw [mem_front, reverseRank]; omega
  rw [mem_leftEnd ord q first] at hy
  by_cases early : r y < i+1
  · exact sep y ((mem_leftEnd ord q first).mpr ⟨hy.1, early⟩) v vw e
  refine other ⟨v, sub hv, ne, y, ?_, e⟩
  by_cases eq : r y = r p
  · exact mem_insert.mpr (.inl (ord.inj y (mem_univ _) p (mem_univ _) eq))
  apply mem_insert_of_mem
  rw [mem_sdiff, mem_front, mem_front, reverseRank]
  omega

private theorem endpoint_band (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (first : r q = 0)
    (pi : r p = i+1) (span : i+j+2 = Fintype.card V)
    (sep : ∀ x ∈ leftEnd r q i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (li : 1 ≤ i) (lj : 1 ≤ j)
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ cap U univ)
    (bound : t ≤ cap U (leftEnd r q i) + cap U (front (reverseRank r) j)) :
    ∃ D, Orients U D ∧ score D = t := by
  by_cases cl : Clique U (leftEnd r q i) ∨ Clique U (front (reverseRank r) j)
  · exact endpoint_clique sym loopless ord p q first i j pi span sep li lj cl t lo hi
  obtain ⟨a, la, ai, left, big⟩ := left_gap sym loopless ord first (by omega) (not_or.mp cl).1
  obtain ⟨k, gap⟩ := first_gap sym loopless (reverse_order sym ord) (by omega) (not_or.mp cl).2
  have kj := gap.hi
  by_cases high : a + (k+1) + 1 ≤ t
  · exact endpoint_upper sym loopless ord q first i j a (k+1) span sep ai kj
      left gap.p3 t high bound
  by_cases low : t ≤ k+2
  · exact terminal_low sym loopless ord (by omega) gap.cl t lo low
  by_cases mid : t = k+3
  · rw [mid]
    exact endpoint_single sym loopless ord p q first i j k pi span sep gap.lo kj gap.cl (la.trans big)
  rcases contacts sym loopless ord first pi span sep gap t lo hi with done | meet
  · exact done
  have base := endpoint_base sym loopless ord p q first i j pi span sep
  obtain ⟨path, size, suffix⟩ := terminal_path sym ord (by omega) kj.le
  have start (x) (hx : x ∈ front (reverseRank r) j)
      (zero : r x - (Fintype.card V - j) = 0) : U p x := by
    rw [mem_front, reverseRank] at hx
    exact ord.next p (mem_univ _) x (mem_univ _) (by omega)
  obtain ⟨F, o, lower, upper, ok⟩ := entry_side sym loopless path
    (disjoint_left.mp base.aw base.hp) start k gap.lo (kj.trans_eq size.symm) _ suffix gap.cl meet
  obtain ⟨x, hx, rank⟩ := ord.onto 1 (by rw [card_univ]; omega)
  have touch : ∃ x ∈ insert p (leftEnd r q i), U x q :=
    ⟨x, mem_insert_of_mem ((mem_leftEnd ord q first).mpr (by omega)),
      (sym q x).mp (ord.next q (mem_univ _) x hx (by omega))⟩
  have out : p ∉ leftEnd r q i := by rw [mem_leftEnd ord q first]; omega
  exact transfer_avoid base touch o ok t (by omega) (by rw [erase_insert out]; omega)

end GPInterval.Rank.Pair

namespace GPInterval.Rank
open Finset Pair

variable {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}

/-- The orientation spectrum is a full interval whenever deleting the
initial vertex q of a Hamilton path leaves a graph with cut vertex p.
A path with q last can first be reversed. -/
theorem endpoint_cut_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (p q : V) (first : r q = 0)
    (cut : DisconnectedOn U ((univ.erase q).erase p)) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  have lt (x : V) : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  have lp := lt p
  have same (x y : V) : x = y ↔ r x = r y :=
    ⟨congrArg r, ord.inj x (mem_univ _) y (mem_univ _)⟩
  have pos : 0 < r p := by
    by_contra neg
    have full : leftEnd r q 0 ∪ leftEnd r q (Fintype.card V - 1) =
        (univ.erase q).erase p := by
      ext x
      have := lt x
      simp only [mem_union, mem_leftEnd ord q first, mem_erase, mem_univ, and_true, Ne, same]
      omega
    rw [← full] at cut
    have ne := (split_paths ⟨_, leftEnd_order ord q first (by omega)⟩
      ⟨_, leftEnd_order ord q first (by omega)⟩ cut).1
    have := ne.card_pos
    rw [card_leftEnd ord q first (by omega)] at this
    omega
  let i := r p - 1
  let j := reverseRank r p
  have pi : r p = i+1 := by unfold i; omega
  have span : i+j+2 = Fintype.card V := by unfold j reverseRank; omega
  have cover : leftEnd r q i ∪ front (reverseRank r) j = (univ.erase q).erase p := by
    ext x
    have := lt x
    simp only [mem_union, mem_leftEnd ord q first, mem_front, mem_erase,
      mem_univ, and_true, Ne, same, reverseRank]
    omega
  rw [← cover] at cut
  have rev := reverse_order sym ord
  obtain ⟨left, right, sep⟩ := split_paths ⟨_, leftEnd_order ord q first (by omega)⟩
    ⟨_, front_order rev j (by omega)⟩ cut
  have cl := card_leftEnd ord q first (i := i) (by omega)
  have cr := card_front rev j (by omega)
  have base := endpoint_base sym loopless ord p q first i j pi span sep
  have dis : Disjoint (leftEnd r q i) (front (reverseRank r) j) :=
    base.aw.mono_left (subset_insert _ _)
  exact finish_pair sym loopless ord left right dis (by omega) sep t
    (endpoint_band sym loopless ord first pi span sep
      (left.card_pos.trans_eq cl) (right.card_pos.trans_eq cr) t)

theorem endpoint_cut_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (p q : V) (first : r q = 0)
    (cut : DisconnectedOn U ((univ.erase q).erase p)) : Interval U := by
  intro D E od oe t lo hi
  have spec := endpoint_cut_spectrum U sym loopless ord p q first cut
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
