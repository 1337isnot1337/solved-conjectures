import GPEndpointBase
import GPPairSide
import GPPairTransfer

/-!
# The score three above a terminal clique

The ordinary side construction covers every clique size at least three.
For size two a geodesic has score two and every vertex is reachable.
With zero sink bonus, a singleton witnesses both extensions in the
equality case of the transfer.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U F : Arcs V} {W S : Finset V} {r : V → ℕ} {p : V}

private theorem two_general (F : Arcs V) (size : S.card ≤ 2) : General F S := by
  intro x hx y hy z hz xy yz xz
  have := two_lt_card_iff.mpr ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩
  omega

private theorem geodesic_score (path : PathOrder U W r) (rank : Ranked F W r W.card)
    (size : 2 ≤ W.card) : scoreOn F W = 2 := by
  obtain ⟨T, sub, h⟩ := exists_subset_card_eq size
  have low := scoreOn_bound F W T sub (two_general _ h.le)
  obtain ⟨S, sw, gp, eq⟩ := scoreOn_max F W
  have rank' : Ranked (restricted F W) W r W.card :=
    ⟨rank.lt, rank.onto, fun x hx y hy e => ⟨rank.next x hx y hy e, hx, hy⟩,
      fun x y hy e => rank.step x y hy e.1⟩
  have high : S.card ≤ 2 := by
    refine rank_count _ S r 1 gp ?_ ?_
    · intro x hx y hy z hz
      exact ranked_between _ _ _ _ rank' (sw hx) (sw hy) (sw hz)
    intro i
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    exact path.inj x (sw hx) y (sw hy) (ex.trans ey.symm)
  omega

private theorem geodesic_reach (path : PathOrder U W r) (rank : Ranked F W r W.card)
    (start : ∀ x ∈ W, r x = 0 → U p x) (y : V) (hy : y ∈ W) :
    ∃ n, Walk (sideWithSource U F W p) n p y := by
  induction h : r y generalizing y with
  | zero => exact ⟨1, y, .inr ⟨rfl, hy, start y hy h⟩, rfl⟩
  | succ i ih =>
    have := path.lt y hy
    obtain ⟨x, hx, rx⟩ := path.onto i (by omega)
    obtain ⟨n, w⟩ := ih x hx rx
    have f := rank.next x hx y hy (by omega)
    have e : Walk (sideWithSource U F W p) 1 x y := ⟨y, .inl ⟨f, hx, hy⟩, rfl⟩
    exact ⟨_, Two.append w e⟩

variable [Fintype V] [DecidableEq V]

private theorem geodesic_side (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    (path : PathOrder U W r) (start : ∀ x ∈ W, r x = 0 → U p x)
    (size : 2 ≤ W.card) (q : V) :
    ∃ F e, Side U F W p q e ∧ scoreOn F W = 2 := by
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  obtain ⟨F, of', _, rank⟩ := prepare_order U D ∅ W ∅ ⟨sym, by simp⟩ o (by simp)
    (by simp [TransitiveOn]) r path
  have score := geodesic_score path rank size
  have avoid (e : ℕ) (T : Finset V) (sub : T ⊆ W) (_ : General (restricted F W) T)
      (no : ∀ x ∈ T, ∀ n, ¬ Walk (sideWithSource U F W p) n p x) :
      T.card + 2 ≤ scoreOn F W + e ∧
        (scoreOn F W + e ≤ T.card + 2 → BothWin U F W p q e) := by
    have empty : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨n, w⟩ := geodesic_reach path rank start x (sub hx)
      exact no x hx n w
    rw [empty, card_empty]
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < W.card by omega)
    refine ⟨{x}, singleton_subset_iff.mpr hx, two_general _ (by simp), ?_,
      two_general _ card_le_two, two_general _ card_le_two⟩
    rw [card_singleton]
    omega
  by_cases h : ∃ T ⊆ W, General (restricted F W) T ∧ T.card = scoreOn F W ∧
      General (sideWithSink U F W q) (insert q T)
  · exact ⟨F, 1, ⟨of', le_rfl, iff_of_true rfl h, avoid 1⟩, score⟩
  exact ⟨F, 0, ⟨of', Nat.zero_le _, iff_of_false Nat.zero_ne_one h, avoid 0⟩, score⟩

/-- Deleting the endpoint q and the separator p leaves anticomplete
path segments. A terminal clique of size k on the second segment
gives score k+3 provided the first has capacity at least three. -/
theorem endpoint_single (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (p q : V) (first : r q = 0) (i j k : ℕ)
    (pi : r p = i+1) (span : i+j+2 = Fintype.card V)
    (sep : ∀ x ∈ leftEnd r q i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (lo : 2 ≤ k) (hi : k < j) (cl : Clique U (front (reverseRank r) k))
    (left : 3 ≤ cap U (leftEnd r q i)) :
    ∃ D, Orients U D ∧ score D = k+3 := by
  let W := front (reverseRank r) j
  let s := fun x => r x - (i+2)
  have base := endpoint_base sym loopless ord p q first i j pi span sep
  have left' : 3 ≤ cap U ((insert p (leftEnd r q i)).erase p) := by
    have out : p ∉ leftEnd r q i := by rw [mem_leftEnd ord q first]; omega
    rwa [erase_insert out]
  have adj : ∃ x ∈ insert p (leftEnd r q i), U x q := by
    obtain ⟨x, hx, rx⟩ := ord.onto 1 (by rw [card_univ]; omega)
    refine ⟨x, ?_, (sym q x).mp (ord.next q (mem_univ _) x hx (by omega))⟩
    rw [mem_insert, mem_leftEnd ord q first]
    by_cases h : i = 0
    · exact .inl (ord.inj x hx p (mem_univ _) (by omega))
    exact .inr (by omega)
  have sz : W.card = j := card_front (reverse_order sym ord) j (by omega)
  have segment (x : V) : x ∈ W ↔ i+2 ≤ r x ∧ r x < Fintype.card V := by
    have : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
    unfold W
    rw [mem_front, reverseRank]
    omega
  have path : PathOrder U W s :=
    middle_order ord W _ _ (by omega) le_rfl segment
  have start (x : V) (hx : x ∈ W) (eq : s x = 0) : U p x := by
    have := (segment x).mp hx
    unfold s at eq
    exact ord.next p (mem_univ _) x (mem_univ _) (by omega)
  rcases lo.eq_or_lt with eq | lt
  · obtain ⟨F, e, side, sc⟩ := geodesic_side sym loopless path start (by omega) q
    exact transfer (W := W) base adj side (k+3) (by omega) (by omega)
  obtain ⟨x, hx, eq⟩ := path.onto 0 (by omega)
  have meet : ∃ x ∈ W, U p x := ⟨x, hx, start x hx eq⟩
  have clique : Clique U (W.filter fun x => W.card ≤ s x + k) := by
    have sub : (W.filter fun x => W.card ≤ s x + k) ⊆ front (reverseRank r) k := by
      intro y hy
      obtain ⟨hy, e⟩ := mem_filter.mp hy
      have := (segment y).mp hy
      unfold s at e
      rw [mem_front, reverseRank]
      omega
    exact fun y hy z hz => cl y (sub hy) z (sub hz)
  obtain ⟨F, o, low, high, avoid⟩ := side_orientation sym loopless path
    (disjoint_left.mp base.aw base.hp) meet k lt (by omega) clique
  exact transfer_avoid (W := W) base adj o avoid (k+3) (by omega) (by omega)

end GPInterval.Rank.Pair
