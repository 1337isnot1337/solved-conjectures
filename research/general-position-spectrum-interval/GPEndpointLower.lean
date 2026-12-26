import GPPairDefs

/-!
# A clique with two points of entry on the fixed side

The orientation by decreasing first-entry distance gives a general
position set containing the terminal clique and one preceding vertex.
The adjoined source reaches the whole preceding path and at least two
members of the clique, which gives the avoidance bound.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U : Arcs V} {W K : Finset V} {r : V → ℕ} {p : V}

/-- Use the orientation of the induced graph on W, keeping the ambient
orientation on every other edge. -/
private theorem extend_inside {D : Arcs V} {E : Arcs ↥W}
    (outer : Orients U D) (inner : Orients (fun x y : ↥W => U x y) E) :
    ∃ F, Orients U F ∧ ∀ x y : ↥W, F x y ↔ E x y := by
  classical
  let F : Arcs V := fun x y => if h : x ∈ W ∧ y ∈ W then E ⟨x, h.1⟩ ⟨y, h.2⟩ else D x y
  refine ⟨F, ?_, fun x y => ?_⟩
  · intro x y
    by_cases h : x ∈ W ∧ y ∈ W
    · simp only [F, dite_eq_left h, dite_eq_left h.symm]
      exact inner ⟨x, h.1⟩ ⟨y, h.2⟩
    have h' : ¬(y ∈ W ∧ x ∈ W) := fun hy => h hy.symm
    simp only [F, dite_eq_right h, dite_eq_right h']
    exact outer x y
  simp only [F, dite_eq_left (And.intro x.2 y.2)]

variable [Fintype V] [DecidableEq V]

private theorem entry_orientation (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : PathOrder U W r) {k : ℕ} (hi : k < W.card)
    (suffix : ∀ x, x ∈ K ↔ x ∈ W ∧ W.card ≤ r x + k) (cl : Clique U K) :
    K.card = k ∧ ∃ F, Orients U F ∧ k + 1 ≤ scoreOn F W ∧ scoreOn F W ≤ k + 2 ∧
      (∀ x ∈ W \ K, ∀ y ∈ W \ K, r x + 1 = r y → F x y) ∧
      (∀ x ∈ W \ K, ∀ y ∈ K, U x y → F x y) := by
  let G : Arcs ↥W := fun x y => U x y
  let s : ↥W → ℕ := fun x => r x
  let H := univ.filter fun x : ↥W => (x : V) ∈ K
  have sw : K ⊆ W := fun x h => ((suffix x).mp h).1
  have mem (x : ↥W) : x ∈ H ↔ (x : V) ∈ K := by simp [H]
  have univ_size : Fintype.card ↥W = W.card := Fintype.card_coe _
  have ord : PathOrder G univ s := by
    constructor
    · intro x _
      rw [card_univ, univ_size]
      exact path.lt x x.2
    · intro j hj
      rw [card_univ, univ_size] at hj
      obtain ⟨x, hx, eq⟩ := path.onto j hj
      exact ⟨⟨x, hx⟩, mem_univ _, eq⟩
    · exact fun x _ y _ eq => Subtype.ext (path.inj _ x.2 _ y.2 eq)
    exact fun x _ y _ => path.next _ x.2 _ y.2
  have initial_set : univ \ H = front s (W.card - k) := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem, suffix, x.2, mem_front, s]
    omega
  have cut : PathOrder G (univ \ H) s := by
    rw [initial_set]
    exact front_order ord _ (by omega)
  have size : H.card = k := by
    have sum := card_sdiff_add_card_eq_card (subset_univ H)
    rw [initial_set, card_front ord _ (by omega), card_univ, univ_size] at sum
    omega
  have image : H.image Subtype.val = K := by
    ext x
    constructor
    · rintro h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      exact (mem y).mp hy
    intro h
    exact mem_image.mpr ⟨⟨x, sw h⟩, (mem _).mpr h, rfl⟩
  refine ⟨by rw [← image, card_image_of_injective _ Subtype.val_injective, size], ?_⟩
  have symG : ∀ x y, G x y ↔ G y x := fun x y => sym x y
  have irrG : ∀ x, ¬ G x x := fun x => loopless x
  obtain ⟨a, _, zero⟩ := ord.onto 0 (by rw [card_univ, univ_size]; omega)
  have out : a ∉ H := by
    intro h
    have := ((suffix a).mp ((mem a).mp h)).2
    change r a = 0 at zero
    omega
  obtain ⟨E, st, rank, gen⟩ := entry_start_order symG irrG cut a out (by
    intro f _ _
    obtain ⟨D, o, dec, step⟩ := key_order symG irrG f
    refine ⟨D, o, ?_, fun x _ y _ => dec x y⟩
    intro x hx y _ z hz xy yz
    obtain ⟨ne, fwd⟩ := step x y z xy yz
    exact fwd (cl x ((mem x).mp hx) z ((mem z).mp hz) (fun e => ne (Subtype.ext e))))
  obtain ⟨D, od⟩ := simple_orientation U sym loopless
  obtain ⟨F, of', same⟩ := extend_inside od st.o
  have low := score_bound E _ gen
  rw [card_insert_of_notMem out, size] at low
  have high := st.bound
  rw [size] at high
  refine ⟨F, of', ?_, ?_, ?_, ?_⟩
  · rwa [scoreOn_subtype same]
  · rwa [scoreOn_subtype same]
  · intro x hx y hy eq
    obtain ⟨xw, xk⟩ := mem_sdiff.mp hx
    obtain ⟨yw, yk⟩ := mem_sdiff.mp hy
    exact (same ⟨x, xw⟩ ⟨y, yw⟩).mpr (rank.next _
      (mem_sdiff.mpr ⟨mem_univ _, mt (mem _).mp xk⟩) _
      (mem_sdiff.mpr ⟨mem_univ _, mt (mem _).mp yk⟩) eq)
  intro x hx y hy e
  obtain ⟨xw, xk⟩ := mem_sdiff.mp hx
  exact (same ⟨x, xw⟩ ⟨y, sw hy⟩).mpr (st.into (mt (mem _).mp xk) ((mem _).mpr hy) e)

/-- When the source and the initial segment together meet at least two
vertices of the terminal clique, every avoiding set is at least three
vertices smaller than the score of this orientation. -/
theorem entry_side (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : PathOrder U W r) (out : p ∉ W) (first : ∀ x ∈ W, r x = 0 → U p x)
    (k : ℕ) (lo : 2 ≤ k) (hi : k < W.card) (K : Finset V)
    (suffix : ∀ x, x ∈ K ↔ x ∈ W ∧ W.card ≤ r x + k) (cl : Clique U K)
    (meet : ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧ (∃ x ∈ insert p (W \ K), U x u) ∧
      (∃ x ∈ insert p (W \ K), U x v)) :
    ∃ F, Orients U F ∧ k + 1 ≤ scoreOn F W ∧ scoreOn F W ≤ k + 2 ∧ AvoidBound U F W p := by
  obtain ⟨size, F, o, lower, upper, next, cross⟩ := entry_orientation sym loopless path hi suffix cl
  refine ⟨F, o, lower, upper, ?_⟩
  let reaches (x : V) := ∃ n, Walk (sideWithSource U F W p) n p x
  have direct (x) (hx : x ∈ W) (e : U p x) : reaches x :=
    ⟨1, x, .inr ⟨rfl, hx, e⟩, rfl⟩
  have move (x) (hx : x ∈ W) (y) (hy : y ∈ W) (d : F x y) (rx : reaches x) : reaches y := by
    obtain ⟨n, w⟩ := rx
    exact ⟨n + 1, Two.append w (show Walk (sideWithSource U F W p) 1 x y from
      ⟨y, .inl ⟨d, hx, hy⟩, rfl⟩)⟩
  have initial (x) (hx : x ∈ W \ K) : reaches x := by
    induction eq : r x generalizing x with
    | zero =>
      have hw := (mem_sdiff.mp hx).1
      exact direct _ hw (first _ hw eq)
    | succ n ih =>
      obtain ⟨hw, hk⟩ := mem_sdiff.mp hx
      have lt := path.lt x hw
      obtain ⟨y, hy, ry⟩ := path.onto n (by omega)
      have ym : y ∈ W \ K := by
        refine mem_sdiff.mpr ⟨hy, fun h => hk ((suffix _).mpr ⟨hw, ?_⟩)⟩
        have := ((suffix _).mp h).2
        omega
      exact move _ hy _ hw (next _ ym _ hx (by omega)) (ih _ ym ry)
  have contact (y) (hy : y ∈ K) (adj : ∃ x ∈ insert p (W \ K), U x y) : reaches y := by
    obtain ⟨x, hx, edge⟩ := adj
    have yw := ((suffix y).mp hy).1
    by_cases hw : x ∈ W
    · have xm := (mem_insert.mp hx).resolve_left (fun e => out (e ▸ hw))
      exact move _ hw _ yw (cross _ xm _ hy edge) (initial _ xm)
    obtain rfl := (mem_insert.mp hx).resolve_right (fun h => hw (mem_sdiff.mp h).1)
    exact direct _ yw edge
  obtain ⟨u, hu, v, hv, ne, left, right⟩ := meet
  intro S sub _ avoid
  have miss (x) (rx : reaches x) : x ∉ S := by
    obtain ⟨n, w⟩ := rx
    exact fun hx => avoid x hx n w
  have sk : S ⊆ K := by
    intro x hx
    by_contra h
    exact miss x (initial x (mem_sdiff.mpr ⟨sub hx, h⟩)) hx
  have count := card_le_card (insert_subset hu (insert_subset hv sk))
  rw [card_insert_of_notMem (mt mem_insert.mp (not_or.mpr ⟨ne, miss _ (contact u hu left)⟩)),
    card_insert_of_notMem (miss _ (contact v hv right)), size] at count
  have small : S.card ≤ k - 2 := by omega
  exact (Nat.add_le_add_right small 3).trans (by rw [show k-2+3 = k+1 by omega]; exact lower)

end GPInterval.Rank.Pair
