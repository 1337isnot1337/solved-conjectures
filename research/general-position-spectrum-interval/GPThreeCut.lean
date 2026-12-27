import GPThreeJoint
import GPThreeSplit
import GPThreeMiddles

/-!
# Three separating vertices between two noncomplete end segments

The two sides of the separation need not be connected. Each middle
stretch lies entirely on one side, so after reversing the Hamilton
order if necessary there are just two cases.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
    {I M N J C : Finset V} {p q z : V} {t : ℕ}

private theorem constant_side {S A : Finset V} (sym : ∀ x y, U x y ↔ U y x)
    (split : ThreeSplit U C S) (path : HasPath U A) (outside : ∀ a ∈ A, a ∉ S) :
    A ⊆ C ∨ A ⊆ univ \ C := by
  by_cases some : (A ∩ C).Nonempty
  · left
    by_cases all : A ∩ C = A
    · exact inter_eq_left.mp all
    obtain ⟨x, hx, y, hy, no, edge⟩ :=
      path_connected sym path _ inter_subset_left some all
    have yc := (split _ (outside x (mem_inter.mp hx).1) _ (outside y hy) edge).mp
      (mem_inter.mp hx).2
    exact (no (mem_inter.mpr ⟨hy, yc⟩)).elim
  exact .inr fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun h => some ⟨x, mem_inter.mpr ⟨hx,h⟩⟩⟩

theorem three_impossible (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C) : False := by
  obtain ⟨tm, tn⟩ := three_middles m sc
  rcases constant_side m.sym sc.split sc.mid_path sc.mx with hm | hm <;>
    rcases constant_side m.sym sc.split sc.nxt_path sc.nx with hn | hn
  · exact three_joint m sc (union_subset hm hn) tm tn
  · exact three_split m sc (.inl rfl) hm tm fun _ h g =>
      (mem_union.mp h).resolve_right (fun e => (mem_sdiff.mp (hn e)).2 g)
  · exact three_split m sc (.inr rfl) hn tn fun _ h g =>
      (mem_union.mp h).resolve_left (fun e => (mem_sdiff.mp (hm e)).2 g)
  exact three_joint m (sc.rev m.sym) (union_subset hn hm) tn tm

end GPInterval.Rank.Pair

namespace GPInterval.Rank
open Finset Pair

variable {V : Type*} [Fintype V] [DecidableEq V] {r : V → ℕ}

/-- If three vertices separate the two noncomplete outer stretches of
a Hamilton path, every score from two through the maximum occurs. -/
theorem three_cut_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r)
    (p q z : V) (pq : r p < r q) (qz : r q < r z) (C : Finset V)
    (split : ∀ x ∉ ({p,q,z} : Finset V), ∀ y ∉ ({p,q,z} : Finset V),
      U x y → (x ∈ C ↔ y ∈ C))
    (ci : ∀ x, r x < r p → x ∈ C) (cj : ∀ x, r z < r x → x ∉ C)
    (left : ¬ Clique U (front r (r p)))
    (right : ¬ Clique U (front (reverseRank r) (reverseRank r z))) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  have lt (v : V) : r v < Fintype.card V := by simpa using ord.lt v (mem_univ _)
  have large := lt z
  have size : 2 ≤ Fintype.card V := by omega
  have basic := Track.traceable_no_consecutive U sym loopless ⟨_, ord⟩ size
  constructor
  · rintro ⟨D, o, rfl⟩
    exact basic.1 D o
  rintro ⟨lo, hi⟩
  rcases eq_or_lt_of_le hi with rfl | high
  · exact basic.2.2.1
  by_cases low : t ≤ 4
  · have bound : cap U univ ≤ Fintype.card V := by simpa using capacity_le_card U univ
    exact traceable_through_four U sym loopless ⟨_, ord⟩ t lo (le_min low (hi.trans bound))
  by_contra missing
  have m : MissingDegree U t := ⟨sym, loopless, by omega, high, missing⟩
  let I := front r (r p)
  let J := front (reverseRank r) (reverseRank r z)
  let M := univ.filter (fun v => r p < r v ∧ r v < r q)
  let N := univ.filter (fun v => r q < r v ∧ r v < r z)
  have fst (v) : v ∈ I ↔ r v < r p := mem_front
  have lst (v) : v ∈ J ↔ r z < r v := by
    have := lt v
    unfold J
    rw [mem_front]
    unfold reverseRank
    omega
  have start : HasPath U I := ⟨_, front_order ord _ (lt p).le⟩
  have stop : HasPath U J := ⟨_, front_order (reverse_order sym ord) _
    (by unfold reverseRank; omega)⟩
  apply three_impossible m (r := r) (I := I) (M := M) (N := N) (J := J)
    (p := p) (q := q) (z := z) (C := C)
  exact ⟨ord, pq, qz, fst, by simp [M], by simp [N], lst, split,
    fun x hx => ci x ((fst x).mp hx), disjoint_left.mpr fun x hx => cj x ((lst x).mp hx),
    (clique_or_path sym start).resolve_left left, (clique_or_path sym stop).resolve_left right⟩

theorem three_cut_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r)
    (p q z : V) (pq : r p < r q) (qz : r q < r z) (C : Finset V)
    (split : ∀ x ∉ ({p,q,z} : Finset V), ∀ y ∉ ({p,q,z} : Finset V),
      U x y → (x ∈ C ↔ y ∈ C))
    (ci : ∀ x, r x < r p → x ∈ C) (cj : ∀ x, r z < r x → x ∉ C)
    (left : ¬ Clique U (front r (r p)))
    (right : ¬ Clique U (front (reverseRank r) (reverseRank r z))) : Interval U := by
  intro D E od oe t lo hi
  have spec := three_cut_spectrum U sym loopless ord p q z pq qz C split ci cj left right
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
