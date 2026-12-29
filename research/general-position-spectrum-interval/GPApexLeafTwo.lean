import GPHamilton

/-!
# Score two at a source

A source must be first on any geodesic containing it. If every
triple is collinear, the directed distances from the source give a
Hamilton order. Two isolated vertices are the sole exception.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {D U : Arcs V} {z : V}

private theorem avoids_source (src : ∀ v, ¬ D v z) {a : V} {n : ℕ}
    (az : a ≠ z) (geo : Two.Geo D a z n) : False := by
  cases n with
  | zero => exact az geo.1
  | succ n =>
    obtain ⟨b,_,bz⟩ := Two.geo_back geo
    exact src b bz

variable [Fintype V]

private theorem source_first (src : ∀ v, ¬ D v z) (small : score D ≤ 2)
    {a b : V} (za : z ≠ a) (zb : z ≠ b) (ab : a ≠ b) :
    Between D z a b ∨ Between D z b a := by
  have col := Two.score_triples D univ small z (mem_univ _) a (mem_univ _)
    b (mem_univ _) za zb ab
  rcases col with h | h | h | h | h | h
  · exact .inl h
  · exact .inr h
  · obtain ⟨_,_,g,_,_⟩ := Two.geo_between h
    exact (avoids_source src za.symm g).elim
  · obtain ⟨_,_,_,_,g⟩ := Two.geo_between h
    exact (avoids_source src za.symm g).elim
  · obtain ⟨_,_,g,_,_⟩ := Two.geo_between h
    exact (avoids_source src zb.symm g).elim
  obtain ⟨_,_,_,_,g⟩ := Two.geo_between h
  exact (avoids_source src zb.symm g).elim

private theorem source_distance (src : ∀ v, ¬ D v z) (small : score D ≤ 2)
    (nonempty : Fintype.card V ≠ 2 ∨ ∃ v, D z v) (a : V) : ∃ n, Two.Geo D z a n := by
  classical
  by_cases eq : z = a
  · subst a
    exact ⟨_,Two.geo_zero D z⟩
  by_cases third : ∃ b, z ≠ b ∧ a ≠ b
  · obtain ⟨b,zb,ab⟩ := third
    rcases source_first src small eq zb ab with h | h
    · obtain ⟨_,_,g,_,_⟩ := Two.geo_between h
      exact ⟨_,g⟩
    obtain ⟨_,_,_,_,g⟩ := Two.geo_between h
    exact ⟨_,g⟩
  have all : (univ : Finset V) = {z,a} := by
    ext b
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact or_iff_not_imp_left.mpr fun bz => Classical.byContradiction fun ba =>
      third ⟨b,Ne.symm bz,Ne.symm ba⟩
  have size : Fintype.card V = 2 := by rw [← card_univ,all,card_pair eq]
  obtain ⟨v,zv⟩ := nonempty.resolve_left (not_not.mpr size)
  have va : v = a := Classical.byContradiction fun h =>
    third ⟨v,fun e => src z (e.symm ▸ zv),Ne.symm h⟩
  subst v
  refine ⟨1,⟨a,zv,rfl⟩,?_⟩
  intro k lt w
  rw [show k = 0 by omega] at w
  exact eq w

/-- At score at most two the distance from a source is a Hamilton
order. In order two an outgoing arc is necessary. -/
theorem source_geodesic_order (src : ∀ v, ¬ D v z) (small : score D ≤ 2)
    (nonempty : Fintype.card V ≠ 2 ∨ ∃ v, D z v) :
    ∃ r, PathOrder D univ r ∧ r z = 0 ∧ ∀ v, Two.Geo D z v (r v) := by
  classical
  choose r geo using source_distance src small nonempty
  have zero := Two.geo_unique (geo z) (Two.geo_zero D z)
  have ordered {a b : V} (ab : a ≠ b) (h : Between D z a b) : r a < r b := by
    obtain ⟨m,n,za,p,zb⟩ := Two.geo_between h
    rw [Two.geo_unique (geo a) za,Two.geo_unique (geo b) zb]
    exact Nat.lt_add_of_pos_right (Two.geo_pos p ab)
  have inj : Function.Injective r := by
    intro a b eq
    by_contra ne
    have za : z ≠ a := by
      rintro rfl
      exact (Two.geo_pos (geo b) ne).ne (zero.symm.trans eq)
    have zb : z ≠ b := by
      rintro rfl
      exact (Two.geo_pos (geo a) (Ne.symm ne)).ne (zero.symm.trans eq.symm)
    rcases source_first src small za zb ne with h | h
    · exact (ordered ne h).ne eq
    exact (ordered (Ne.symm ne) h).ne eq.symm
  have prev (v : V) (i : ℕ) (eq : r v = i + 1) : ∃ u, r u = i ∧ D u v := by
    obtain ⟨u,g,uv⟩ := Two.geo_back (show Two.Geo D z v (i+1) by rw [← eq]; exact geo v)
    exact ⟨u,Two.geo_unique (geo u) g,uv⟩
  have below (i : ℕ) (v : V) (le : i ≤ r v) : ∃ u, r u = i := by
    induction he : r v generalizing v with
    | zero => exact ⟨v,by omega⟩
    | succ k ih =>
      by_cases eq : i = k+1
      · exact ⟨v,he.trans eq.symm⟩
      obtain ⟨u,hu,_⟩ := prev v k he
      exact ih u (by omega) hu
  obtain ⟨b,_,last⟩ := exists_max_image univ r ⟨z,mem_univ _⟩
  have full : univ.image r = range (r b + 1) := by
    ext i
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact Nat.lt_succ_of_le (last u hu)
    intro lt
    obtain ⟨u,hu⟩ := below i b (Nat.le_of_lt_succ lt)
    exact ⟨u,mem_univ _,hu⟩
  have count := congrArg card full
  rw [card_image_of_injective _ inj,card_range] at count
  refine ⟨r,⟨?_,?_,fun _ _ _ _ => @inj _ _,?_⟩,zero,geo⟩
  · intro u hu
    rw [count]
    exact Nat.lt_succ_of_le (last u hu)
  · intro i lt
    obtain ⟨u,hu⟩ := below i b (by omega)
    exact ⟨u,mem_univ _,hu⟩
  intro u _ v _ uv
  obtain ⟨a,ha,av⟩ := prev v _ uv.symm
  exact inj ha ▸ av

/-- A source or sink with an incident edge forces a spanning path
starting there when the score is at most two. -/
theorem extreme_geodesic_path (sym : ∀ u v, U u v ↔ U v u)
    (o : Orients U D) (small : score D ≤ 2) {v : V} (edge : U z v)
    (extreme : (∀ u, ¬ D u z) ∨ (∀ u, ¬ D z u)) :
    ∃ r, PathOrder U univ r ∧ r z = 0 := by
  have aux {E : Arcs V} (oe : Orients U E) (low : score E ≤ 2)
      (src : ∀ u, ¬ E u z) : ∃ r, PathOrder U univ r ∧ r z = 0 := by
    obtain ⟨r,h,first,_⟩ := source_geodesic_order src low
      (.inr ⟨v,((oe z v).2.2 edge).resolve_right (src v)⟩)
    exact ⟨r,⟨h.lt,h.onto,h.inj,fun u hu w hw eq =>
      (oe u w).1 (h.next u hu w hw eq)⟩,first⟩
  rcases extreme with src | sink
  · exact aux o small src
  have low : score (Bip.rev D) ≤ 2 := by
    obtain ⟨S,g,eq⟩ := score_max (Bip.rev D)
    rw [← eq]
    exact (score_bound D S (Bip.general_rev g)).trans small
  exact aux (Bip.orients_rev sym o) low sink

/-- The unique incident edge puts a leaf at one end of a spanning path
whenever the orientation has score at most two. -/
theorem leaf_two_path (sym : ∀ u v, U u v ↔ U v u)
    (o : Orients U D) (small : score D ≤ 2) {c : V} (edge : U z c)
    (leaf : ∀ u, U z u → u = c) : HasPath U univ := by
  obtain ⟨r,ord,_⟩ := extreme_geodesic_path sym o small edge (by
    rcases (o z c).2.2 edge with zc | cz
    · left
      intro u uz
      obtain rfl := leaf u ((sym u z).mp ((o u z).1 uz))
      exact (o _ _).2.1 zc uz
    right
    intro u zu
    obtain rfl := leaf u ((o z u).1 zu)
    exact (o _ _).2.1 cz zu)
  exact ⟨r,ord⟩

end GPInterval.Rank
