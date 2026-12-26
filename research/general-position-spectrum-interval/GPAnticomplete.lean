import GPComparability

/-!
# Scores from anticomplete ends of a Hamilton path

Separate the two induced three-vertex paths inside the union of the chosen
end segments. Their closed neighbourhoods there are disjoint even when
they meet in the middle of the full graph. This permits the use of
`separated_score` with the intervening segment as the initial geodesic.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U D : Arcs V} {A B H : Finset V}

private theorem trans_le (o : Orients U D) (sub : A ⊆ H) (tr : TransitiveOn D A) :
    A.card ≤ cap U H := by
  classical
  unfold cap
  exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub, D, o, tr⟩)

/-- The two sides may be oriented independently because every edge within
the union stays on one side. -/
theorem anticomplete_cap [DecidableEq V] (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D)
    (dis : Disjoint A B) (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ U a b) :
    cap U (A ∪ B) = cap U A + cap U B := by
  apply le_antisymm
  · obtain ⟨S, F, sub, of', tr, sz⟩ := cap_attained U D o (A ∪ B)
    have sb : S \ A ⊆ B := fun _ h =>
      (mem_union.mp (sub (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
    rw [← sz, ← card_inter_add_card_sdiff S A]
    exact Nat.add_le_add
      (trans_le of' inter_subset_right fun u hu v hv w hw =>
        tr u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 w (mem_inter.mp hw).1)
      (trans_le of' sb fun u hu v hv w hw =>
        tr u (sdiff_subset hu) v (sdiff_subset hv) w (sdiff_subset hw))
  obtain ⟨X, E, xs, oe, tx, cx⟩ := cap_attained U D o A
  obtain ⟨Y, F, ys, of', ty, cy⟩ := cap_attained U D o B
  let G : Arcs V := fun u v => if u ∈ X ∧ v ∈ X then E u v else F u v
  have og : Orients U G := by
    intro u v
    by_cases h : u ∈ X ∧ v ∈ X
    · simpa [G, h.1, h.2] using oe u v
    have h' : ¬ (v ∈ X ∧ u ∈ X) := fun k => h k.symm
    simpa [G, h, h'] using of' u v
  have dis' := dis.mono xs ys
  rw [← cx, ← cy, ← card_union_of_disjoint dis']
  apply trans_le og (union_subset_union xs ys)
  have side {u v : V} (hu : u ∈ X ∪ Y) (hv : v ∈ X ∪ Y) (uv : G u v) :
      u ∈ X ↔ v ∈ X := by
    have adj := (og _ _).1 uv
    exact ⟨fun ux => (mem_union.mp hv).resolve_right fun vy => sep _ (xs ux) _ (ys vy) adj,
      fun vx => (mem_union.mp hu).resolve_right fun uy =>
        sep _ (xs vx) _ (ys uy) ((sym _ _).mp adj)⟩
  intro u hu v hv w hw uv vw
  by_cases vx : v ∈ X
  · have ux := (side hu hv uv).mpr vx
    have wx := (side hv hw vw).mp vx
    simp only [G, ux, vx, wx, and_self, ite_true] at uv vw ⊢
    exact tx u ux v vx w wx uv vw
  have ux := mt (side hu hv uv).mp vx
  have wx := mt (side hv hw vw).mpr vx
  simp only [G, ux, vx, false_and, ite_false] at uv vw ⊢
  exact ty _ ((mem_union.mp hu).resolve_left ux) _ ((mem_union.mp hv).resolve_left vx)
    _ ((mem_union.mp hw).resolve_left wx) uv vw

variable [Fintype V] {r : V → ℕ} {i j m n t : ℕ}

private theorem front_incl (le : m ≤ i) : front r m ⊆ front r i :=
  fun _ h => mem_front.mpr ((mem_front.mp h).trans_le le)

private theorem opposite (span : i + j ≤ Fintype.card V) :
    Disjoint (front r i) (front (reverseRank r) j) := by
  apply disjoint_left.mpr
  intro v hv hw
  have := mem_front.mp hv
  have rev := mem_front.mp hw
  unfold reverseRank at rev
  omega

variable [DecidableEq V]

private theorem intervening (ord : PathOrder U univ r) (span : i + j ≤ Fintype.card V) :
    HasPath U (univ \ (front r i ∪ front (reverseRank r) j)) := by
  refine ⟨_, middle_order ord _ i (Fintype.card V - j) (by omega) (by omega) ?_⟩
  intro x
  have lt : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_front, reverseRank]
  omega

private theorem cut_between (ord : PathOrder U univ r) (o : Orients U D) (mi : m ≤ i)
    (span : i ≤ Fintype.card V) (lo : cap U (front r m) ≤ t) (hi : t ≤ cap U (front r i)) :
    ∃ k, m ≤ k ∧ k ≤ i ∧ cap U (front r k) = t := by
  obtain ⟨k, le, eq⟩ := prefix_cut ord o i t span hi
  rcases le_total m k with mk | km
  · exact ⟨k, mk, le, eq⟩
  obtain ⟨S, E, sub, oe, tr, sz⟩ := cap_attained U D o (front r k)
  have := trans_le oe (sub.trans (front_incl km)) tr
  exact ⟨m, le_rfl, mi, by omega⟩

/-- An induced three-vertex path inside a specified vertex set. -/
def ContainsP3 (U : Arcs V) (H : Finset V) : Prop :=
  ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, U a b ∧ U b c ∧ a ≠ c ∧ ¬ U a c

omit [DecidableEq V] [Fintype V] in
private theorem away {a b c u : V} (dis : Disjoint A B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ U x y) (hu : u ∈ A) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) :
    ¬ (u = a ∨ u = b ∨ u = c ∨ U u a ∨ U u b ∨ U u c) := by
  have out := disjoint_left.mp dis hu
  exact not_or.mpr ⟨fun e => out (e.symm ▸ ha), not_or.mpr ⟨fun e => out (e.symm ▸ hb),
    not_or.mpr ⟨fun e => out (e.symm ▸ hc), not_or.mpr ⟨sep u hu a ha,
      not_or.mpr ⟨sep u hu b hb, sep u hu c hc⟩⟩⟩⟩⟩

/-- Each end can start at any shorter segment containing an induced path.
Increasing the two capacities one vertex at a time fills the range. -/
theorem anticomplete_band (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (span : i + j ≤ Fintype.card V)
    (sep : ∀ x ∈ front r i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (mi : m ≤ i) (nj : n ≤ j)
    (left : ContainsP3 U (front r m)) (right : ContainsP3 U (front (reverseRank r) n))
    (t : ℕ) (lo : cap U (front r m) + cap U (front (reverseRank r) n) ≤ t)
    (hi : t ≤ cap U (front r i) + cap U (front (reverseRank r) j)) :
    ∃ D, Orients U D ∧ score D = t := by
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  have rev := reverse_order sym ord
  obtain ⟨k, l, mk, ki, nl, lj, scoreEq⟩ : ∃ k l, m ≤ k ∧ k ≤ i ∧ n ≤ l ∧ l ≤ j ∧
      cap U (front r k) + cap U (front (reverseRank r) l) = t := by
    by_cases enough : t ≤ cap U (front r i) + cap U (front (reverseRank r) n)
    · obtain ⟨k, mk, ki, eq⟩ := cut_between (t := t - cap U (front (reverseRank r) n))
        ord o mi (by omega) (by omega) (by omega)
      exact ⟨k, n, mk, ki, le_rfl, nj, by omega⟩
    obtain ⟨l, nl, lj, eq⟩ := cut_between (t := t - cap U (front r i))
      rev o nj (by omega) (by omega) (by omega)
    exact ⟨i, l, mi, le_rfl, nl, lj, by omega⟩
  let A := front r k
  let B := front (reverseRank r) l
  have dis : Disjoint A B := opposite (by omega)
  have cross (x) (hx : x ∈ A) (y) (hy : y ∈ B) : ¬ U x y :=
    sep x (front_incl ki hx) y (front_incl lj hy)
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩ := left
  obtain ⟨d, hd, e, he, f, hf, de, ef, df, gap⟩ := right
  have s : front r m ⊆ A ∪ B := (front_incl mk).trans subset_union_left
  have z : front (reverseRank r) n ⊆ A ∪ B := (front_incl nl).trans subset_union_right
  apply separated_score U sym loopless (A ∪ B) (intervening ord (by omega))
    (s ha) (s hb) (s hc) ab bc ac no (z hd) (z he) (z hf) de ef df gap _
    ((anticomplete_cap sym o dis cross).trans scoreEq)
  intro u hu near
  rcases mem_union.mp hu with ua | ub
  · exact away dis cross ua (front_incl nl hd) (front_incl nl he) (front_incl nl hf)
  exact (away dis.symm (fun x hx y hy h => cross y hy x hx ((sym _ _).mp h)) ub
    (front_incl mk ha) (front_incl mk hb) (front_incl mk hc) near).elim

/-! ## The fifth score

Use the first three vertices and the last one as H. Its only edges meet
the centre of the induced path. Starting at a neighbour of the centre if
one is available makes the centre extremal for the first-entry distances.
This gives score five via the one-path ordering argument.
-/

private theorem star_entry (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (b : V) (meet : ∀ x ∈ H, ∀ y ∈ H, U x y → x = b ∨ y = b)
    (f : V → ℕ) (extreme : (∀ x ∈ H, f b ≤ f x) ∨ (∀ x ∈ H, f x ≤ f b)) :
    ∃ D, Orients U D ∧ TransitiveOn D H ∧
      ∀ x ∈ H, ∀ y ∈ H, D x y → f y ≤ f x := by
  classical
  let low := ∀ x ∈ H, f b ≤ f x
  let k (x : V) := if x = b then if low then 0 else 2 else 1
  obtain ⟨D, o, dec, _⟩ := key_order sym loopless k
  have dir (x) (hx : x ∈ H) (y) (hy : y ∈ H) (xy : D x y) :
      (x = b ∧ y ≠ b ∧ ¬ low) ∨ (x ≠ b ∧ y = b ∧ low) := by
    have edge := (o x y).1 xy
    have ne : x ≠ y := fun e => loopless y (e ▸ edge)
    have le := dec x y xy
    rcases meet x hx y hy edge with rfl | rfl
    · exact .inl ⟨rfl, ne.symm, fun h => by simp [k, ne.symm, h] at le⟩
    refine .inr ⟨ne, rfl, ?_⟩
    by_contra h
    simp [k, ne, h] at le
  refine ⟨D, o, ?_, ?_⟩
  · intro x hx y hy z hz xy yz
    rcases dir x hx y hy xy with ⟨_, a, c⟩ | ⟨_, a, c⟩ <;>
      rcases dir y hy z hz yz with ⟨e, _, g⟩ | ⟨e, _, g⟩ <;> contradiction
  intro x hx y hy xy
  rcases dir x hx y hy xy with ⟨rfl, _, h⟩ | ⟨_, rfl, h⟩
  · exact extreme.resolve_left h y hy
  exact h x hx

private theorem end_five (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (size : 5 ≤ Fintype.card V)
    (left : ContainsP3 U (front r 3))
    (sep : ∀ x ∈ front r 3, ∀ y ∈ front (reverseRank r) 1, ¬ U x y) :
    ∃ D, Orients U D ∧ score D = 5 := by
  let A := front r 3
  let B := front (reverseRank r) 1
  let H := A ∪ B
  have ca : A.card = 3 := card_front ord _ (by omega)
  have cb : B.card = 1 := card_front (reverse_order sym ord) _ (by omega)
  have dis : Disjoint A B := opposite (by omega)
  have sz : H.card = 4 := by rw [show H = A ∪ B from rfl, card_union_of_disjoint dis, ca, cb]
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, gap⟩ := left
  have cover : A = {a,b,c} := by
    have ne : a ≠ b := fun e => loopless b (e ▸ ab)
    have ne' : b ≠ c := fun e => loopless c (e ▸ bc)
    exact (eq_of_subset_of_card_le (show ({a,b,c} : Finset V) ⊆ A by
      simp [insert_subset_iff, A, ha, hb, hc]) (by simp [ca, ne, ne', ac])).symm
  have meet (x) (hx : x ∈ H) (y) (hy : y ∈ H) (xy : U x y) : x = b ∨ y = b := by
    rcases mem_union.mp hx with xa | xb <;> rcases mem_union.mp hy with ya | yb
    · rw [cover] at xa ya
      simp only [mem_insert, mem_singleton] at xa ya
      rcases xa with rfl | rfl | rfl <;> rcases ya with rfl | rfl | rfl <;>
        first | exact .inl rfl | exact .inr rfl | exact (loopless _ xy).elim |
          exact (gap xy).elim | exact (gap ((sym _ _).mp xy)).elim
    · exact (sep x xa y yb xy).elim
    · exact (sep y ya x xb ((sym _ _).mp xy)).elim
    have e := card_le_one.mp cb.le x xb y yb
    exact (loopless y (e ▸ xy)).elim
  have sub : A ⊆ H := subset_union_left
  obtain ⟨z, hz, ext⟩ : ∃ z, z ∉ H ∧ (U z b ∨ ∀ v, v ∉ H → ¬ U v b) := by
    by_cases seen : ∃ z, z ∉ H ∧ U z b
    · obtain ⟨z, hz, e⟩ := seen
      exact ⟨z, hz, .inl e⟩
    have missing : ∃ z, z ∉ H := by
      by_contra! all
      rw [eq_univ_of_forall all, card_univ] at sz
      omega
    obtain ⟨z, hz⟩ := missing
    exact ⟨z, hz, .inr fun v hv e => seen ⟨v, hv, e⟩⟩
  have path : HasPath U (univ \ H) := intervening ord (by omega)
  obtain ⟨D, st, hi⟩ := entry_start sym loopless path z hz (fun f near far =>
    star_entry sym loopless b meet f (ext.imp (near b (sub hb)) (far b (sub hb))))
  obtain ⟨F, o, tr, _⟩ := star_entry sym loopless b meet (fun _ => 0) (.inl fun _ _ => le_rfl)
  obtain ⟨_, _, incl, _, _, eq⟩ := cap_attained U D st.o H
  have full := le_antisymm (eq ▸ card_le_card incl) (trans_le o (Subset.refl _) tr)
  obtain ⟨E, oe, scoreE⟩ := cut_score U sym loopless H (sub ha) (sub hb) (sub hc)
    ab bc ac gap st (by omega)
  exact ⟨E, oe, by omega⟩

/-- Every score from two through the sum of the two end capacities occurs
when the two ends are anticomplete and their outer triples induce paths. -/
theorem anticomplete_scores (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (i j : ℕ)
    (li : 3 ≤ i) (lj : 3 ≤ j) (span : i + j ≤ Fintype.card V)
    (sep : ∀ x ∈ front r i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (left : ContainsP3 U (front r 3)) (right : ContainsP3 U (front (reverseRank r) 3))
    (t : ℕ) (lo : 2 ≤ t)
    (hi : t ≤ cap U (front r i) + cap U (front (reverseRank r) j)) :
    ∃ D, Orients U D ∧ score D = t := by
  by_cases small : t ≤ 4
  · exact traceable_through_four U sym loopless ⟨_, ord⟩ t lo (le_min small (by omega))
  by_cases five : t = 5
  · subst t
    exact end_five sym loopless ord (by omega) left
      (fun x hx y hy => sep x (front_incl li hx) y (front_incl (by omega) hy))
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  have bound (q : V → ℕ) (order : PathOrder U univ q) : cap U (front q 3) ≤ 3 := by
    obtain ⟨_, _, sub, _, _, eq⟩ := cap_attained U D o (front q 3)
    rw [← eq]
    exact (card_le_card sub).trans_eq (card_front order 3 (by omega))
  exact anticomplete_band U sym loopless ord span sep li lj left right t
    ((Nat.add_le_add (bound r ord) (bound _ (reverse_order sym ord))).trans (by omega)) hi

/-- With at most two vertices between these ends only the two highest
scores could remain, and both are attained. -/
theorem anticomplete_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r) (i j : ℕ)
    (li : 3 ≤ i) (lj : 3 ≤ j) (span : i + j ≤ Fintype.card V)
    (short : Fintype.card V ≤ i + j + 2)
    (sep : ∀ x ∈ front r i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (left : ContainsP3 U (front r 3)) (right : ContainsP3 U (front (reverseRank r) 3))
    (t : ℕ) : (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  obtain ⟨bounds, _, top, _⟩ :=
    Track.traceable_no_consecutive U sym loopless ⟨_, ord⟩ (by omega)
  constructor
  · rintro ⟨D, o, rfl⟩
    exact bounds D o
  rintro ⟨lo, hi⟩
  by_cases max : t = cap U univ
  · rwa [max]
  by_cases pen : t = cap U univ - 1
  · obtain ⟨_, _, _, _, _, _, ab, bc, ac, no⟩ := left
    rw [pen]
    exact penultimate U sym loopless ab bc ac no
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  have step := cap_growth U D o _ univ
    (subset_univ (front r i ∪ front (reverseRank r) j))
  have dis : Disjoint (front r i) (front (reverseRank r) j) := opposite span
  rw [anticomplete_cap sym o dis sep, card_sdiff_of_subset (subset_univ _), card_univ,
    card_union_of_disjoint dis, card_front ord _ (by omega),
    card_front (reverse_order sym ord) _ (by omega)] at step
  exact anticomplete_scores U sym loopless ord i j li lj span sep left right t lo (by omega)

end GPInterval.Rank
