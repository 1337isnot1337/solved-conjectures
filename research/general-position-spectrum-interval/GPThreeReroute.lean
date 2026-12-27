import GPThreeContacts

/-!
# Rerouting the initial stretch at a three-vertex cut

Choose the last non-neighbour of the endpoint of the first stretch.
Its successor is the centre of an induced three-vertex path. As such
a centre sees no separator, it must see every other vertex in the
stretch. Reversing the prefix before it leaves the suffix intact.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U : Arcs V} {I S : Finset V} {a b c : V}

/-- Only endpoints have separator contacts. If a centre had a non-neighbour,
the boundary of its closed neighbourhood would put it at an endpoint too. -/
private theorem centre_full (sym : ∀ u v, U u v ↔ U v u) (path : HasPath U I)
    (ends : ∀ x y z, ThreeTriple U I x y z → ThreeEnds U S x y z)
    (tr : ThreeTriple U I a b c) : ∀ w ∈ I, w ≠ b → U w b := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, none, _⟩ := ends _ _ _ tr
  let B := I.filter fun x => x = b ∨ U b x
  have hb := tr.2.1
  have bb : b ∈ B := mem_filter.mpr ⟨hb, .inl rfl⟩
  intro w hw wb
  by_contra miss
  have absent : w ∉ B := fun h => miss ((sym _ _).mpr ((mem_filter.mp h).2.resolve_left wb))
  obtain ⟨x, hx, y, hy, out, xy⟩ := path_connected sym path B (filter_subset _ _)
    ⟨b, bb⟩ (fun eq => absent (eq.symm ▸ hw))
  have no : ¬ (y = b ∨ U b y) := fun h => out (mem_filter.mpr ⟨hy, h⟩)
  have bx := (mem_filter.mp hx).2.resolve_left (fun e => no (.inr (e ▸ xy)))
  have byne : b ≠ y := fun e => no (.inl e.symm)
  obtain ⟨p, hp, _, _, _, bp, _⟩ := ends b x y
    ⟨hb, (mem_filter.mp hx).1, hy, bx, xy, byne, fun by' => no (.inr by')⟩
  exact none p hp bp

private theorem end_gap (sym : ∀ u v, U u v ↔ U v u) (left : ContainsP3 U I)
    (ends : ∀ x y z, ThreeTriple U I x y z → ThreeEnds U S x y z)
    (ha : a ∈ I) (contact : ∃ p ∈ S, U a p) :
    ∃ c ∈ I, a ≠ c ∧ ¬ U a c := by
  by_contra! all
  obtain ⟨x, hx, _, _, z, hz, _, _, ne, miss⟩ := left
  have ax : a ≠ x := by rintro rfl; exact miss (all z hz ne)
  have az : a ≠ z := by rintro rfl; exact miss ((sym _ _).mpr (all x hx ne.symm))
  obtain ⟨_, _, _, _, _, _, _, _, none, _⟩ := ends x a z
    ⟨hx, ha, hz, (sym _ _).mpr (all x hx ax), all z hz az, ne, miss⟩
  obtain ⟨p, hp, ap⟩ := contact
  exact none p hp ap

variable [Fintype V] [DecidableEq V] {r : V → ℕ} {M N J C : Finset V} {p q z : V}

private theorem last_gap (sym : ∀ u v, U u v ↔ U v u)
    (cut : ThreeCut U r I M N J p q z C)
    (ends : ∀ x y w, ThreeTriple U I x y w → ThreeEnds U {p,q,z} x y w)
    (last : r a + 1 = r p) :
    ∃ b c, ThreeTriple U I a b c ∧ r c + 1 = r b ∧ r b < r a ∧
      ∀ x, r x = 0 → U x b := by
  classical
  have ha := (cut.fst a).mpr (by omega)
  have ap := cut.ord.next a (mem_univ _) p (mem_univ _) last
  obtain ⟨d, hd, ad, miss⟩ := end_gap sym cut.left ends ha ⟨p, by simp, ap⟩
  let T := I.filter fun x => a ≠ x ∧ ¬ U a x
  obtain ⟨c, hc, high⟩ := exists_max_image T r ⟨d, mem_filter.mpr ⟨hd, ad, miss⟩⟩
  obtain ⟨ci, ne, gap⟩ := mem_filter.mp hc
  have ca : r c < r a := by
    have := (cut.fst _).mp ci
    have : r a ≠ r c := fun e => ne ((cut.eqr _ _).mpr e)
    omega
  obtain ⟨b, hb, atb⟩ := cut.ord.onto (r c+1) (by
    have := cut.ord.lt a (mem_univ _)
    omega)
  have bc := (sym _ _).mpr (cut.ord.next c (mem_univ _) b hb atb.symm)
  have ab : a ≠ b := fun h => gap (h.symm ▸ bc)
  have ba : r b < r a := by
    have : r a ≠ r b := fun e => ab ((cut.eqr _ _).mpr e)
    omega
  have bi := (cut.fst b).mpr (by omega)
  have link : U a b := by
    by_contra no
    have := high b (mem_filter.mpr ⟨bi, ab, no⟩)
    omega
  have tr : ThreeTriple U I a b c := ⟨ha, bi, ci, link, bc, ne, gap⟩
  refine ⟨b, c, tr, atb.symm, ba, ?_⟩
  intro x zero
  exact centre_full sym cut.fst_path ends tr x ((cut.fst x).mpr (by omega)) (by rintro rfl; omega)

/-- Reversing before b starts at c and preserves all four stretches as sets. -/
private theorem start_at (sym : ∀ u v, U u v ↔ U v u) (cut : ThreeCut U r I M N J p q z C)
    (step : r c + 1 = r b) (bp : r b < r p) (head : ∀ x, r x = 0 → U x b) :
    ∃ s, ThreeCut U s I M N J p q z C ∧ s c = 0 := by
  obtain ⟨x, _, first⟩ := cut.ord.onto 0 (by have := cut.ord.lt p (mem_univ _); omega)
  have pq := cut.pq
  have qz := cut.qz
  have ord := turn_prefix sym cut.ord first (head x first)
  refine ⟨_, ⟨ord, ?_, ?_, ?_, ?_, ?_, ?_, cut.split, cut.ci, cut.cj, cut.left, cut.right⟩, ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · intro v; rw [cut.fst]; split_ifs <;> omega
  · intro v; rw [cut.mid]; split_ifs <;> omega
  · intro v; rw [cut.nxt]; split_ifs <;> omega
  · intro v; rw [cut.lst]; split_ifs <;> omega
  split <;> omega

/-- In reverse order, I without c is the interval strictly between p and c. -/
private theorem from_p (sym : ∀ u v, U u v ↔ U v u) (cut : ThreeCut U r I M N J p q z C)
    (hc : c ∈ I) (first : r c = 0) :
    ∃ f, PathOrder U (I.erase c) f ∧ ∀ v ∈ I.erase c, f v = 0 → U p v := by
  have rev := reverse_order sym cut.ord
  have cp := (cut.fst c).mp hc
  have early : reverseRank r p < reverseRank r c := by
    have := cut.lt p
    unfold reverseRank
    omega
  have inside (v) : v ∈ I.erase c ↔ reverseRank r p + 1 ≤ reverseRank r v ∧
      reverseRank r v < reverseRank r c := by
    have := cut.lt v
    have := cut.lt p
    rw [mem_erase, ne_eq, cut.eqr, cut.fst]
    unfold reverseRank
    omega
  refine ⟨_, middle_order rev _ _ _ early (by simpa using (rev.lt c (mem_univ _)).le)
    inside, ?_⟩
  intro v hv zero
  have := (inside v).mp hv
  exact rev.next p (mem_univ _) v (mem_univ _) (by omega)

/-- Turning before q puts the reversed first middle stretch before p. -/
private theorem turn_q (sym : ∀ u v, U u v ↔ U v u) (cut : ThreeCut U r I M N J p q z C)
    (inside : M ⊆ C) (tr : ContainsP3 U M) (first : r c = 0) (edge : U c q) :
    ∃ s, ThreeCut U s M I N J p q z C := by
  have pq := cut.pq
  have qz := cut.qz
  refine ⟨_, turn_prefix sym cut.ord first edge, ?_, ?_, ?_, ?_, ?_, ?_,
    cut.split, inside, cut.cj, tr, cut.right⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · intro v; rw [cut.mid]; split_ifs <;> omega
  · intro v; rw [cut.fst]; split_ifs <;> omega
  · intro v; rw [cut.nxt]; split_ifs <;> omega
  intro v; rw [cut.lst]; split_ifs <;> omega

/-- Turning before z also reverses the order of the first two separators. -/
private theorem turn_z (sym : ∀ u v, U u v ↔ U v u) (cut : ThreeCut U r I M N J p q z C)
    (inside : N ⊆ C) (tr : ContainsP3 U N) (first : r c = 0) (edge : U c z) :
    ∃ s, ThreeCut U s N M I J q p z C := by
  have pq := cut.pq
  have qz := cut.qz
  refine ⟨_, turn_prefix sym cut.ord first edge, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [insert_comm q p]; exact cut.split, inside, cut.cj, tr, cut.right⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · intro v; rw [cut.nxt]; split_ifs <;> omega
  · intro v; rw [cut.mid]; split_ifs <;> omega
  · intro v; rw [cut.fst]; split_ifs <;> omega
  intro v; rw [cut.lst]; split_ifs <;> omega

/-- In either rerouting, the two original middle stretches and the
last stretch remain available. The omitted part of I can be appended
at p to a connector using c. -/
theorem three_reroute {t : ℕ} (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (all : M ∪ N ⊆ C) (tm : ContainsP3 U M) (tn : ContainsP3 U N) :
    ∃ a b c y, ThreeTriple U I a b c ∧ U a p ∧ U c y ∧ (y = q ∨ y = z) ∧
      (∃ f, PathOrder U (I.erase c) f ∧ ∀ v ∈ I.erase c, f v = 0 → U p v) ∧
      ((∃ s, ThreeCut U s M I N J p q z C) ∨ ∃ s, ThreeCut U s N M I J q p z C) := by
  have mc : M ⊆ C := subset_union_left.trans all
  have nc : N ⊆ C := subset_union_right.trans all
  have ends (u v w) (tr : ThreeTriple U I u v w) : ThreeEnds U {p,q,z} u v w :=
    three_ends m sc (.inl rfl) mc tm tr
  obtain ⟨d, hd, _⟩ := sc.left
  have := (sc.fst d).mp hd
  obtain ⟨a, ha, pos⟩ := sc.ord.onto (r p - 1) (by have := sc.ord.lt p (mem_univ _); omega)
  have last : r a + 1 = r p := by omega
  have ap := sc.ord.next a ha p (mem_univ _) last
  obtain ⟨b, c, tr, step, early, head⟩ := last_gap m.sym sc ends last
  obtain ⟨_, cut, first⟩ := start_at m.sym sc step (by omega) head
  obtain ⟨x, _, y, hy, xy, _, cy, unique, _⟩ := ends a b c tr
  have px := unique p (by simp) ap
  subst x
  simp only [mem_insert, mem_singleton] at hy
  have choice := hy.resolve_left xy.symm
  refine ⟨a, b, c, y, tr, ap, cy, choice, from_p m.sym cut tr.2.2.1 first, ?_⟩
  rcases choice with rfl | rfl
  · exact .inl (turn_q m.sym cut mc tm first cy)
  exact .inr (turn_z m.sym cut nc tn first cy)

end GPInterval.Rank.Pair
