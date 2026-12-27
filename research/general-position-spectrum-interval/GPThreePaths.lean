import GPThreeDefs
import GPMiddleReposition

/-!
# Paths through a three-vertex cut

A connector between two separators can be extended by either middle
stretch disjoint from the connector. At least one endpoint borders the
stretch, so read the connector towards that endpoint and then follow
the stretch away from it.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U : Arcs V} {P L : Finset V} {x y a b c : V} {r s : V → ℕ}

theorem ThreePath.rev (sym : ∀ u v, U u v ↔ U v u) (path : ThreePath U P x y) :
    ThreePath U P y x := by
  obtain ⟨r, ord, hx, hy, first, last⟩ := path
  exact ⟨_, turn_segment sym ord, hy, hx, by omega, by omega⟩

variable [DecidableEq V]

private theorem prepend_vertex (path : ThreePath U P a y) (fresh : x ∉ P) (edge : U x a) :
    ThreePath U (insert x P) x y := by
  obtain ⟨r, ord, ha, hy, first, last⟩ := path
  have one : PathOrder U {x} (fun _ => 0) := by constructor <;> simp
  obtain ⟨s, step, hx, hp⟩ := concatenate one ord (disjoint_singleton_left.mpr fresh) (by
    intro u hu _ v hv zero
    rw [mem_singleton.mp hu, ord.inj v hv a ha (zero.trans first.symm)]
    exact edge)
  rw [singleton_union] at step
  exact ⟨s, step, mem_insert_self .., mem_insert_of_mem hy, hx _ (mem_singleton_self _),
    by rw [hp _ hy, card_singleton, card_insert_of_notMem fresh]; omega⟩

theorem threePath_two (sym : ∀ u v, U u v ↔ U v u) (xy : x ≠ y) (edge : U x y) :
    ThreePath U {x,y} x y := by
  have one : ThreePath U {x} x x := by
    exact ⟨fun _ => 0, by constructor <;> simp, by simp, by simp, rfl, by simp⟩
  rw [pair_comm]
  exact ThreePath.rev sym (prepend_vertex one (by simpa using xy.symm) ((sym _ _).mp edge))

private theorem path_tail {n : ℕ} (size : (insert x P).card = n + 1) (le : P.card ≤ n) :
    x ∉ P ∧ P.card = n := by
  rw [card_insert_eq_ite] at size
  split at size
  · omega
  exact ⟨by assumption, by omega⟩

theorem threePath_three (sym : ∀ u v, U u v ↔ U v u)
    (size : ({x,a,y} : Finset V).card = 3) (xa : U x a) (ay : U a y) :
    ThreePath U {x,a,y} x y := by
  obtain ⟨out, pair⟩ := path_tail (n := 2) size (by simpa using card_insert_le a {y})
  exact prepend_vertex (threePath_two sym (card_pair_eq_two_iff.mp pair) ay) out xa

theorem threePath_four (sym : ∀ u v, U u v ↔ U v u)
    (size : ({x,a,b,y} : Finset V).card = 4) (xa : U x a) (ab : U a b) (by' : U b y) :
    ThreePath U {x,a,b,y} x y := by
  obtain ⟨out, triple⟩ := path_tail (n := 3) size <|
    (card_insert_le _ _).trans (Nat.add_le_add_right (by simpa using card_insert_le b {y}) 1)
  exact prepend_vertex (threePath_three sym triple ab by') out xa

theorem threePath_five (sym : ∀ u v, U u v ↔ U v u)
    (size : ({x,a,b,c,y} : Finset V).card = 5) (xa : U x a) (ab : U a b)
    (bc : U b c) (cy : U c y) : ThreePath U {x,a,b,c,y} x y := by
  obtain ⟨out, four⟩ := path_tail (n := 4) size (by
    have := card_insert_le a {b,c,y}
    have := card_insert_le b {c,y}
    have := card_insert_le c {y}
    have := card_singleton y
    omega)
  exact prepend_vertex (threePath_four sym four ab bc cy) out xa

/-- Traverse the connector towards x, then start the extension at a neighbour of x. -/
theorem ThreePath.extend (sym : ∀ u v, U u v ↔ U v u) (path : ThreePath U P x y)
    (ord : PathOrder U L s) (dis : Disjoint P L)
    (link : ∀ v ∈ L, s v = 0 → U x v) : ThreeExt U P L := by
  obtain ⟨r, rp, _, hx, _, last⟩ := ThreePath.rev sym path
  obtain ⟨f, step, fp, fl⟩ := concatenate rp ord dis (by
    intro u hu endp
    rw [rp.inj u hu x hx (by omega)]
    exact link)
  refine ⟨f, step, ?_⟩
  intro u hu v hv
  rw [fp _ hu, fl _ hv]
  exact (rp.lt u hu).trans_le (Nat.le_add_right _ _)

variable [Fintype V] {I M N J C : Finset V} {p q z : V}

omit [DecidableEq V] in
private theorem after_endpoint (ord : PathOrder U univ r) (ab : r a < r b)
    (inside : ∀ v, v ∈ L ↔ r a < r v ∧ r v < r b) :
    ∃ s, PathOrder U L s ∧ ∀ v ∈ L, s v = 0 → U a v := by
  have lt : r b < Fintype.card V := by simpa using ord.lt b (mem_univ _)
  refine ⟨_, middle_order ord L (r a + 1) (r b) ab lt.le (fun v => inside v), ?_⟩
  intro v hv zero
  have := (inside v).mp hv
  exact ord.next a (mem_univ _) v (mem_univ _) (by omega)

private theorem extend_piece (sym : ∀ u v, U u v ↔ U v u)
    (ord : PathOrder U univ r) (ab : r a < r b)
    (inside : ∀ v, v ∈ L ↔ r a < r v ∧ r v < r b)
    (path : ThreePath U P x y) (meet : (x = a ∨ x = b) ∨ (y = a ∨ y = b))
    (dis : Disjoint P L) : ThreeExt U P L := by
  have start (w : V) (hw : w = a ∨ w = b) :
      ∃ s, PathOrder U L s ∧ ∀ v ∈ L, s v = 0 → U w v := by
    rcases hw with rfl | rfl
    · exact after_endpoint ord ab inside
    have lt (v : V) : r v < Fintype.card V := by simpa using ord.lt v (mem_univ _)
    have := lt w
    refine after_endpoint (reverse_order sym ord) (a := w) (b := a)
      (by unfold reverseRank; omega) ?_
    intro v
    have := lt v
    rw [inside]
    unfold reverseRank
    omega
  rcases meet with hx | hy
  · obtain ⟨_, step, link⟩ := start x hx
    exact ThreePath.extend sym path step dis link
  obtain ⟨_, step, link⟩ := start y hy
  exact ThreePath.extend sym (ThreePath.rev sym path) step dis link

variable (sc : ThreeCut U r I M N J p q z C)
include sc

theorem ThreeCut.ext_mid (sym : ∀ u v, U u v ↔ U v u) (path : ThreePath U P x y)
    (hx : x ∈ ({p,q,z} : Finset V)) (hy : y ∈ ({p,q,z} : Finset V))
    (ne : x ≠ y) (dis : Disjoint P M) : ThreeExt U P M := by
  refine extend_piece sym sc.ord sc.pq sc.mid path ?_ dis
  simp only [mem_insert, mem_singleton] at hx hy
  by_contra! no
  exact ne (((hx.resolve_left no.1.1).resolve_left no.1.2).trans
    ((hy.resolve_left no.2.1).resolve_left no.2.2).symm)

theorem ThreeCut.ext_nxt (sym : ∀ u v, U u v ↔ U v u) (path : ThreePath U P x y)
    (hx : x ∈ ({p,q,z} : Finset V)) (hy : y ∈ ({p,q,z} : Finset V))
    (ne : x ≠ y) (dis : Disjoint P N) : ThreeExt U P N := by
  refine extend_piece sym sc.ord sc.qz sc.nxt path ?_ dis
  simp only [mem_insert, mem_singleton] at hx hy
  by_contra! no
  exact ne ((hx.resolve_right (fun h => h.elim no.1.1 no.1.2)).trans
    (hy.resolve_right (fun h => h.elim no.2.1 no.2.2)).symm)

/-- Read the interval from z backwards through q and M, stopping just before p. -/
theorem ThreeCut.first_ext (sym : ∀ u v, U u v ↔ U v u) :
    ThreeExt U (insert q (insert z N)) M := by
  let H := insert q (insert z N) ∪ M
  have pq := sc.pq
  have qz := sc.qz
  have lt : r z < Fintype.card V := by simpa using sc.ord.lt z (mem_univ _)
  have eq (v u : V) : v = u ↔ r v = r u :=
    ⟨congrArg r, sc.ord.inj v (mem_univ _) u (mem_univ _)⟩
  have ord : PathOrder U H (fun v => r v - (r p + 1)) := by
    refine middle_order sc.ord H (r p + 1) (r z + 1) (by omega) lt ?_
    intro v
    simp only [H, mem_union, mem_insert, sc.mid, sc.nxt, eq]
    omega
  refine ⟨_, turn_segment sym ord, ?_⟩
  intro u hu v hv
  have ltU : r u - (r p + 1) < H.card := ord.lt u (mem_union_left _ hu)
  change H.card - 1 - (r u - (r p + 1)) < H.card - 1 - (r v - (r p + 1))
  simp only [mem_insert, sc.mid, sc.nxt, eq] at hu hv
  omega

end GPInterval.Rank.Pair
