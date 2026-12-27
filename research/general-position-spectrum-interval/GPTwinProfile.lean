import GPTwinDetour
import GPTwinPath
import GPMiddleJoin
import GPMiddleStart
import GPMiddleProfileCore

/-!
# The two exterior lengths of a crossing

Keep the last vertex of the separated block while following a path
from p. At the target capacity, a missing score forces the outside
remainder to be a union of cliques. After one further step, q has
no neighbour in that remainder.
-/

namespace GPInterval.Rank.Pair.Gap
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {X P : Finset V} {p q a b : V} {t : ℕ} {s r : V → ℕ}

private theorem singleton_path (m : MissingDegree U t) (path : GapPath U t r X p q)
    (small : ¬ 2 ≤ X.card) : ∃ x, DegreePath U r p x q := by
  have count := path.card
  have gap := path.pq
  obtain ⟨x, eq⟩ := card_eq_one.mp (show X.card = 1 by omega)
  have hx : x ∈ X := by rw [eq]; simp
  have := (path.inside x).mp hx
  refine ⟨x, path.ord, by omega, by omega, ?_⟩
  intro z
  constructor
  · intro e
    apply (path.ear.adj x hx z e).resolve_left
    rw [eq, mem_singleton]
    exact fun h => m.loopless x (h ▸ e)
  rintro (rfl | rfl)
  · exact (m.sym _ _).mpr (path.ord.next _ (mem_univ _) _ (mem_univ _) (by omega))
  exact path.ord.next _ (mem_univ _) _ (mem_univ _) (by omega)

/-- The unused exterior B has t−1 vertices. Appending the next vertex
v without using q isolates q in the part of B left over. -/
private theorem stop_gate (m : MissingDegree U t) (path : GapPath U t r X p q)
    (ord : PathOrder U P s) (dis : Disjoint X P) (hp : p ∈ P) (first : s p = 0)
    (last : q ∈ P → s q + 1 = P.card) (finish : cap U ((univ \ X) \ P) + 2 ≤ t) :
    ∃ k, k ≤ P.card ∧
      let B := (univ \ X) \ before P s k
      B.card + 1 = t ∧ ¬ ContainsP3 U B ∧
      ∀ v ∈ P, s v = k → v ≠ q → ∀ w ∈ B, w ≠ v → ¬ U q w := by
  obtain ⟨y, hy, endy, yq, _, ox⟩ := path.piece m.sym
  have hq : q ∈ (univ \ X).erase p :=
    mem_erase.mpr ⟨path.ear.pq.symm, mem_sdiff.mpr ⟨mem_univ _,path.ear.qx⟩⟩
  have attach (v) (hv : v ∈ (univ \ X).erase p) (e : U y v) : v = q :=
    ((path.ear.adj y hy v e).resolve_left (mem_sdiff.mp (mem_of_mem_erase hv)).2).resolve_left
      (mem_erase.mp hv).1
  have start := middle_start m.sym m.loopless (fun D o h => m.miss ⟨D,o,h⟩)
    ox hq path.high hy attach
  obtain ⟨k, pos, le, qa, eq⟩ := middle_prefix_cap m ord hp first last path.ear.pq
    (disjoint_left.mp dis hy) start finish
  let A := before P s k
  let B := (univ \ X) \ A
  let H := insert y B
  have into : A ⊆ P := filter_subset _ _
  have pa : p ∈ A := mem_filter.mpr ⟨hp, first.trans_lt pos⟩
  have oa := (path_parts ord le).2.2
  have da : Disjoint X A := disjoint_of_subset_right into dis
  have yn : y ∉ B := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 hy
  have rem : H.erase y = B := erase_insert yn
  have qh : q ∈ H := mem_insert_of_mem (mem_sdiff.mpr ⟨mem_of_mem_erase hq,qa⟩)
  have only (z) (hz : z ∈ H) : U y z ↔ z = q := by
    refine ⟨fun e => ?_, fun h => h.symm ▸ yq⟩
    have hb := (mem_insert.mp hz).resolve_left (fun h => m.loopless y (h ▸ e))
    obtain ⟨out,late⟩ := mem_sdiff.mp hb
    exact attach z (mem_erase.mpr ⟨fun h => late (h.symm ▸ pa),out⟩) e
  have cl : ¬ ContainsP3 U B := path.gate m hy endy oa da pa first qa eq
  have no : ¬ ContainsP3 U (H.erase y) := by rwa [rem]
  have size : H.card = t := (leaf_cap m only no).symm.trans eq
  have count : B.card + 1 = t := (card_insert_of_notMem yn).symm.trans size
  refine ⟨k, le, count, cl, ?_⟩
  intro v hv vk vq w hw wv
  have vy : v ≠ y := fun h => disjoint_left.mp dis hy (h ▸ hv)
  have vh : v ∈ H := mem_insert_of_mem (mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _,fun h => disjoint_left.mp dis h hv⟩,
      fun h => (show s v < k from (mem_filter.mp h).2).ne vk⟩)
  refine one_step m (mem_insert_self ..) qh only no size vh vy vq ?_ w (rem.symm ▸ hw) wv
  have comp : univ \ H = X.erase y ∪ A := by
    ext z
    by_cases h : z = y
    · subst z
      simp [H, disjoint_left.mp da hy]
    simp only [H, B, mem_sdiff, mem_univ, true_and, mem_insert, h, false_or,
      mem_union, mem_erase, ne_eq, not_false_eq_true]
    tauto
  have step := (path_parts ord (show k + 1 ≤ P.card by have := ord.lt _ hv; omega)).2.2
  rw [sdiff_erase (mem_univ v), comp, ← union_insert, show insert v A = _ from advance ord hv vk]
  exact path.append m.sym hy endy step (disjoint_of_subset_right (filter_subset _ _) dis)
    (mem_filter.mpr ⟨hp, by omega⟩) first

/-- A complete first side would leave the attachment p with a neighbour
after taking any prefix starting at q, contradicting isolation. -/
theorem missing_side (m : MissingDegree U t) (path : GapPath U t r X p q) :
    ¬ Clique U (front r (r p + 1)) := by
  by_cases large : 2 ≤ X.card
  swap
  · obtain ⟨x, hx⟩ := singleton_path m path large
    rw [hx.px]
    exact Pair.missing_side m hx
  intro cl
  let L := front r (r p + 1)
  let P := (univ \ X) \ L
  have gap := path.pq
  have lt := path.lt q
  have side := (path.sides large).1
  have sub : L ⊆ univ \ X := by
    intro u hu
    have le : r u < r p + 1 := mem_front.mp hu
    simp only [mem_sdiff, mem_univ, true_and, path.inside]
    omega
  have mem (u) : u ∈ P ↔ r q ≤ r u := by
    simp only [P, L, mem_sdiff, mem_univ, true_and, path.inside, mem_front]
    omega
  let s := fun u => r u - r q
  have ord : PathOrder U P s := by
    apply middle_order path.ord P (r q) (Fintype.card V) lt.le le_rfl
    intro u
    rw [mem]
    have := path.lt u
    omega
  have dis : Disjoint X P :=
    disjoint_left.mpr fun _ h hb => (mem_sdiff.mp (mem_sdiff.mp hb).1).2 h
  have bound := path.left m cl
  have card : L.card = r p + 1 := card_front path.ord _ (path.lt p)
  have left : (univ \ X) \ P = L := Finset.sdiff_sdiff_eq_self sub
  have finish : cap U ((univ \ X) \ P) + 2 ≤ t := by
    rw [left]
    have := capacity_le_card U L
    omega
  have out : p ∉ P := fun h => by have := (mem p).mp h; omega
  obtain ⟨k, le, size, _, isolated⟩ := stop_gate m (path.rev m.sym) ord dis
    ((mem q).mpr le_rfl) (Nat.sub_self _) (fun h => (out h).elim) finish
  have more : k < P.card := by
    refine lt_of_le_of_ne le ?_
    intro e
    have done : before P s k = P := filter_eq_self.mpr fun u hu => (ord.lt _ hu).trans_eq e.symm
    rw [done, left] at size
    omega
  obtain ⟨v, hv, sv⟩ := ord.onto k more
  obtain ⟨w, _, rw⟩ := path.ord.onto 0 (by rw [card_univ]; omega)
  have pl : p ∈ L := mem_front.mpr (Nat.lt_succ_self _)
  have wl : w ∈ L := mem_front.mpr (by omega)
  have nw : w ∉ P := fun h => (mem_sdiff.mp h).2 wl
  have keep : w ∈ (univ \ X) \ before P s k :=
    mem_sdiff.mpr ⟨sub wl, fun h => nw (mem_filter.mp h).1⟩
  exact isolated v hv sv (fun e => out (e ▸ hv)) w keep (fun e => nw (e.symm ▸ hv))
    (cl _ pl _ wl (fun e => by have := congrArg r e; omega))

/-- For every admissible crossing the strict outer parts are cliques
and their total size is t−2 or t−3. -/
theorem profile (m : MissingDegree U t) (path : GapPath U t r X p q)
    (e : Admissible U t r p q a b) : Clique U (front r (r a)) ∧
    Clique U (front (reverseRank r) (reverseRank r b)) ∧
    r a + reverseRank r b + 2 ≤ t ∧ t ≤ r a + reverseRank r b + 3 := by
  have ap := e.ax
  have qb := e.xb
  have gap := path.pq
  have lb := path.lt b
  let L := front r (r a)
  let W := front (reverseRank r) (reverseRank r b)
  let P := (univ \ X) \ (L ∪ W)
  obtain ⟨s, ord, first, last⟩ := ear_detour m.sym path.ord (by omega : r p < r q)
    path.inside ap qb e.edge
  change PathOrder U P s at ord
  change s q + 1 = P.card at last
  have mem (u) : u ∈ L ∪ W ↔ r u < r a ∨ r b < r u := by
    simp only [L, W, mem_union, mem_front, reverseRank]
    have := path.lt u
    omega
  have outside : L ∪ W ⊆ univ \ X := by
    intro u hu
    have := (mem u).mp hu
    simp only [mem_sdiff, mem_univ, true_and, path.inside]
    omega
  have hp : p ∈ P := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, path.ear.px⟩,
    fun h => by have := (mem p).mp h; omega⟩
  have hq : q ∈ P := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, path.ear.qx⟩,
    fun h => by have := (mem q).mp h; omega⟩
  have dis : Disjoint X P :=
    disjoint_left.mpr fun _ h hb => (mem_sdiff.mp (mem_sdiff.mp hb).1).2 h
  have close : cap U L + cap U W + 2 ≤ t := e.close
  have finish : cap U ((univ \ X) \ P) + 2 ≤ t := by
    obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
    rw [show (univ \ X) \ P = L ∪ W from Finset.sdiff_sdiff_eq_self outside]
    exact (Nat.add_le_add_right (capacity_sum o L W) 2).trans close

  obtain ⟨k, le, size, cl, blocked⟩ := stop_gate m path ord dis hp first (fun _ => last) finish
  let A := before P s k
  let B := (univ \ X) \ A
  have sub : A ⊆ P := filter_subset _ _
  have keep : L ∪ W ⊆ B := fun _ h =>
    mem_sdiff.mpr ⟨outside h, fun ha => (mem_sdiff.mp (sub ha)).2 h⟩
  have rev := path.rev m.sym
  have left : Clique U L := piece_clique m.sym cl (subset_union_left.trans keep)
    ⟨_, front_order path.ord _ (path.lt a).le⟩
  have right : Clique U W := piece_clique m.sym cl (subset_union_right.trans keep)
    ⟨_, front_order rev.ord _ (rev.lt b).le⟩
  have lc : L.card = r a := card_front path.ord _ (path.lt a).le
  have wc : W.card = reverseRank r b := card_front rev.ord _ (rev.lt b).le
  rw [clique_cap m.sym m.loopless left, clique_cap m.sym m.loopless right, lc, wc] at close
  refine ⟨left, right, close, ?_⟩
  have remain (v) (hv : v ∈ P) (late : k ≤ s v) : v ∈ B :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => late.not_gt (mem_filter.mp h).2⟩
  have bound : P.card ≤ k + 2 := by
    by_contra! big
    obtain ⟨v, hv, sv⟩ := ord.onto k (by omega)
    obtain ⟨w, hw, sw⟩ := ord.onto (P.card - 2) (by omega)
    have vq : v ≠ q := fun h => by have := congrArg s h; omega
    have wv : w ≠ v := fun h => by have := congrArg s h; omega
    exact blocked v hv sv vq w (remain w hw (by omega)) wv
      ((m.sym _ _).mpr (ord.next w hw q hq (by omega)))
  have cover : B ⊆ (L ∪ W) ∪ (P \ A) := by
    intro v hv
    obtain ⟨out, late⟩ := mem_sdiff.mp hv
    by_cases h : v ∈ L ∪ W
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨out,h⟩,late⟩)
  change B.card + 1 = t at size
  have := (card_le_card cover).trans (card_union_le _ _)
  have : (P \ A).card = P.card - k := (path_parts ord le).1
  have := card_union_le L W
  omega

end GPInterval.Rank.Pair.Gap
