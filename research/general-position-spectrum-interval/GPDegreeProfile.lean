import GPDegreeDefs
import GPClusterEntry

/-!
# The unused path at a degree-two gate

Stop at the prefix leaving capacity t. If t is missing, removing x
from the remainder leaves a union of cliques. Adding x back preserves
transitive orientability, so the remainder has exactly t vertices.
Taking one more step on the path would isolate q from all remaining
vertices except x. This constrains both the straight and detour cuts.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r s : V → ℕ}
  {p x q a b v : V} {t : ℕ} {H P : Finset V}

/-- Put q last. No directed two-edge path inside H can use the leaf x. -/
private theorem leaf_cap (m : MissingDegree U t)
    (only : ∀ y ∈ H, U x y ↔ y = q) (cl : ¬ ContainsP3 U (H.erase x)) :
    cap U H = H.card := by
  obtain ⟨D, o, dec, step⟩ := key_order m.sym m.loopless (fun y => if y = q then 0 else 1)
  have sink (y : V) : ¬ D q y := by
    intro d
    have yq : y ≠ q := fun h => m.loopless q ((o q q).1 (h ▸ d))
    simpa [yq] using dec q y d
  have src (y : V) (hy : y ∈ H) : ¬ D y x := by
    intro d
    have yq := (only y hy).mp ((m.sym _ _).mp ((o _ _).1 d))
    exact sink x (yq ▸ d)
  refine le_antisymm (capacity_le_card _ _) (trans_bound o (Subset.refl H) ?_)
  intro i hi j hj k hk ij jk
  have jx : j ≠ x := fun h => src i hi (h ▸ ij)
  have kx : k ≠ x := fun h => src j hj (h ▸ jk)
  have ix : i ≠ x := by
    intro h
    have jq := (only j hj).mp (h ▸ (o _ _).1 ij)
    exact sink k (jq ▸ jk)
  obtain ⟨ne, direct⟩ := step i j k ij jk
  apply direct
  exact by_contra fun gap => cl ⟨i, mem_erase.mpr ⟨ix, hi⟩, j, mem_erase.mpr ⟨jx, hj⟩,
    k, mem_erase.mpr ⟨kx, hk⟩, (o _ _).1 ij, (o _ _).1 jk, ne, gap⟩

omit [Fintype V] [DecidableEq V] in
private theorem piece_clique (sym : ∀ u v, U u v ↔ U v u)
    (cl : ¬ ContainsP3 U H) (sub : P ⊆ H) (path : HasPath U P) : Clique U P := by
  apply (clique_or_path sym path).resolve_right
  rintro ⟨i, hi, j, hj, k, hk, rest⟩
  exact cl ⟨i, sub hi, j, sub hj, k, sub hk, rest⟩

/-- After appending v, any remaining neighbour w of q would form an
induced path x,q,w in a set to which the first-entry argument applies. -/
private theorem one_step (m : MissingDegree U t) (hx : x ∈ H) (hq : q ∈ H)
    (only : ∀ y ∈ H, U x y ↔ y = q) (cl : ¬ ContainsP3 U (H.erase x))
    (size : H.card = t) (hv : v ∈ H) (vx : v ≠ x) (vq : v ≠ q)
    (app : HasPath U (univ \ H.erase v))
    (w : V) (hw : w ∈ H.erase x) (wv : w ≠ v) : ¬ U q w := by
  intro qw
  have sub {u : V} (h : u ∈ (H.erase v).erase q) : u ∈ H :=
    mem_of_mem_erase (mem_of_mem_erase h)
  have inside {i j : V} (hi : i ∈ (H.erase v).erase q)
      (hj : j ∈ (H.erase v).erase q) (ij : U i j) : i ∈ H.erase x := by
    refine mem_erase.mpr ⟨?_, sub hi⟩
    intro ix
    exact (mem_erase.mp hj).1 ((only j (sub hj)).mp (ix ▸ ij))
  have triple : ContainsP3 U (H.erase v) := by
    refine ⟨x, mem_erase.mpr ⟨vx.symm, hx⟩, q, mem_erase.mpr ⟨vq.symm, hq⟩, w,
      mem_erase.mpr ⟨wv, mem_of_mem_erase hw⟩, (only q hq).mpr rfl, qw,
      (mem_erase.mp hw).1.symm, ?_⟩
    exact fun xw => m.loopless q (((only w (mem_of_mem_erase hw)).mp xw) ▸ qw)
  have out : H.erase v ≠ univ := fun h => notMem_erase v H (h.symm ▸ mem_univ v)
  apply m.miss
  rw [← size, ← card_erase_add_one hv]
  apply entry_clusters m.sym m.loopless app out q (mem_erase.mpr ⟨vq.symm, hq⟩) triple
  · rintro ⟨i, hi, j, hj, k, hk, ij, jk, rest⟩
    exact cl ⟨i, inside hi hj ij, j, inside hj hk jk, k, inside hk hj ((m.sym _ _).mp jk),
      ij, jk, rest⟩
  intro i hi j hj ij qi
  by_contra gap
  have qx : q ≠ x := fun h => m.loopless x ((only x hx).mpr h.symm)
  exact cl ⟨q, mem_erase.mpr ⟨qx, hq⟩, i, inside hi hj ij, j, inside hj hi ((m.sym _ _).mp ij),
    qi, ij, (mem_erase.mp hj).1.symm, gap⟩

/-- At the first prefix leaving capacity t, the remaining vertices except
x induce a union of cliques. A further step would leave q isolated there. -/
private theorem stop_gate (m : MissingDegree U t) (ord : PathOrder U P s)
    (hp : p ∈ P) (first : s p = 0) (hx : x ∉ P) (last : q ∈ P → s q + 1 = P.card)
    (adj : ∀ y, U x y ↔ y = p ∨ y = q) (endcap : cap U (univ \ P.erase q) ≤ t) :
    ∃ k, k ≤ P.card ∧ (univ \ before P s k).card = t ∧
      ¬ ContainsP3 U ((univ \ before P s k).erase x) ∧
      ∀ v ∈ P, s v = k → v ≠ q → ∀ w ∈ (univ \ before P s k).erase x, w ≠ v → ¬ U q w := by
  obtain ⟨_, o⟩ := simple_orientation U m.sym m.loopless
  obtain ⟨k, pos, le, qa, eq⟩ := choose_prefix o ord last endcap m.high
  let A := before P s k
  let R := univ \ A
  have sub : A ⊆ P := filter_subset _ _
  have pa : p ∈ A := mem_filter.mpr ⟨hp, first.trans_lt pos⟩
  have xa : x ∉ A := fun h => hx (sub h)
  have qx : q ≠ x := fun h => m.loopless x ((adj x).mpr (.inr h.symm))
  have xh : x ∈ R := mem_sdiff.mpr ⟨mem_univ _, xa⟩
  have qh : q ∈ R := mem_sdiff.mpr ⟨mem_univ _, qa⟩
  have only (y : V) (hy : y ∈ R) : U x y ↔ y = q := by
    have yp : y ≠ p := fun h => (mem_sdiff.mp hy).2 (h.symm ▸ pa)
    simp [adj, yp]
  have cl : ¬ ContainsP3 U (R.erase x) := by
    intro p3
    apply m.miss
    rw [← eq]
    exact degree_gate m.sym m.loopless (path_parts ord le).2.2 pa first xa qa qx adj rfl p3
  have size : R.card = t := (leaf_cap m only cl).symm.trans eq
  refine ⟨k, le, size, cl, ?_⟩
  intro v hv vk vq
  have vx : v ≠ x := fun h => hx (h ▸ hv)
  have vh : v ∈ R := mem_sdiff.mpr ⟨mem_univ _,
    fun h => (show s v < k from (mem_filter.mp h).2).ne vk⟩
  refine one_step m xh qh only cl size vh vx vq ?_
  have append : insert v A = before P s (k + 1) := by
    ext u
    simp only [mem_insert, A, before, mem_filter]
    constructor
    · rintro (rfl | ⟨hu, h⟩)
      · exact ⟨hv, by omega⟩
      · exact ⟨hu, by omega⟩
    rintro ⟨hu, h⟩
    by_cases small : s u < k
    · exact .inr ⟨hu, small⟩
    exact .inl (ord.inj _ hu _ hv (by omega))
  rw [sdiff_erase (mem_univ v), show univ \ R = A from Finset.sdiff_sdiff_eq_self (subset_univ _), append]
  exact ⟨_, (path_parts ord (show k + 1 ≤ P.card by have := ord.lt _ hv; omega)).2.2⟩

/-- An admissible crossing cuts off two cliques. The unused suffix of
the detour contains q and at most one other vertex. -/
theorem profile (m : MissingDegree U t) (path : DegreePath U r p x q)
    (e : Admissible U t r x a b) : Clique U (front r (r a)) ∧
    Clique U (front (reverseRank r) (reverseRank r b)) ∧
    r a + reverseRank r b + 2 ≤ t ∧ t ≤ r a + reverseRank r b + 3 := by
  have px := path.px
  have xq := path.xq
  have ax := e.ax
  have xb := e.xb
  have lb := path.lt b
  let L := front r (r a)
  let W := front (reverseRank r) (reverseRank r b)
  let P := univ \ insert x (L ∪ W)
  obtain ⟨s, ord, first, last⟩ := degree_detour m.sym path.ord px xq
    (by omega : r a ≤ r p) (by omega : r q ≤ r b) e.edge
  change PathOrder U P s at ord
  change s q + 1 = P.card at last
  have mem (u : V) : u ∈ P ↔ r a ≤ r u ∧ r u ≤ r b ∧ r u ≠ r x := by
    have same : u = x ↔ r u = r x := ⟨congrArg r, path.ord.inj _ (mem_univ _) _ (mem_univ _)⟩
    have := path.lt u
    simp only [P, L, W, mem_sdiff, mem_univ, true_and, mem_insert, mem_union, mem_front, same,
      reverseRank]
    omega
  have hp := (mem p).mpr (by omega)
  have hq := (mem q).mpr (by omega)
  have hx : x ∉ P := fun h => ((mem x).mp h).2.2 rfl
  have comp : univ \ P = insert x (L ∪ W) := Finset.sdiff_sdiff_eq_self (subset_univ _)
  have close : cap U L + cap U W + 2 ≤ t := e.close
  have endcap : cap U (univ \ P.erase q) ≤ t := by
    obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
    rw [sdiff_erase (mem_univ q), comp]
    have sub : L ∪ W ⊆ insert q (insert x (L ∪ W)) :=
      fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
    have dif : insert q (insert x (L ∪ W)) \ (L ∪ W) ⊆ {q, x} := by
      intro u hu
      obtain ⟨ins, out⟩ := mem_sdiff.mp hu
      simp only [mem_insert, mem_singleton] at ins ⊢
      exact ins.imp_right fun h => h.resolve_right out
    have := cap_growth U D o _ _ sub
    have := (card_le_card dif).trans card_le_two
    have := capacity_sum o L W
    omega
  obtain ⟨k, le, size, cl, blocked⟩ := stop_gate m ord hp first hx (fun _ => last) path.adj endcap
  let A := before P s k
  let B := (univ \ A).erase x
  have sub : A ⊆ P := filter_subset _ _
  have outside : L ∪ W ⊆ B := by
    intro y hy
    have out : y ∉ P := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem hy)
    have xx : x ∉ L ∪ W := by
      simp only [mem_union, L, W, mem_front, reverseRank]
      omega
    exact mem_erase.mpr ⟨fun h => xx (h ▸ hy), mem_sdiff.mpr ⟨mem_univ _, fun h => out (sub h)⟩⟩
  have rev := path.rev m.sym
  have left : Clique U L := piece_clique m.sym cl (subset_union_left.trans outside)
    ⟨_, front_order path.ord _ (path.lt a).le⟩
  have right : Clique U W := piece_clique m.sym cl (subset_union_right.trans outside)
    ⟨_, front_order rev.ord _ (rev.lt b).le⟩
  have lc : L.card = r a := card_front path.ord _ (path.lt a).le
  have wc : W.card = reverseRank r b := card_front rev.ord _ (rev.lt b).le
  rw [clique_cap m.sym m.loopless left, clique_cap m.sym m.loopless right, lc, wc] at close
  refine ⟨left, right, close, ?_⟩
  have bound : P.card ≤ k + 2 := by
    by_contra! big
    obtain ⟨v, hv, sv⟩ := ord.onto k (by omega)
    obtain ⟨w, hw, sw⟩ := ord.onto (P.card - 2) (by omega)
    have vq : v ≠ q := fun h => by have := congrArg s h; omega
    have wv : w ≠ v := fun h => by have := congrArg s h; omega
    have wb : w ∈ B := by
      refine mem_erase.mpr ⟨fun h => hx (h ▸ hw), mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
      intro h
      have : s w < k := (mem_filter.mp h).2
      omega
    exact blocked v hv sv vq w wb wv ((m.sym _ _).mpr (ord.next w hw q hq (by omega)))
  change (univ \ A).card = t at size
  have total := card_sdiff_add_card_eq_card (subset_univ P)
  rw [comp] at total
  have := card_sdiff_add_card_eq_card (subset_univ A)
  have := card_sdiff_add_card_eq_card sub
  have : (P \ A).card = P.card - k := (path_parts ord le).1
  have := card_insert_le x (L ∪ W)
  have := card_union_le L W
  omega

/-- If the entire side ending at p is a clique, take prefixes from q
towards the opposite end. Each outer clique has size at most t-3,
so the next step is available and p still has a neighbour. -/
theorem missing_side (m : MissingDegree U t) (path : DegreePath U r p x q) :
    ¬ Clique U (front r (r x)) := by
  intro cl
  have px := path.px
  have xq := path.xq
  have lt := path.lt q
  have bound := m.left path cl
  have rev := path.rev m.sym
  let P := front (reverseRank r) (reverseRank r x)
  let s := fun u => r u - r q
  have mem (u : V) : u ∈ P ↔ r x < r u := by
    have := path.lt u
    simp only [P, mem_front, reverseRank]
    omega
  have pc : P.card = Fintype.card V - r q := by
    unfold P
    rw [card_front rev.ord _ (rev.lt x).le]
    unfold reverseRank
    omega
  have ord : PathOrder U P s := by
    apply middle_order path.ord P (r q) (Fintype.card V) lt.le le_rfl
    intro u
    rw [mem]
    have := path.lt u
    omega
  have hx : x ∉ P := fun h => (lt_irrefl _) ((mem x).mp h)
  have hp : p ∉ P := fun h => by have := (mem p).mp h; omega
  have hq : q ∈ P := (mem q).mpr (by omega)
  have endcap : cap U (univ \ P.erase p) ≤ t := by
    rw [erase_eq_of_notMem hp]
    apply (capacity_le_card U _).trans
    rw [card_sdiff_of_subset (subset_univ _), card_univ, pc]
    omega
  obtain ⟨k, le, size, no, blocked⟩ := stop_gate m ord hq (Nat.sub_self _) hx
    (q := p) (fun h => (hp h).elim) (fun y => (path.adj y).trans or_comm) endcap
  let A := before P s k
  have sub : A ⊆ P := filter_subset _ _
  have total : t + k = Fintype.card V := by
    change (univ \ A).card = t at size
    have rem : (P \ A).card = P.card - k := (path_parts ord le).1
    have := card_sdiff_add_card_eq_card sub
    have sum := card_sdiff_add_card_eq_card (subset_univ A)
    rw [card_univ] at sum
    omega
  have suffix : Clique U (front (reverseRank r) (t - r q)) := by
    apply piece_clique m.sym no _ ⟨_, front_order rev.ord _ (by omega)⟩
    intro u hu
    have pos := mem_front.mp hu
    unfold reverseRank at pos
    have nx : u ≠ x := fun h => by have := congrArg r h; omega
    refine mem_erase.mpr ⟨nx, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
    intro h
    have : r u - r q < k := (mem_filter.mp h).2
    omega
  have back := m.right path suffix
  obtain ⟨v, hv, sv⟩ := ord.onto k (by omega)
  obtain ⟨w, _, rw⟩ := path.ord.onto 0 (by rw [card_univ]; omega)
  have vp : v ≠ p := fun h => hp (h ▸ hv)
  have out : w ∉ P := fun h => by have := (mem w).mp h; omega
  have wb : w ∈ (univ \ A).erase x := mem_erase.mpr
    ⟨fun h => by have := congrArg r h; omega, mem_sdiff.mpr ⟨mem_univ _, fun h => out (sub h)⟩⟩
  have wv : w ≠ v := fun h => out (h.symm ▸ hv)
  exact blocked v hv sv vp w wb wv (cl p (mem_front.mpr (by omega)) w (mem_front.mpr (by omega))
    (fun h => by have := congrArg r h; omega))

end GPInterval.Rank.Pair
