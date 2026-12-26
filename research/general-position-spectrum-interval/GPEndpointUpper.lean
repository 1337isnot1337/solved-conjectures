import GPEndpointDefs
import GPPairOrder
import GPPairChoice

/-!
# Upper scores after deleting an endpoint

Take anticomplete segments A and B on either side of the cut vertex,
and let q be the deleted endpoint. We put q on just one side when
ordering the vertices. The side can be chosen so its anchored capacity
plus the other side's ordinary capacity is at most the anchored capacity
of the union with q. Each order then saves one vertex, compensating for
the two possible selections on the intervening geodesic.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {A B X Y : Finset V} {q : V}

/-- An improvement over the capacity of A must use q. -/
private theorem improved (o : Orients U D)
    (lt : cap U A < anchoredCap U q (insert q A)) :
    ∃ X ⊆ insert q A, q ∈ X ∧ Anchored U q X ∧ X.card = anchoredCap U q (insert q A) := by
  classical
  obtain ⟨X, sub, ok, size⟩ := anchored_max o q (insert q A)
  refine ⟨X, sub, ?_, ok, size⟩
  by_contra miss
  have xa : X ⊆ A := fun x hx =>
    (mem_insert.mp (sub hx)).resolve_left (fun e => miss (e ▸ hx))
  obtain ⟨E, oe, tr, _⟩ := ok
  apply lt.not_ge
  rw [← size, cap]
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr xa, E, oe, tr⟩)

private theorem near_side (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ U x y) (qx : q ∈ X)
    (ys : Y ⊆ insert q B) {x v : V} (hx : x ∈ X ∪ Y) (va : v ∈ A) (e : U v x) :
    x ∈ X := by
  by_contra miss
  have y := (mem_union.mp hx).resolve_left miss
  exact sep _ va _ ((mem_insert.mp (ys y)).resolve_left (fun h => miss (h.symm ▸ qx))) e

/-- At a common selected sink, two transitive orientations fit together.
The intermediate vertex of any two-edge walk lies on a single side. -/
private theorem join_anchored (sym : ∀ u v, U u v ↔ U v u) (dis : Disjoint A B)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ U x y)
    (xs : X ⊆ insert q A) (ys : Y ⊆ insert q B) (qx : q ∈ X) (qy : q ∈ Y)
    (left : Anchored U q X) (right : Anchored U q Y) :
    X.card + Y.card ≤ anchoredCap U q (insert q (A ∪ B)) + 1 := by
  obtain ⟨E, oe, tx, sx⟩ := left
  obtain ⟨F, of', ty, sy⟩ := right
  have shared {x : V} (hx : x ∈ X) (hy : x ∈ Y) : x = q := by
    by_contra ne
    exact disjoint_left.mp dis ((mem_insert.mp (xs hx)).resolve_left ne)
      ((mem_insert.mp (ys hy)).resolve_left ne)
  let G : Arcs V := fun u v => if u ∈ X ∧ v ∈ X then E u v else F u v
  have og : Orients U G := by
    intro u v
    by_cases h : u ∈ X ∧ v ∈ X
    · simpa [G, h.1, h.2] using oe u v
    have h' : ¬ (v ∈ X ∧ u ∈ X) := fun k => h k.symm
    simpa [G, h, h'] using of' u v
  have lx {u v : V} (hu : u ∈ X) (hv : v ∈ X) : G u v ↔ E u v := by
    simp [G, hu, hv]
  have ry {u v : V} (hu : u ∈ Y) (hv : v ∈ Y) : G u v ↔ F u v := by
    by_cases h : u ∈ X ∧ v ∈ X
    · rw [shared h.1 hu, shared h.2 hv, lx qx qx]
      exact iff_of_false (sx qx _ qx) (sy qy _ qy)
    simp [G, h]
  have sink (v) (hv : v ∈ X ∪ Y) : ¬ G q v := by
    rcases mem_union.mp hv with h | h
    · exact fun e => sx qx v h ((lx qx h).mp e)
    exact fun e => sy qy v h ((ry qy h).mp e)
  have tr : TransitiveOn G (X ∪ Y) := by
    intro u hu v hv w hw uv vw
    have ne : v ≠ q := fun eq => sink w hw (eq ▸ vw)
    have vu := (sym u v).mp ((og u v).1 uv)
    have adj := (og v w).1 vw
    rcases mem_union.mp hv with vx | vy
    · have va := (mem_insert.mp (xs vx)).resolve_left ne
      have ux := near_side sep qx ys hu va vu
      have wx := near_side sep qx ys hw va adj
      exact (lx ux wx).mpr (tx u ux v vx w wx ((lx ux vx).mp uv) ((lx vx wx).mp vw))
    have vb := (mem_insert.mp (ys vy)).resolve_left ne
    have rev : ∀ x ∈ B, ∀ y ∈ A, ¬ U x y :=
      fun x hx y hy e => sep y hy x hx ((sym x y).mp e)
    have uy := near_side rev qy xs (union_comm X Y ▸ hu) vb vu
    have wy := near_side rev qy xs (union_comm X Y ▸ hw) vb adj
    exact (ry uy wy).mpr (ty u uy v vy w wy ((ry uy vy).mp uv) ((ry vy wy).mp vw))
  have sub : X ∪ Y ⊆ insert q (A ∪ B) :=
    union_subset (xs.trans (insert_subset_insert _ subset_union_left))
      (ys.trans (insert_subset_insert _ subset_union_right))
  have bound := anchored_le sub (show Anchored U q (X ∪ Y) from ⟨G, og, tr, fun _ => sink⟩)
  have small : (X ∩ Y).card ≤ 1 := card_le_one_iff.mpr fun h k =>
    (shared (mem_inter.mp h).1 (mem_inter.mp h).2).trans
      (shared (mem_inter.mp k).1 (mem_inter.mp k).2).symm
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add bound small

/-- If one side gains nothing by adding q, put q on that side.
Otherwise both best anchored sets contain q, so they can be joined. -/
private theorem assign_endpoint (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D)
    (dis : Disjoint A B) (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ U x y) (qa : q ∉ A) (qb : q ∉ B) :
    anchoredCap U q (insert q A) + cap U B ≤ anchoredCap U q (insert q (A ∪ B)) ∨
    anchoredCap U q (insert q B) + cap U A ≤ anchoredCap U q (insert q (A ∪ B)) := by
  have out : q ∉ A ∪ B := fun h => (mem_union.mp h).elim qa qb
  have lo := anchored_mono o q (subset_insert q (A ∪ B))
  rw [anchored_ordinary o out, anticomplete_cap sym o dis sep] at lo
  rcases le_or_gt (anchoredCap U q (insert q A)) (cap U A) with small | l
  · exact .inl (by omega)
  rcases le_or_gt (anchoredCap U q (insert q B)) (cap U B) with small | r
  · exact .inr (by omega)
  obtain ⟨X, xs, qx, left, cx⟩ := improved o l
  obtain ⟨Y, ys, qy, right, cy⟩ := improved o r
  have := join_anchored sym dis sep xs ys qx qy left right
  exact .inl (by omega)

omit [DecidableEq V] in
private theorem ordinary_bound (o : Orients U D) (q : V) (H : Finset V) :
    anchoredCap U q H ≤ cap U H := by
  classical
  obtain ⟨M, sub, ⟨E, oe, tr, _⟩, sz⟩ := anchored_max o q H
  rw [← sz, cap]
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub, E, oe, tr⟩)

variable [Fintype V] {r : V → ℕ} {t : ℕ}

/-- The order on the side containing q loses one vertex against its
anchored capacity. The other order loses one against ordinary capacity. -/
private theorem assigned_score (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (qa : q ∉ A) (pa : HasPath U A) (left : ContainsP3 U A) (right : ContainsP3 U B)
    (outside : HasPath U (univ \ insert q (A ∪ B)))
    (target : anchoredCap U q (insert q (A ∪ B)) = t)
    (le : anchoredCap U q (insert q A) + cap U B ≤ t) :
    ∃ E, Orients U E ∧ score E = t := by
  let X := insert q A
  have triple : ContainsP3 U X := by
    obtain ⟨a, ha, b, hb, c, hc, rest⟩ := left
    exact ⟨a, mem_insert_of_mem ha, b, mem_insert_of_mem hb, c, mem_insert_of_mem hc, rest⟩
  obtain ⟨k, ik, _, ex⟩ := prescribed_order sym loopless pa qa triple
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, gap⟩ := right
  obtain ⟨j, ij, ey⟩ := excluding_order U sym loopless B ha hb hc ab bc ac gap
  let f (v : V) := if v ∈ X then 2*k v else 2*j v+1
  have inj (u : V) (hu : u ∈ X ∪ B) (v : V) (hv : v ∈ X ∪ B) (eq : f u = f v) :
      u = v := by
    by_cases ux : u ∈ X <;> by_cases vx : v ∈ X <;> simp only [f, ux, vx, ite_true, ite_false] at eq
    · exact ik u ux v vx (by omega)
    · omega
    · omega
    exact ij u ((mem_union.mp hu).resolve_left ux) v ((mem_union.mp hv).resolve_left vx) (by omega)
  have same : X ∪ B = insert q (A ∪ B) := insert_union q A B
  rw [← same] at outside target
  obtain ⟨_, path⟩ := outside
  obtain ⟨D, R, state, _, _, size, gen⟩ := initial U sym loopless (X ∪ B) path
  have hi : t ≤ score D := by
    rw [← target]
    exact (ordinary_bound state.o q _).trans (size.symm.trans_le (score_bound D R gen))
  by_contra miss
  obtain ⟨S, sub, E, oe, tr, fw, big⟩ := selected_order U sym (X ∪ B) f inj state hi
    (fun F of' eq => miss ⟨F, of', eq⟩)
  have l : (S ∩ X).card < anchoredCap U q (insert q A) := by
    refine ex _ inter_subset_right E oe (fun _ u _ v _ w =>
      tr _ (inter_subset_left u) _ (inter_subset_left v) _ (inter_subset_left w)) ?_
    intro u hu v hv e
    have h := fw u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 e
    simp only [f, (mem_inter.mp hu).2, (mem_inter.mp hv).2, ite_true] at h
    omega
  have sb : S \ X ⊆ B := fun _ h =>
    (mem_union.mp (sub (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
  have l' : (S \ X).card < cap U B := by
    refine ey _ sb E oe (fun _ u _ v _ w =>
      tr _ (sdiff_subset u) _ (sdiff_subset v) _ (sdiff_subset w)) ?_
    intro u hu v hv e
    have h := fw u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 e
    simp only [f, (mem_sdiff.mp hu).2, (mem_sdiff.mp hv).2, ite_false] at h
    omega
  have := card_inter_add_card_sdiff S X
  omega

/-- With a spanning path on the complement, the anchored capacity of
the two noncomplete ends together with q occurs as an exact score. -/
private theorem end_score (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (o : Orients U D) (dis : Disjoint A B) (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ U x y)
    (qa : q ∉ A) (qb : q ∉ B) (pa : HasPath U A) (pb : HasPath U B)
    (left : ContainsP3 U A) (right : ContainsP3 U B)
    (outside : HasPath U (univ \ insert q (A ∪ B)))
    (target : anchoredCap U q (insert q (A ∪ B)) = t) :
    ∃ E, Orients U E ∧ score E = t := by
  rcases assign_endpoint sym o dis sep qa qb with l | l
  · exact assigned_score sym loopless qa pa left right outside target (l.trans_eq target)
  have le := l.trans_eq target
  rw [union_comm A B] at outside target
  exact assigned_score sym loopless qb pb right left outside target le

/-- Advance one end, keeping the other segment fixed. The first
crossing of t is exact, since a new vertex adds at most one. -/
private theorem grow_front (ord : PathOrder U univ r) (o : Orients U D)
    (q : V) (B : Finset V) {a i : ℕ} (ai : a ≤ i) (size : i ≤ Fintype.card V)
    (lo : anchoredCap U q (front r a ∪ B) ≤ t) (hi : t ≤ anchoredCap U q (front r i ∪ B)) :
    ∃ k, a ≤ k ∧ k ≤ i ∧ anchoredCap U q (front r k ∪ B) = t := by
  induction i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero ai
    exact ⟨0, le_rfl, le_rfl, le_antisymm lo hi⟩
  | succ i ih =>
    rcases ai.eq_or_lt with rfl | lt
    · exact ⟨_, le_rfl, le_rfl, le_antisymm lo hi⟩
    by_cases enough : t ≤ anchoredCap U q (front r i ∪ B)
    · obtain ⟨k, ak, ki, eq⟩ := ih (by omega) (by omega) enough
      exact ⟨k, ak, by omega, eq⟩
    obtain ⟨x, hx, ex⟩ := ord.onto i (by rw [card_univ]; omega)
    have add : front r (i+1) = insert x (front r i) := by
      ext u
      have eq : u = x ↔ r u = r x := ⟨congrArg r, ord.inj u (mem_univ _) x hx⟩
      rw [mem_front, mem_insert, eq, mem_front]
      omega
    refine ⟨i+1, lt.le, le_rfl, le_antisymm ?_ hi⟩
    rw [add, insert_union]
    exact (anchored_step o q x _).trans (by omega)

omit [DecidableEq V] [Fintype V] in
private theorem p3_extend {H : Finset V} (sub : A ⊆ H) (h : ContainsP3 U A) :
    ContainsP3 U H := by
  obtain ⟨a, ha, b, hb, c, hc, rest⟩ := h
  exact ⟨a, sub ha, b, sub hb, c, sub hc, rest⟩

/-- After deleting the initial vertex q, take anticomplete ends of
orders i and j separated by one path vertex. Induced three-vertex
paths in end segments of lengths a and b suffice for the upper band. -/
theorem endpoint_upper (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (q : V) (first : r q = 0) (i j a b : ℕ)
    (span : i+j+2 = Fintype.card V)
    (sep : ∀ x ∈ leftEnd r q i, ∀ y ∈ front (reverseRank r) j, ¬ U x y)
    (ai : a ≤ i) (bj : b ≤ j)
    (left : ContainsP3 U (leftEnd r q a)) (right : ContainsP3 U (front (reverseRank r) b))
    (t : ℕ) (lo : a+b+1 ≤ t)
    (hi : t ≤ cap U (leftEnd r q i) + cap U (front (reverseRank r) j)) :
    ∃ D, Orients U D ∧ score D = t := by
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  have rev := reverse_order sym ord
  let A := leftEnd r q
  let B := front (reverseRank r)
  let H (m n : ℕ) := front r (m+1) ∪ B n
  have full (m n : ℕ) : insert q (A m ∪ B n) = H m n := by
    have hq : q ∈ front r (m+1) := mem_front.mpr (by omega)
    unfold A H leftEnd
    rw [← insert_union, insert_erase hq]
  have dis {m n : ℕ} (mi : m ≤ i) (nj : n ≤ j) : Disjoint (A m) (B n) := by
    apply disjoint_left.mpr
    intro x hx hy
    have := (mem_leftEnd ord q first).mp hx
    have h := mem_front.mp hy
    unfold reverseRank at h
    omega
  have subA {m n : ℕ} (le : m ≤ n) : A m ⊆ A n := by
    intro x hx
    have := (mem_leftEnd ord q first).mp hx
    exact (mem_leftEnd ord q first).mpr (by omega)
  have subB {m n : ℕ} (le : m ≤ n) : B m ⊆ B n :=
    fun _ h => mem_front.mpr ((mem_front.mp h).trans_le le)
  have out (n : ℕ) (nj : n ≤ j) : q ∉ B n := by
    intro h
    have revq := mem_front.mp h
    unfold reverseRank at revq
    omega
  have start : anchoredCap U q (H a b) ≤ t := by
    obtain ⟨M, sub, _, sz⟩ := anchored_max o q (H a b)
    rw [← sz]
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    unfold B
    rw [card_front ord _ (by omega), card_front rev _ (by omega)]
    omega
  have finish : t ≤ anchoredCap U q (H i j) := by
    have miss : q ∉ A i ∪ B j :=
      fun h => (mem_union.mp h).elim (notMem_erase _ _) (out _ le_rfl)
    rw [← full]
    apply le_trans _ (anchored_mono o q (subset_insert _ _))
    rw [anchored_ordinary o miss, anticomplete_cap sym o (dis le_rfl le_rfl) sep]
    exact hi
  obtain ⟨m, n, am, mi, bn, nj, eq⟩ :
      ∃ m n, a ≤ m ∧ m ≤ i ∧ b ≤ n ∧ n ≤ j ∧ anchoredCap U q (H m n) = t := by
    by_cases enough : t ≤ anchoredCap U q (H i b)
    · obtain ⟨k, ak, ki, eq⟩ := grow_front ord o q (B b)
        (show a+1 ≤ i+1 by omega) (by omega) start enough
      refine ⟨k-1, b, by omega, by omega, le_rfl, bj, ?_⟩
      unfold H
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have low := le_of_not_ge enough
    unfold H B at low finish
    rw [union_comm] at low finish
    obtain ⟨n, bn, nj, eq⟩ := grow_front rev o q (front r (i+1)) bj (by omega) low finish
    exact ⟨i, n, ai, le_rfl, bn, nj, by unfold H B; rwa [union_comm]⟩
  have path : HasPath U (univ \ H m n) := by
    refine ⟨_, middle_order ord _ (m+1) (Fintype.card V - n) (by omega) (by omega) ?_⟩
    intro x
    have lt : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
    simp only [H, B, mem_sdiff, mem_univ, true_and, mem_union, mem_front, reverseRank]
    omega
  rw [← full] at path eq
  exact end_score sym loopless o (dis mi nj)
    (fun x hx y hy => sep x (subA mi hx) y (subB nj hy)) (notMem_erase _ _) (out n nj)
    ⟨_, leftEnd_order ord q first (by omega)⟩ ⟨_, front_order rev n (by omega)⟩
    (p3_extend (subA am) left) (p3_extend (subB bn) right) path eq

end GPInterval.Rank.Pair
