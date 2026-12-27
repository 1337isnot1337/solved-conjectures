import GPPairDefs

/-!
# An exclusion order with prescribed first vertex

A strict loss with q first is possible precisely when some induced
three-vertex path avoids q or has it as an endpoint. If q may appear
anywhere in the order, any induced three-vertex path suffices.
For a path inside the neighbours of q we use the fact that all new
arcs in `one_extension` point into the chosen path.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U D : Arcs V} {S B X : Finset V} {q : V}

private theorem reverse_orients (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D) :
    Orients U (fun u v => D v u) :=
  fun u v => ⟨fun e => (sym v u).mp ((o v u).1 e), (o v u).2.1,
    fun e => ((o u v).2.2 e).symm⟩

private theorem reverse_transitive (tr : TransitiveOn D S) :
    TransitiveOn (fun u v => D v u) S :=
  fun u hu v hv w hw uv vw => tr w hw v hv u hu vw uv

variable [DecidableEq V]

private def Prescribed (U : Arcs V) (q : V) (B : Finset V) : Prop :=
  ∃ k : V → ℕ, (∀ u ∈ insert q B, ∀ v ∈ insert q B, k u = k v → u = v) ∧
    (∀ x ∈ B, k q < k x) ∧
    ∀ S ⊆ insert q B, ∀ D, Orients U D → TransitiveOn D S →
      (∀ u ∈ S, ∀ v ∈ S, D u v → k u < k v) → S.card < anchoredCap U q (insert q B)

private theorem gain {R : Finset V} {a : V} (sub : S ⊆ R) (ha : a ∈ R) (miss : a ∉ S)
    (ok : Anchored U q (insert a S)) : S.card < anchoredCap U q R := by
  have h := anchored_le (insert_subset ha sub) ok
  rw [card_insert_of_notMem miss] at h
  exact h

variable [Fintype V]

/-- Put q first, then refine the indicated block order on B. -/
private theorem prepend (out : q ∉ B) (j : V → ℕ) :
    ∃ k : V → ℕ, Function.Injective k ∧ (∀ x ∈ B, k q < k x) ∧
      ∀ u ∈ B, ∀ v ∈ B, k u < k v → j u ≤ j v := by
  obtain ⟨k, inj, mono⟩ := refine_blocks (fun x => if x = q then 0 else j x + 1)
  have diff {x : V} (hx : x ∈ B) : x ≠ q := fun eq => out (eq ▸ hx)
  refine ⟨k, inj, fun x hx => mono q x (by simp [diff hx]), ?_⟩
  intro u hu v hv lt
  exact le_of_not_gt fun gt => lt.not_ge (mono v u (by simp [diff hu, diff hv, gt])).le

/-- A path witnessing a loss for B also works after prepending q if no
new arc directed into the path can leave the neighbours of q. -/
private theorem path_case (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (out : q ∉ B) {a b c : V} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (ab : U a b) (bc : U b c) (ac : a ≠ c) (no : ¬ U a c)
    (adj : ∀ u ∈ B, U u q → ∀ v ∈ B, U u v → (v = a ∨ v = b ∨ v = c) → U v q) :
    Prescribed U q B := by
  obtain ⟨j, _, _, extend⟩ := one_extension sym loopless ha hb hc ab bc ac no
  obtain ⟨k, inj, first, mono⟩ := prepend out j
  refine ⟨k, fun _ _ _ _ e => inj e, first, ?_⟩
  intro S sub D o tr fwd
  have small : S.erase q ⊆ B :=
    fun _ h => (mem_insert.mp (sub (mem_erase.mp h).2)).resolve_left (mem_erase.mp h).1
  have old := erase_subset q S
  have t : TransitiveOn D (S.erase q) :=
    fun u hu v hv w hw => tr u (old hu) v (old hv) w (old hw)
  obtain ⟨T, subT, _, size, E, oe, te, changed⟩ := extend _ small D o t
    (fun u hu v hv e => mono u (small hu) v (small hv) (fwd u (old hu) v (old hv) e))
  have qt : q ∉ T := fun h => out (subT h)
  by_cases qs : q ∈ S
  case neg =>
    rw [erase_eq_of_notMem qs] at size
    have bound := anchored_le (q := q) (subT.trans (subset_insert q B))
      ⟨E, oe, te, fun h => (qt h).elim⟩
    omega
  -- Reinstate q as a source by adding it as a sink after reversal.
  have closed : ∀ v ∈ T, v ≠ q → ∀ u ∈ T, E u v → U u q → U v q := by
    intro v hv _ u hu edge uq
    rcases changed u hu v hv edge with ⟨us, vs, uv⟩ | point
    · have qu := ((o u q).2.2 uq).resolve_left
        (fun e => (first u (small us)).not_ge (fwd u (old us) q qs e).le)
      exact (sym q v).mp ((o q v).1 (tr q qs u (old us) v (old vs) qu uv))
    exact adj u (subT hu) uq v (subT hv) ((oe u v).1 edge) point
  obtain ⟨F, ofF, tf, _, sink⟩ := insert_sink sym loopless (reverse_orients sym oe)
    (reverse_transitive te) q closed
  have bound := anchored_le (q := q) (insert_subset_insert q subT)
    ⟨F, ofF, tf, fun _ x _ => sink x⟩
  rw [card_insert_of_notMem qt] at bound
  have := card_erase_add_one qs
  omega

omit [DecidableEq V] in
/-- Order X with neighbours of w last. After X, sort the other vertices by
their first neighbour in X. Those without one come last, again placing
neighbours of w last. For the first omitted a in X, a vertex outside X
that misses all selected members of X and precedes a neighbour of a must
itself be adjacent to a. -/
private theorem crossing_keys (U : Arcs V) (w : V) (nx : X.Nonempty) :
    ∃ j : V → ℕ,
      (∀ x ∈ X, ∀ y, y ∉ X → j x < j y) ∧
      (∀ x ∈ X, ∀ y ∈ X, j x ≤ j y → U x w → U y w) ∧
      (∀ x, x ∉ X → ∀ y, y ∉ X → j x ≤ j y → U x w → (∀ a ∈ X, ¬ U x a) → U y w) ∧
      (∀ S : Finset V, ¬ X ⊆ S → ∃ a ∈ X, a ∉ S ∧
        ∀ u, u ∉ X → ∀ v, v ∉ X → j u ≤ j v → U v a →
          (∀ x ∈ X, U u x → x ∉ S) → U u a) := by
  classical
  obtain ⟨m, inj, mono⟩ := refine_blocks (fun x => if U x w then 1 else 0)
  let base := X.sup m + 1
  have low {x : V} (hx : x ∈ X) : m x < base := Nat.lt_succ_of_le (le_sup hx)
  let f (y x : V) := if U y x then m x else base + if U y w then 1 else 0
  let j (y : V) := if y ∈ X then m y else base + X.inf' nx (f y)
  have outside {u v : V} (hu : u ∉ X) (hv : v ∉ X) (le : j u ≤ j v) :
      X.inf' nx (f u) ≤ X.inf' nx (f v) := by simpa [j, hu, hv] using le
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    simp only [j, ite_eq_left hx, ite_eq_right hy]
    exact (low hx).trans_le (Nat.le_add_right _ _)
  · intro x hx y hy le xw
    by_contra yw
    have lt := mono y x (by simp [yw, xw])
    exact lt.not_ge (by simpa [j, hx, hy] using le)
  · intro x hx y hy le xw none
    have high : X.inf' nx (f x) = base + 1 :=
      inf'_eq_of_forall nx _ (fun a ha => by simp [f, xw, none a ha])
    by_contra yw
    obtain ⟨a, ha⟩ := nx
    have h := (outside hx hy le).trans (inf'_le (f y) ha)
    rw [high] at h
    have := low ha
    simp only [f, ite_eq_right yw, Nat.add_zero] at h
    split at h <;> omega
  intro S miss
  obtain ⟨a, ha, first⟩ := exists_min_image (X \ S) m (sdiff_nonempty.mpr miss)
  obtain ⟨ax, as'⟩ := mem_sdiff.mp ha
  refine ⟨a, ax, as', ?_⟩
  intro u hu v hv le va avoid
  obtain ⟨x, hx, eq⟩ := exists_mem_eq_inf' nx (f u)
  have h := (outside hu hv le).trans (inf'_le (f v) ax)
  rw [eq] at h
  have ux : U u x := by
    by_contra no
    have := low ax
    simp only [f, ite_eq_right no, ite_eq_left va] at h
    omega
  have ma := first x (mem_sdiff.mpr ⟨hx, avoid x hx ux⟩)
  have xa := inj (le_antisymm (show m x ≤ m a by simpa [f, ux, va] using h) ma)
  exact xa ▸ ux

/-- When the neighbours X of q form a union of cliques, use a crossing
edge xw from X to the rest of B. The first omitted member of X can be
added as a sink. If all of X is selected, w can be added as a source. -/
private theorem crossing_case (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (out : q ∉ B) (mem : ∀ u, u ∈ X ↔ u ∈ B ∧ U u q) (cluster : ¬ ContainsP3 U X)
    {x w : V} (hx : x ∈ X) (hw : w ∈ B) (wx : w ∉ X) (xw : U x w) :
    Prescribed U q B := by
  obtain ⟨j, before, lastX, lastY, omitted⟩ := crossing_keys U w ⟨x, hx⟩
  obtain ⟨k, inj, first, mono⟩ := prepend out j
  refine ⟨k, fun _ _ _ _ e => inj e, first, ?_⟩
  intro S sub D o tr fwd
  have inside {u : V} (hu : u ∈ S) (ne : u ≠ q) : u ∈ B :=
    (mem_insert.mp (sub hu)).resolve_left ne
  have step {u v : V} (hu : u ∈ S) (ub : u ∈ B) (hv : v ∈ S) (vb : v ∈ B)
      (uv : D u v) : j u ≤ j v := mono u ub v vb (fwd u hu v hv uv)
  have down {u v : V} (hu : u ∈ S) (ub : u ∈ B) (hv : v ∈ S) (vb : v ∈ B)
      (uv : D u v) (vx : v ∈ X) : u ∈ X := by
    by_contra ux
    exact (before v vx u ux).not_ge (step hu ub hv vb uv)
  by_cases qs : q ∈ S
  case neg =>
    have pred : ∀ u ∈ S, u ≠ q → ∀ v ∈ S, D u v → U v q → U u q := by
      intro u hu uq v hv uv vq
      have vb := inside hv (fun e => loopless q (e ▸ vq))
      exact ((mem u).mp (down hu (inside hu uq) hv vb uv ((mem v).mpr ⟨vb, vq⟩))).2
    obtain ⟨E, oe, te, _, sink⟩ := insert_sink sym loopless o tr q pred
    exact gain sub (mem_insert_self q B) qs ⟨E, oe, te, fun _ v _ => sink v⟩
  -- q is a source and the selected parts of X and its complement in B
  -- have no edges between them.
  have src (u : V) (hu : u ∈ S) : ¬ D u q := by
    intro edge
    have ub := inside hu (fun e => loopless q (e ▸ (o u q).1 edge))
    exact (first u ub).not_ge (fwd u hu q qs edge).le
  have same {u v : V} (hu : u ∈ S) (ub : u ∈ B) (hv : v ∈ S) (vb : v ∈ B)
      (uv : D u v) : u ∈ X ↔ v ∈ X := by
    refine ⟨fun ux => ?_, down hu ub hv vb uv⟩
    have qu := ((o u q).2.2 ((mem u).mp ux).2).resolve_left (src u hu)
    exact (mem v).mpr ⟨vb, (sym q v).mp ((o q v).1 (tr q qs u hu v hv qu uv))⟩
  have avoid {u : V} (hu : u ∈ S) (ub : u ∈ B) (ux : u ∉ X) :
      ∀ a ∈ X, U u a → a ∉ S := by
    intro a ax ua ha
    have ab := ((mem a).mp ax).1
    rcases (o u a).2.2 ua with e | e
    · exact ux ((same hu ub ha ab e).mpr ax)
    exact ux ((same ha ab hu ub e).mp ax)
  by_cases all : X ⊆ S
  case neg =>
    obtain ⟨a, ax, miss, earlier⟩ := omitted S all
    obtain ⟨ab, aq⟩ := (mem a).mp ax
    have pred : ∀ u ∈ S, u ≠ a → ∀ v ∈ S, D u v → U v a → U u a := by
      intro u hu ua v hv uv va
      by_cases uq : u = q
      · exact uq.symm ▸ (sym a q).mp aq
      have ub := inside hu uq
      have vb := inside hv (fun e => src u hu (e ▸ uv))
      have eq := same hu ub hv vb uv
      by_cases ux : u ∈ X
      · by_contra gap
        exact cluster ⟨u, ux, v, eq.mp ux, a, ax, (o u v).1 uv, va, ua, gap⟩
      exact earlier u ux v (mt eq.mpr ux) (step hu ub hv vb uv) va (avoid hu ub ux)
    obtain ⟨E, oe, te, fixed, sink⟩ := insert_sink sym loopless o tr a pred
    apply gain sub (mem_insert_of_mem ab) miss
    refine ⟨_, reverse_orients sym oe, reverse_transitive te, ?_⟩
    intro _ u hu edge
    have ua : u ≠ a := fun e => sink q (e ▸ edge)
    exact src u ((mem_insert.mp hu).resolve_left ua)
      ((fixed u q ua (fun e => out (e.symm ▸ ab))).mpr edge)
  have miss : w ∉ S := fun h => avoid h hw wx x hx ((sym x w).mp xw) (all hx)
  have wq : ¬ U w q := fun e => wx ((mem w).mpr ⟨hw, e⟩)
  -- Reverse first, so adding w as a sink keeps q a sink too.
  have pred : ∀ v ∈ S, v ≠ w → ∀ u ∈ S, D u v → U u w → U v w := by
    intro v hv _ u hu uv uw
    have ub := inside hu (fun e => wq ((sym q w).mp (e ▸ uw)))
    have vb := inside hv (fun e => src u hu (e ▸ uv))
    have le := step hu ub hv vb uv
    have eq := same hu ub hv vb uv
    by_cases ux : u ∈ X
    · exact lastX u ux v (eq.mp ux) le uw
    exact lastY u ux v (mt eq.mpr ux) le uw (fun a ax ua => avoid hu ub ux a ax ua (all ax))
  obtain ⟨E, oe, te, fixed, _⟩ := insert_sink sym loopless (reverse_orients sym o)
    (reverse_transitive tr) w pred
  apply gain sub (mem_insert_of_mem hw) miss
  refine ⟨E, oe, te, ?_⟩
  intro _ u hu edge
  have uw : u ≠ w := fun e => wq ((sym q w).mp (e ▸ (oe q u).1 edge))
  exact src u ((mem_insert.mp hu).resolve_left uw)
    ((fixed q u (fun e => out (e.symm ▸ hw)) uw).mpr edge)

/-- A crossing edge from a neighbour to a non-neighbour of q suffices
to put q first, even when deleting q leaves several components. -/
theorem prescribed_order_crossing (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (out : q ∉ B) (cross : ∃ x ∈ B, ∃ w ∈ B, U x q ∧ ¬ U w q ∧ U x w) :
    ∃ k : V → ℕ, (∀ u ∈ insert q B, ∀ v ∈ insert q B, k u = k v → u = v) ∧
      (∀ x ∈ B, k q < k x) ∧
      ∀ S ⊆ insert q B, ∀ D, Orients U D → TransitiveOn D S →
        (∀ u ∈ S, ∀ v ∈ S, D u v → k u < k v) → S.card < anchoredCap U q (insert q B) := by
  classical
  let X := B.filter (fun u => U u q)
  have mem (u : V) : u ∈ X ↔ u ∈ B ∧ U u q := mem_filter
  by_cases inner : ContainsP3 U X
  · obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩ := inner
    obtain ⟨ax, aq⟩ := (mem a).mp ha
    obtain ⟨bx, bq⟩ := (mem b).mp hb
    obtain ⟨cx, cq⟩ := (mem c).mp hc
    exact path_case sym loopless out ax bx cx ab bc ac no
      (fun _ _ _ _ _ _ h => by rcases h with rfl | rfl | rfl <;> assumption)
  obtain ⟨x, hx, w, hw, xq, wq, xw⟩ := cross
  exact crossing_case sym loopless out mem inner ((mem x).mpr ⟨hx, xq⟩) hw
    (fun h => wq ((mem w).mp h).2) xw

/-- A strict loss with q first is possible exactly when an induced
three-vertex path either avoids q or has q as an endpoint. -/
theorem prescribed_order_iff (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (out : q ∉ B) :
    (∃ k : V → ℕ, (∀ u ∈ insert q B, ∀ v ∈ insert q B, k u = k v → u = v) ∧
      (∀ x ∈ B, k q < k x) ∧
      ∀ S ⊆ insert q B, ∀ D, Orients U D → TransitiveOn D S →
        (∀ u ∈ S, ∀ v ∈ S, D u v → k u < k v) → S.card < anchoredCap U q (insert q B)) ↔
    ContainsP3 U B ∨ ∃ x ∈ B, ∃ w ∈ B, U x q ∧ ¬ U w q ∧ U x w := by
  classical
  constructor
  · rintro ⟨k, inj, first, small⟩
    by_contra bad
    obtain ⟨noPath, noCross⟩ := not_or.mp bad
    -- Reverse the decreasing-key orientation. With no induced path of
    -- either kind, the entire set is transitive in the proposed order.
    obtain ⟨E, oe, dec, shortcut⟩ := key_order sym loopless k
    let D : Arcs V := fun u v => E v u
    have fwd (u : V) (hu : u ∈ insert q B) (v : V) (hv : v ∈ insert q B)
        (uv : D u v) : k u < k v := by
      refine lt_of_le_of_ne (dec v u uv) fun eq => ?_
      obtain rfl := inj u hu v hv eq
      exact loopless u ((oe u u).1 uv)
    have later {u v : V} (hu : u ∈ insert q B) (hv : v ∈ insert q B) (uv : D u v) :
        v ∈ B := by
      apply (mem_insert.mp hv).resolve_left
      intro vq
      have h := fwd u hu v hv uv
      rw [vq] at h
      rcases mem_insert.mp hu with rfl | ub
      · exact lt_irrefl _ h
      exact (first u ub).not_ge h.le
    have tr : TransitiveOn D (insert q B) := by
      intro u hu v hv w hw uv vw
      obtain ⟨ne, step⟩ := shortcut w v u vw uv
      apply step
      have vb := later hu hv uv
      have wb := later hv hw vw
      have vu := (oe v u).1 uv
      have wv := (oe w v).1 vw
      by_contra gap
      rcases mem_insert.mp hu with rfl | ub
      · exact noCross ⟨v, vb, w, wb, vu, gap, (sym w v).mp wv⟩
      exact noPath ⟨w, wb, v, vb, u, ub, wv, vu, ne, gap⟩
    apply (small _ Subset.rfl D (reverse_orients sym oe) tr fwd).not_ge
    unfold anchoredCap
    exact Finset.sup_le (fun T h => card_le_card (mem_powerset.mp (mem_filter.mp h).1))
  intro good
  by_cases cross : ∃ x ∈ B, ∃ w ∈ B, U x q ∧ ¬ U w q ∧ U x w
  · exact prescribed_order_crossing sym loopless out cross
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩ := good.resolve_right cross
  apply path_case sym loopless out ha hb hc ab bc ac no
  intro u hu uq v hv uv _
  exact by_contra fun gap => cross ⟨u, hu, v, hv, uq, gap, uv⟩

/-- Prescribe q first in an order excluding every forward transitive set
of anchored capacity. Connectedness of B is expressed by the existence
of an edge across every nontrivial cut. -/
theorem prescribed_order_connected (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (connected : ∀ A ⊆ B, A.Nonempty → A ≠ B → ∃ x ∈ A, ∃ y ∈ B, y ∉ A ∧ U x y)
    (out : q ∉ B) (p3 : ContainsP3 U (insert q B)) :
    ∃ k : V → ℕ, (∀ u ∈ insert q B, ∀ v ∈ insert q B, k u = k v → u = v) ∧
      (∀ x ∈ B, k q < k x) ∧
      ∀ S ⊆ insert q B, ∀ D, Orients U D → TransitiveOn D S →
        (∀ u ∈ S, ∀ v ∈ S, D u v → k u < k v) → S.card < anchoredCap U q (insert q B) := by
  classical
  apply (prescribed_order_iff sym loopless out).mpr
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩ := p3
  -- If q is an endpoint of this path, the middle vertex has a crossing edge.
  rcases mem_insert.mp ha with rfl | h
  · exact .inr ⟨b, (mem_insert.mp hb).resolve_left (fun e => loopless a (e ▸ ab)),
      c, (mem_insert.mp hc).resolve_left ac.symm, (sym a b).mp ab,
      fun ca => no ((sym c a).mp ca), bc⟩
  rcases mem_insert.mp hc with rfl | h'
  · exact .inr ⟨b, (mem_insert.mp hb).resolve_left (fun e => loopless c (e ▸ bc)),
      a, h, bc, no, (sym a b).mp ab⟩
  -- Otherwise B contains the nonadjacent vertices a and c. Crossing
  -- the closed neighbourhood of a gives an induced path entirely in B.
  let N := B.filter (fun u => u = a ∨ U a u)
  have an : a ∈ N := mem_filter.mpr ⟨h, .inl rfl⟩
  have cn : c ∉ N := fun e => no (((mem_filter.mp e).2).resolve_left ac.symm)
  have proper : N ≠ B := fun e => cn (e.symm ▸ h')
  obtain ⟨x, xn, y, yb, yn, xy⟩ := connected N (filter_subset _ _) ⟨a, an⟩ proper
  have ay : ¬ U a y := fun e => yn (mem_filter.mpr ⟨yb, .inr e⟩)
  obtain ⟨xb, rfl | ax⟩ := mem_filter.mp xn
  · exact (ay xy).elim
  exact .inl ⟨a, h, x, xb, y, yb, ax, xy, fun e => yn (e ▸ an), ay⟩

/-- Prescribe q first in an order excluding every forward transitive set
of anchored capacity, provided B has a spanning path and adjoining q
gives a graph containing an induced three-vertex path. -/
theorem prescribed_order (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : HasPath U B) (out : q ∉ B) (p3 : ContainsP3 U (insert q B)) :
    ∃ k : V → ℕ, (∀ u ∈ insert q B, ∀ v ∈ insert q B, k u = k v → u = v) ∧
      (∀ x ∈ B, k q < k x) ∧
      ∀ S ⊆ insert q B, ∀ D, Orients U D → TransitiveOn D S →
        (∀ u ∈ S, ∀ v ∈ S, D u v → k u < k v) → S.card < anchoredCap U q (insert q B) :=
  prescribed_order_connected sym loopless (path_connected sym path) out p3

/-- For an arbitrary remainder, exclude every forward transitive set
of anchored capacity. We allow q to move in the order when no edge
crosses between its neighbours and non-neighbours in B minus q. -/
theorem leaf_order (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (hq : q ∈ B) (p3 : ContainsP3 U B) :
    ∃ k : V → ℕ, (∀ u ∈ B, ∀ v ∈ B, k u = k v → u = v) ∧
      ∀ S ⊆ B, ∀ D, Orients U D → TransitiveOn D S →
        (∀ u ∈ S, ∀ v ∈ S, D u v → k u < k v) → S.card < anchoredCap U q B := by
  by_cases cross : ∃ x ∈ B.erase q, ∃ w ∈ B.erase q, U x q ∧ ¬ U w q ∧ U x w
  · obtain ⟨k, inj, _, small⟩ := prescribed_order_crossing sym loopless (notMem_erase q B) cross
    rw [insert_erase hq] at inj small
    exact ⟨k, inj, small⟩
  -- With no crossing edge, every transitive set can take q as a sink.
  have bound : cap U B ≤ anchoredCap U q B := by
    obtain ⟨D, o⟩ := simple_orientation U sym loopless
    obtain ⟨T, E, sub, oe, te, size⟩ := cap_attained U D o B
    have pred : ∀ u ∈ T, u ≠ q → ∀ v ∈ T, E u v → U v q → U u q := by
      intro u hu uq v hv edge vq
      by_contra no
      have ne : v ≠ q := fun e => loopless q (e ▸ vq)
      exact cross ⟨v, mem_erase.mpr ⟨ne, sub hv⟩, u, mem_erase.mpr ⟨uq, sub hu⟩,
        vq, no, (sym u v).mp ((oe u v).1 edge)⟩
    obtain ⟨F, ofF, tf, _, sink⟩ := insert_sink sym loopless oe te q pred
    rw [← size]
    exact (card_le_card (subset_insert q T)).trans
      (anchored_le (insert_subset hq sub) ⟨F, ofF, tf, fun _ v _ => sink v⟩)
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, no⟩ := p3
  obtain ⟨k, inj, small⟩ := excluding_order U sym loopless B ha hb hc ab bc ac no
  exact ⟨k, inj, fun S sub D o tr fwd => (small S sub D o tr fwd).trans_le bound⟩

end GPInterval.Rank.Pair
