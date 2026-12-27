import GPThreeBase
import GPThreeGrow
import GPThreePaths
import GPThreeForce

/-!
# A connector between two of three separators

The lower interval first grows along one middle stretch. After changing
the complementary path, it grows along the other stretch until only
the connector is left outside the terminal set.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
    {r : V → ℕ} {I M N J C K L P : Finset V} {p q z x y : V} {t : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem three_subpath {A B : Finset V} (sub : A ⊆ B) (h : ContainsP3 U A) : ContainsP3 U B := by
  obtain ⟨a, ha, b, hb, c, hc, ed⟩ := h
  exact ⟨a, sub ha, b, sub hb, c, sub hc, ed⟩

omit [Fintype V] [DecidableEq V] in
private theorem sub_cap {A B : Finset V} (o : Orients U D) (sub : A ⊆ B) :
    cap U A ≤ cap U B := by
  obtain ⟨T, E, sb, oe, tr, size⟩ := cap_attained U D o A
  exact size.symm.trans_le (trans_bound oe (sb.trans sub) tr)

omit [Fintype V] in
private theorem add_one (o : Orients U D) (A : Finset V) (x : V) :
    cap U (insert x A) ≤ cap U A + 1 := by
  have sub : insert x A \ A ⊆ {x} := fun _ h =>
    mem_singleton.mpr ((mem_insert.mp (mem_sdiff.mp h).1).resolve_right (mem_sdiff.mp h).2)
  exact (cap_growth U D o _ _ (subset_insert _ _)).trans
    (Nat.add_le_add_left ((card_le_card sub).trans_eq (card_singleton _)) _)

private theorem first_low (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C) :
    cap U (I ∪ J ∪ M) < t := by
  have end_low : cap U I + cap U J < t := by
    have nc {A : Finset V} (h : ContainsP3 U A) : ¬ Clique U A := by
      obtain ⟨a, ha, _, _, c, hc, _, _, ne, no⟩ := h
      exact fun cl => no (cl _ ha _ hc ne)
    have left := nc sc.left
    have right := nc sc.right
    have sep := sc.separation
    by_contra! hi
    rw [sc.front_eq] at left
    rw [sc.back_eq] at right
    rw [sc.front_eq, sc.back_eq] at hi sep
    exact end_segments m sc.ord sc.span left right sep hi
  have pq := sc.pq
  have qz := sc.qz
  have eq : univ \ (insert q (insert z N) ∪ M) = insert p (I ∪ J) := by
    ext v
    simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_insert, sc.fst, sc.mid, sc.nxt,
      sc.lst, sc.eqr]
    omega
  obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
  have low : cap U (univ \ (insert q (insert z N) ∪ M)) ≤ t := by
    rw [eq]
    have := capacity_sum o I J
    have := add_one o (I ∪ J) p
    omega
  have out : p ∉ insert q (insert z N) ∪ M := by
    simp only [mem_union, mem_insert, sc.mid, sc.nxt, sc.eqr]
    omega
  have only (v) (hv : v ∈ ({p,q,z} : Finset V)) (no : v ∉ insert q (insert z N)) : v = p := by
    simp only [mem_insert, mem_singleton] at hv no
    tauto
  have left : I ⊆ (univ \ (insert q (insert z N) ∪ M)).erase p ∩ C := by
    rw [eq]
    intro v hv
    have ne : v ≠ p := fun e => sc.ix _ hv (by simp [e])
    exact mem_inter.mpr ⟨mem_erase.mpr ⟨ne, mem_insert_of_mem (mem_union_left _ hv)⟩, sc.ci hv⟩
  have right : J ⊆ (univ \ (insert q (insert z N) ∪ M)).erase p \ C := by
    rw [eq]
    intro v hv
    have ne : v ≠ p := fun e => sc.jx _ hv (by simp [e])
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne, mem_insert_of_mem (mem_union_right _ hv)⟩,
      disjoint_left.mp sc.cj hv⟩
  have high := (three_grow m sc.split (sc.first_ext m.sym) (mem_insert_self ..) only out
    (three_subpath left sc.left) (three_subpath right sc.right) low).1
  have inc : I ∪ J ∪ M ⊆ univ \ insert q (insert z N) := by
    intro v hv
    simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_insert, sc.fst, sc.mid, sc.nxt,
      sc.lst, sc.eqr] at hv ⊢
    omega
  exact (sub_cap o inc).trans_lt high

private theorem both_low (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N) : cap U (I ∪ J ∪ K) < t := by
  rcases k with rfl | rfl
  · exact first_low m sc
  rw [union_comm I J]
  exact first_low m (sc.rev m.sym)

private theorem spare (sc : ThreeCut U r I M N J p q z C)
    (hx : x ∈ ({p,q,z} : Finset V)) (hy : y ∈ ({p,q,z} : Finset V)) (xy : x ≠ y) :
    ∃ w ∈ ({p,q,z} : Finset V), w ≠ x ∧ w ≠ y ∧ ∀ v ∈ ({p,q,z} : Finset V),
      v ≠ x → v ≠ y → v = w := by
  have pq : p ≠ q := fun e => sc.pq.ne (congrArg r e)
  have qz : q ≠ z := fun e => sc.qz.ne (congrArg r e)
  have pz : p ≠ z := fun e => (sc.pq.trans sc.qz).ne (congrArg r e)
  let T := (({p,q,z} : Finset V).erase x).erase y
  have sy : y ∈ ({p,q,z} : Finset V).erase x := mem_erase.mpr ⟨xy.symm, hy⟩
  have one : T.card = 1 := by
    unfold T
    rw [card_erase_of_mem sy, card_erase_of_mem hx, card_insert_of_notMem (by simp [pq, pz]),
      card_pair qz]
  obtain ⟨w, hw⟩ := card_eq_one.mp one
  have wm : w ∈ T := by simp [hw]
  obtain ⟨wy, wxs⟩ := mem_erase.mp wm
  obtain ⟨wx, ws⟩ := mem_erase.mp wxs
  refine ⟨w, ws, wx, wy, ?_⟩
  intro v hv vx vy
  have mem : v ∈ T := mem_erase.mpr ⟨vy, mem_erase.mpr ⟨vx, hv⟩⟩
  simpa [hw] using mem

private theorem cover_stretches (sc : ThreeCut U r I M N J p q z C)
    (kl : K = M ∧ L = N ∨ K = N ∧ L = M) (v : V) :
    v ∈ I ∪ J ∪ K ↔ v ∉ ({p,q,z} : Finset V) ∧ v ∉ L := by
  have := sc.pq
  have := sc.qz
  rcases kl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [mem_union, mem_insert, mem_singleton, sc.fst, sc.mid, sc.nxt, sc.lst, sc.eqr] <;>
    omega

/-- Use either middle stretch K in the first stage. Any unused
vertices of the other middle stretch L are traversed after the connector P. -/
theorem three_connector (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (kl : K = M ∧ L = N ∨ K = N ∧ L = M)
    (hx : x ∈ ({p,q,z} : Finset V)) (hy : y ∈ ({p,q,z} : Finset V)) (xy : x ≠ y)
    (path : ThreePath U P x y)
    (clean : ∀ v ∈ P, v ∈ ({p,q,z} : Finset V) → v = x ∨ v = y)
    (ext : ThreeExt U P (L \ P))
    (left : ContainsP3 U (((I ∪ J ∪ K) \ P) ∩ C))
    (right : ContainsP3 U (((I ∪ J ∪ K) \ P) \ C)) : ThreeLoss U P t := by
  obtain ⟨w, ws, wx, wy, unique⟩ := spare sc hx hy xy
  obtain ⟨_, _, xp, yp, _⟩ := path
  have only (v) (hv : v ∈ ({p,q,z} : Finset V)) (no : v ∉ P) : v = w :=
    unique _ hv (fun e => no (e.symm ▸ xp)) (fun e => no (e.symm ▸ yp))
  have wp : w ∉ P := fun h => (clean _ h ws).elim wx wy
  have wl : w ∉ L := by
    rcases kl with ⟨_, e⟩ | ⟨_, e⟩
    · rw [e]; exact fun h => sc.nx _ h ws
    rw [e]; exact fun h => sc.mx _ h ws
  have out : w ∉ P ∪ (L \ P) := by simp [wp, wl]
  have eq : (univ \ (P ∪ (L \ P))).erase w = (I ∪ J ∪ K) \ P := by
    ext v
    simp only [mem_erase, mem_sdiff, mem_univ, true_and, mem_union,
      cover_stretches sc kl v]
    exact ⟨fun h => ⟨⟨fun vs => h.1 (only _ vs (fun vp => h.2 (.inl vp))),
      fun vl => h.2 (.inr ⟨vl, fun vp => h.2 (.inl vp)⟩)⟩, fun vp => h.2 (.inl vp)⟩,
      fun h => ⟨fun e => h.1.1 (e.symm ▸ ws), fun g => g.elim h.2 (fun j => h.1.2 j.1)⟩⟩
  have low : cap U (univ \ (P ∪ (L \ P))) ≤ t := by
    have inside : w ∈ univ \ (P ∪ (L \ P)) := mem_sdiff.mpr ⟨mem_univ _, out⟩
    rw [← insert_erase inside, eq]
    obtain ⟨_, o⟩ := simple_orientation U m.sym m.loopless
    have start := both_low m sc (K := K) (kl.imp And.left And.left)
    have le := sub_cap o (show (I ∪ J ∪ K) \ P ⊆ I ∪ J ∪ K from sdiff_subset)
    exact (add_one o _ _).trans (Nat.succ_le_of_lt (le.trans_lt start))
  rw [← eq] at left right
  exact (three_grow m sc.split ext ws only out left right low).2

private theorem normal_connector (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N)
    (hx : x ∈ ({p,q,z} : Finset V)) (hy : y ∈ ({p,q,z} : Finset V)) (xy : x ≠ y)
    (path : ThreePath U P x y) (sub : P ⊆ insert x (insert y (I ∪ K)))
    (left : ContainsP3 U (((I ∪ K) \ P) ∩ C)) : ThreeLoss U P t := by
  obtain ⟨L, kl⟩ : ∃ L, K = M ∧ L = N ∨ K = N ∧ L = M := by
    rcases k with h | h
    · exact ⟨N, .inl ⟨h, rfl⟩⟩
    exact ⟨M, .inr ⟨h, rfl⟩⟩
  have apart (v) (hv : v ∈ L) : v ∉ ({p,q,z} : Finset V) := by
    rcases kl with ⟨_, h⟩ | ⟨_, h⟩
    · exact sc.nx _ (h ▸ hv)
    exact sc.mx _ (h ▸ hv)
  have inside (v) (vp : v ∈ P) (vx : v ≠ x) (vy : v ≠ y) : v ∈ I ∪ K :=
    (mem_insert.mp ((mem_insert.mp (sub vp)).resolve_left vx)).resolve_left vy
  have toF : I ∪ K ⊆ I ∪ J ∪ K := union_subset_union subset_union_left Subset.rfl
  have clean (v) (vp : v ∈ P) (vs : v ∈ ({p,q,z} : Finset V)) : v = x ∨ v = y := by
    by_contra! h
    exact ((cover_stretches sc kl v).mp (toF (inside v vp h.1 h.2))).1 vs
  have dis : Disjoint P L := by
    refine disjoint_left.mpr fun v vp vl => ?_
    have h := inside v vp (fun e => apart _ vl (e.symm ▸ hx)) (fun e => apart _ vl (e.symm ▸ hy))
    exact ((cover_stretches sc kl v).mp (toF h)).2 vl
  have ext : ThreeExt U P (L \ P) := by
    rw [sdiff_eq_self_of_disjoint dis.symm]
    rcases kl with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact sc.ext_nxt m.sym path hx hy xy dis
    exact sc.ext_mid m.sym path hx hy xy dis
  apply three_connector m sc kl hx hy xy path clean ext
  · exact three_subpath (inter_subset_inter (sdiff_subset_sdiff toF Subset.rfl) Subset.rfl) left
  refine three_subpath ?_ sc.right
  intro v vj
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ vj), ?_⟩,
    disjoint_left.mp sc.cj vj⟩
  intro vp
  have h := inside v vp (fun e => sc.jx _ vj (e.symm ▸ hx)) (fun e => sc.jx _ vj (e.symm ▸ hy))
  have := sc.qz
  have := sc.pq
  rcases k with rfl | rfl <;> simp only [mem_union, sc.fst, sc.mid, sc.nxt, sc.lst] at h vj <;> omega

/-- Placing a connector within a middle stretch leaves both outer triples intact. -/
theorem three_outer_loss (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N)
    (hx : x ∈ ({p,q,z} : Finset V)) (hy : y ∈ ({p,q,z} : Finset V)) (xy : x ≠ y)
    (path : ThreePath U P x y) (sub : P ⊆ insert x (insert y K)) : ThreeLoss U P t := by
  apply normal_connector m sc k hx hy xy path
    (sub.trans (insert_subset_insert _ (insert_subset_insert _ subset_union_right)))
  refine three_subpath ?_ sc.left
  intro v vi
  refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ vi, ?_⟩, sc.ci vi⟩
  intro h
  have vk := (mem_insert.mp ((mem_insert.mp (sub h)).resolve_left
    (fun e => sc.ix _ vi (e.symm ▸ hx)))).resolve_left (fun e => sc.ix _ vi (e.symm ▸ hy))
  have := sc.pq
  rcases k with rfl | rfl <;> simp only [sc.fst, sc.mid, sc.nxt] at vi vk <;> omega

/-- A connector may also use vertices of the first stretch, provided
a triple survives on its side. -/
theorem three_loss (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (k : K = M ∨ K = N)
    (hx : x ∈ ({p,q,z} : Finset V)) (hy : y ∈ ({p,q,z} : Finset V)) (xy : x ≠ y)
    (path : ThreePath U P x y) (sub : P ⊆ insert x (insert y (I ∪ K)))
    (left : ContainsP3 U ((I ∪ K) \ P)) (kc : K ⊆ C) : ThreeLoss U P t := by
  apply normal_connector m sc k hx hy xy path sub
  exact three_subpath (fun _ h =>
    mem_inter.mpr ⟨h, union_subset sc.ci kc (mem_sdiff.mp h).1⟩) left

theorem three_independent (m : MissingDegree U t) (sc : ThreeCut U r I M N J p q z C)
    (hx : x ∈ ({p,q,z} : Finset V)) (hy : y ∈ ({p,q,z} : Finset V)) : ¬ U x y := by
  intro e
  have xy : x ≠ y := fun h => m.loopless y (h ▸ e)
  have loss := three_outer_loss m sc (K := M) (.inl rfl) hx hy xy (threePath_two m.sym xy e)
    (by intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢; tauto)
  exact short_bound m loss (.inl (by rw [card_pair xy]; decide))

end GPInterval.Rank.Pair
