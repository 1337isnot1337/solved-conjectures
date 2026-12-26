import GPExtraClique

/-!
# A cut vertex with cliques at the two ends of a Hamilton path

Remove the last vertex of the first clique from the selected ends. The
remaining ends are anticomplete cliques. Ordering them by first-entry
distance gives the lower bound. A rank function extending across the cut
vertex makes an additional endpoint lie on the same geodesic as the
intervening path, giving the upper bound.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U D : Arcs V} {r : V → ℕ} {A H : Finset V}

/-- Follow the increasing ranks, allowing a walk of length zero. -/
private theorem follow (ord : PathOrder U A r) (rank : Ranked D A r A.card)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (le : r x ≤ r y) :
    Walk D (r y - r x) x y := by
  induction eq : r y - r x generalizing x with
  | zero => exact ord.inj x hx y hy (by omega)
  | succ n ih =>
    have := rank.lt y hy
    obtain ⟨v, hv, rv⟩ := rank.onto (r x + 1) (by omega)
    exact ⟨v, rank.next x hx v hv rv.symm, ih hv (by omega) (by omega)⟩

private theorem walk_rise (f : V → ℕ) (step : ∀ u v, D u v → f v ≤ f u + 1)
    {x y : V} {n : ℕ} (w : Walk D n x y) : f y ≤ f x + n := by
  induction n generalizing x with
  | zero => exact le_of_eq (congrArg f (show x = y from w).symm)
  | succ n ih =>
    obtain ⟨u, xu, uy⟩ := w
    have := step x u xu
    have := ih uy
    omega

variable [Fintype V] [DecidableEq V]

/-- If the geodesic extends to one vertex of H, selecting all of H
allows at most one vertex on the original geodesic. -/
private theorem extended_bound (st : Bip.State U H D)
    (ord : PathOrder U (univ \ H) r) (rank : Ranked D (univ \ H) r (univ \ H).card)
    (f : V → ℕ) (step : ∀ u v, D u v → f v ≤ f u + 1)
    (same : ∀ x ∈ univ \ H, f x = r x) {z a : V} (hz : z ∈ univ \ H)
    (last : r z + 1 = (univ \ H).card) (ha : a ∈ H) (za : D z a)
    (level : f a = r z + 1) : score D ≤ H.card + 1 := by
  by_contra! large
  obtain ⟨S, g, size⟩ := score_max D
  have two := st.path_count g
  have total := card_inter_add_card_sdiff S H
  have sub : (S ∩ H).card ≤ H.card := card_le_card inter_subset_right
  have all : H ⊆ S := by
    have eq := eq_of_subset_of_card_le (show S ∩ H ⊆ H from inter_subset_right) (by omega)
    exact eq ▸ inter_subset_left
  have small : (S \ H).card ≤ 1 := by
    have forbid (x y : V) (hx : x ∈ S \ H) (hy : y ∈ S \ H) (lt : r x < r y) : False := by
      obtain ⟨xs, xout⟩ := mem_sdiff.mp hx
      obtain ⟨ys, yout⟩ := mem_sdiff.mp hy
      have xp := mem_sdiff.mpr ⟨mem_univ x, xout⟩
      have yp := mem_sdiff.mpr ⟨mem_univ y, yout⟩
      have := rank.lt y yp
      have yz := follow ord rank yp hz (by omega)
      have tail : Walk D 1 z a := ⟨a, za, rfl⟩
      apply g x xs y ys a (all ha) (fun h => lt.ne (congrArg r h))
        (fun h => yout (h.symm ▸ ha)) (fun h => xout (h.symm ▸ ha))
      refine ⟨_, _, follow ord rank xp yp lt.le, Two.append yz tail, ?_⟩
      intro n hn w
      have := walk_rise f step w
      rw [level, same x xp] at this
      omega
    apply card_le_one.mpr
    intro x hx y hy
    apply ord.inj x (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩)
      y (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hy).2⟩)
    exact le_antisymm (le_of_not_gt (forbid y x hy hx)) (le_of_not_gt (forbid x y hx hy))
  omega

/-- A common order by decreasing key is transitive on the union of
two anticomplete cliques. -/
private theorem order_two_cliques (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (B C : Finset V) (left : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → U x y)
    (right : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → U x y)
    (sep : ∀ x ∈ B, ∀ y ∈ C, ¬ U x y) (f : V → ℕ) :
    ∃ D, Orients U D ∧ TransitiveOn D (B ∪ C) ∧
      ∀ x ∈ B ∪ C, ∀ y ∈ B ∪ C, D x y → f y ≤ f x := by
  obtain ⟨D, o, dec, short⟩ := key_order sym loopless f
  refine ⟨D, o, ?_, fun x _ y _ => dec x y⟩
  intro x hx y hy w hw xy yw
  obtain ⟨ne, forward⟩ := short x y w xy yw
  have e := (o x y).1 xy
  have g := (o y w).1 yw
  apply forward
  rcases mem_union.mp hy with yb | yc
  · exact left x ((mem_union.mp hx).resolve_right fun h => sep y yb x h ((sym x y).mp e))
      w ((mem_union.mp hw).resolve_right fun h => sep y yb w h g) ne
  exact right x ((mem_union.mp hx).resolve_left fun h => sep x h y yc e)
    w ((mem_union.mp hw).resolve_left fun h => sep w h y yc ((sym y w).mp g)) ne

/-- Transfer the last vertex of the initial clique to the intervening
path. The first-entry order selects it along with both remaining cliques. -/
theorem moved_clique_cut (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) {r : V → ℕ} (ord : PathOrder U univ r)
    (m : ℕ) (hm : m+1 < Fintype.card V) (C : Finset V)
    (mem : ∀ x, x ∈ C ↔ m < r x)
    (sep : ∀ x ∈ front r m, ∀ y ∈ C, ¬ U x y)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → U x y)
    (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ m)
    (left : ∀ x ∈ front r k, ∀ y ∈ front r k, x ≠ y → U x y) :
    ∃ D, Orients U D ∧ score D = C.card + k := by
  let B := front r (k-1)
  let H := B ∪ C
  let q (x : V) := r x - (k-1)
  have mid (x : V) : x ∈ univ \ H ↔ k-1 ≤ r x ∧ r x < m+1 := by
    simp only [mem_sdiff, mem_univ, true_and, H, B, mem_union, mem_front, mem x]
    omega
  have path : PathOrder U (univ \ H) q :=
    middle_order ord _ (k-1) (m+1) (by omega) hm.le mid
  have incl : B ⊆ front r k :=
    fun x hx => mem_front.mpr (by have := mem_front.mp hx; omega)
  have cross (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ C) : ¬ U x y :=
    sep x (mem_front.mpr ((mem_front.mp (incl hx)).trans_le hi)) y hy
  obtain ⟨p, _, rp⟩ := ord.onto (k-1) (by rw [card_univ]; omega)
  have hp := (mem_sdiff.mp ((mid p).mpr (by omega))).2
  obtain ⟨D, st, rank, general⟩ := entry_start_order sym loopless path p hp
    (fun f _ _ => order_two_cliques sym loopless B C
      (fun x hx y hy => left x (incl hx) y (incl hy)) cl cross f)
  have lower := score_bound D _ general
  rw [card_insert_of_notMem hp] at lower
  obtain ⟨z, hz, rz⟩ := ord.onto m (by rw [card_univ]; omega)
  obtain ⟨a, ha, ra⟩ := ord.onto (m+1) (by rw [card_univ]; omega)
  have zp := (mid z).mpr (by omega)
  have ah : a ∈ H := mem_union_right _ ((mem a).mpr (by omega))
  have za := st.into (mem_sdiff.mp zp).2 ah (ord.next z hz a ha (by omega))
  have last : q z + 1 = (univ \ H).card := by
    have := path.lt z zp
    by_contra no
    obtain ⟨v, hv, rv⟩ := path.onto (q z + 1) (by omega)
    have := (mid v).mp hv
    unfold q at rv
    omega
  -- Truncate the original rank on the two ends. Only z can send an
  -- edge to the final clique from an earlier path position.
  let f (x : V) := min (m+1) (r x) - (k-1)
  have same (x : V) (hx : x ∈ univ \ H) : f x = q x := by
    simp [f, q, min_eq_right ((mid x).mp hx).2.le]
  have step (x y : V) (xy : D x y) : f y ≤ f x + 1 := by
    by_cases h : y ∈ H
    · rcases mem_union.mp h with yb | yc
      · have := mem_front.mp yb
        unfold f
        omega
      have bound : m ≤ r x := le_of_not_gt fun lt =>
        sep x (mem_front.mpr lt) y yc ((st.o x y).1 xy)
      unfold f
      omega
    have yp := mem_sdiff.mpr ⟨mem_univ y, h⟩
    obtain ⟨xp, le⟩ := rank.step x y yp xy
    rwa [same x xp, same y yp]
  have upper := extended_bound st path rank f step same zp last ah za
    (by unfold f q; omega)
  have dis : Disjoint B C := by
    apply disjoint_left.mpr
    intro x hx hy
    have := mem_front.mp hx
    have := (mem x).mp hy
    omega
  have size : H.card = k-1 + C.card := by
    rw [show H = B ∪ C from rfl, card_union_of_disjoint dis]
    exact congrArg (· + C.card) (card_front ord (k-1) (by omega))
  exact ⟨D, st.o, by omega⟩

end GPInterval.Rank
