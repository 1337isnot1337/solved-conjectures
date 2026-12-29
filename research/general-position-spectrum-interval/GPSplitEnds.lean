import GPSplitDefs
import GPModule
import GPModuleEnds
import GPTouchUpper

/-!
# End cliques across a split

The path complement argument of GPModuleEnds still gives a clique
at the start of the order. If that clique meets the other side, the
contact vertices there can all be put before the path. We show that
the remaining vertices have no edges to this enlarged path.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {A B C X : Finset V} {a b : V} {t : ℕ}

/-- If the path can absorb C and the rest of B is separated, the
module theorem on separated parts realizes the target. With no
remaining vertices the path itself spans the graph. -/
private theorem separated_contacts (cut : SplitCut U A B a b)
    (sub : C ⊆ B) (path : HasPath U (A ∪ C))
    (none : ∀ u ∈ A ∪ C, ∀ y ∈ B \ C, ¬ U u y)
    (lo : cap U B + 2 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  have cover : A ∪ C ∪ (B \ C) = univ := by
    rw [union_assoc, union_sdiff_of_subset sub, cut.cover]
  by_cases ne : (B \ C).Nonempty
  · obtain ⟨z, hz⟩ := ne
    have dis : Disjoint (A ∪ C) (B \ C) := by
      apply disjoint_left.mpr
      intro u hu hy
      obtain ⟨ub, uc⟩ := mem_sdiff.mp hy
      exact disjoint_left.mp cut.dis ((mem_union.mp hu).resolve_right uc) ub
    have sep : ModuleCut U (A ∪ C) (B \ C) :=
      ⟨cut.sym, cut.loopless, cover, dis, fun u hu v hv w hw =>
        iff_of_false (none u hu v hv) (none u hu w hw)⟩
    obtain ⟨D, o⟩ := simple_orientation U cut.sym cut.loopless
    obtain ⟨S, E, ss, e, tr, num⟩ := cap_attained U D o (B \ C)
    have small : cap U (B \ C) ≤ cap U B :=
      num.symm.trans_le (trans_bound e (ss.trans sdiff_subset) tr)
    exact module_separate_upper sep hz (fun u hu => none u hu z hz) path (by omega) hi
  rw [not_nonempty_iff_eq_empty.mp ne, union_empty] at cover
  rw [cover] at path
  have size := hi.trans (capacity_le_card U univ)
  rw [card_univ] at size
  exact (traceable_spectrum U cut.sym cut.loopless path (by omega) t).mpr ⟨by omega, hi⟩

/-- A contact in X joins all the contacts of B to the same clique.
Any edge from that clique into the rest of B would give an induced
three-vertex path in a connected set containing X. -/
private theorem absorb_contacts (cut : SplitCut U A B a b)
    {r : V → ℕ} (ord : PathOrder U A r) (sub : X ⊆ A)
    (first : ∀ u ∈ A, r u = 0 → u ∈ X) (cl : Clique U X)
    (no : ∀ K ⊆ X ∪ B, X ⊆ K → ¬ DisconnectedOn U K → ¬ ContainsP3 U K)
    {x : V} (hx : x ∈ X) (xb : U x b)
    (lo : cap U B + 2 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  classical
  let C := B.filter fun u => U u a
  have cb : C ⊆ B := filter_subset _ _
  have adj (y : V) (hy : y ∈ X ∪ C) (ne : x ≠ y) : U x y := by
    rcases mem_union.mp hy with h | h
    · exact cl x hx y h ne
    exact (cut.cross x (sub hx) y (cb h)).mpr ⟨xb, (mem_filter.mp h).2⟩
  have xs : X ∪ C ⊆ X ∪ B := union_subset_union (Subset.refl _) cb
  have all : Clique U (X ∪ C) :=
    complete_at_contact cut.sym (mem_union_left _ hx) adj (no _ xs subset_union_left)
  have dis : Disjoint C A := disjoint_of_subset_left cb cut.dis.symm
  have cc : Clique U C := fun u hu v hv => all u (mem_union_right _ hu) v (mem_union_right _ hv)
  obtain ⟨s, order⟩ := complete_order cc
  obtain ⟨f, whole, _, _⟩ := concatenate order ord dis (by
    intro u hu _ v hv start
    have ne : u ≠ v := ne_of_mem_of_not_mem hu (disjoint_right.mp dis hv)
    exact all u (mem_union_right _ hu) v (mem_union_left _ (first v hv start)) ne)
  rw [union_comm] at whole
  refine separated_contacts cut cb ⟨f, whole⟩ ?_ lo hi
  intro u hu y hy uy
  obtain ⟨yb, yc⟩ := mem_sdiff.mp hy
  have gap (v : V) (hv : v ∈ A) (vy : U v y) : False :=
    yc (mem_filter.mpr ⟨yb, ((cut.cross v hv y yb).mp vy).2⟩)
  rcases mem_union.mp hu with ua | uc
  · exact gap u ua uy
  have conn := touch_connected (connected_order (complete_order all))
    ⟨u, mem_union_right _ uc, (cut.sym _ _).mp uy⟩
  have bound : insert y (X ∪ C) ⊆ X ∪ B := insert_subset (mem_union_right _ yb) xs
  have triple := no _ bound (subset_union_left.trans (subset_insert _ _)) conn
  have xu := adj u (mem_union_right _ uc) (ne_of_mem_of_not_mem (sub hx) (disjoint_left.mp dis uc))
  have ne : x ≠ y := ne_of_mem_of_not_mem (sub hx) (disjoint_right.mp cut.dis yb)
  exact triple ⟨x, mem_insert_of_mem (mem_union_left _ hx), u, mem_insert_of_mem (mem_union_right _ uc),
    y, mem_insert_self _ _, xu, uy, ne, gap x (sub hx)⟩

/-- A missing high score forces an initial clique avoiding every
contact, in every spanning order of the traceable side. -/
theorem split_ends (cut : SplitCut U A B a b) (t : ℕ) (lo : cap U B + 2 ≤ t)
    (hi : t ≤ cap U univ) (miss : Bip.Missing U t)
    (r : V → ℕ) (ord : PathOrder U A r) :
    Clique U (before A r (t-cap U B-1)) ∧
      ∀ x ∈ before A r (t-cap U B-1), ¬ U b x := by
  obtain ⟨D, o⟩ := simple_orientation U cut.sym cut.loopless
  have budget (S : Finset V) : cap U (S ∪ B) ≤ S.card + cap U B :=
    (capacity_sum o _ _).trans (Nat.add_le_add_right (capacity_le_card U S) _)
  have size := budget A
  rw [cut.cover] at size
  let k := t - cap U B - 1
  let X := before A r k
  let P := A \ X
  have bound : k < A.card := by unfold k; omega
  have pos : 0 < k := by unfold k; omega
  obtain ⟨count, tail, head⟩ := path_parts ord bound.le
  have xs : X ⊆ A := filter_subset _ _
  have nx : X.card = k := by
    have := card_sdiff_add_card_eq_card xs
    change (A \ X).card = A.card - k at count
    omega
  have full : univ \ P = X ∪ B := by
    ext u
    have mem : u ∈ A ∨ u ∈ B := mem_union.mp (cut.cover.symm ▸ mem_univ u)
    have dis : u ∈ A → u ∉ B := fun h => disjoint_left.mp cut.dis h
    simp only [P, mem_sdiff, mem_univ, mem_union]
    tauto
  have low : cap U (univ \ P) < t := by
    rw [full]
    apply lt_of_le_of_lt (budget X)
    unfold k at nx
    omega
  obtain ⟨e, he, re⟩ := ord.onto k bound
  have ep : e ∈ P := mem_sdiff.mpr ⟨he, fun h => (mem_filter.mp h).2.ne re⟩
  obtain ⟨v, hv, rv⟩ := ord.onto (k-1) (by omega)
  have vx : v ∈ X := mem_filter.mpr ⟨hv, by omega⟩
  have ev := (cut.sym v e).mp (ord.next v hv e he (by omega))
  have no (K : Finset V) (sub : K ⊆ X ∪ B) (xk : X ⊆ K)
      (conn : ¬ DisconnectedOn U K) : ¬ ContainsP3 U K := by
    intro seed
    obtain ⟨D, o, eq⟩ := path_touch_upper cut.sym cut.loopless tail ep (by simp [re])
      (show K ⊆ univ \ P by rwa [full]) conn seed ⟨v, xk vx, ev⟩ t low hi
    exact miss D o eq
  have path : HasPath U X := ⟨r, head⟩
  have cl : Clique U X := (clique_or_path cut.sym path).resolve_right
    (no X subset_union_left (Subset.refl _) (connected_order path))
  refine ⟨cl, ?_⟩
  intro x hx bx
  have first (u : V) (hu : u ∈ A) (start : r u = 0) : u ∈ X :=
    mem_filter.mpr ⟨hu, by omega⟩
  obtain ⟨E, e', eq⟩ := absorb_contacts cut ord xs first cl no hx ((cut.sym _ _).mp bx) lo hi
  exact miss E e' eq

end GPInterval.Rank.Pair.Top
