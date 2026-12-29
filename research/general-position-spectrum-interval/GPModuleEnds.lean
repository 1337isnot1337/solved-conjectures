import GPModuleDefs
import GPTouchUpper
import GPMiddleReposition

/-!
# End cliques outside a module

As in the one-vertex argument of GPApexCluster, a path touching a
noncomplete component would realize the missing score. Here the
capacity budget for the complement includes the whole module.
If an initial vertex is a contact, the module joins the same
component, and its vertices can all be put before the path.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V] {U : Arcs V} {A B H : Finset V} {x : V}

private theorem connected_order (path : HasPath U H) : ¬ DisconnectedOn U H := by
  intro cut
  have empty : HasPath U ∅ := ⟨fun _ => 0, by constructor <;> simp⟩
  obtain ⟨_, ⟨y, hy⟩, _⟩ := split_paths path empty (by simpa using cut)
  exact notMem_empty y hy

private theorem complete_order (cl : Clique U H) : HasPath U H := by
  let f := H.equivFin
  let r (v : V) := if h : v ∈ H then (f ⟨v,h⟩).val else 0
  have val (v : V) (hv : v ∈ H) : r v = (f ⟨v,hv⟩).val := dite_eq_left hv
  refine ⟨r, fun v hv => (val v hv).trans_lt (f ⟨v,hv⟩).isLt, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨⟨v,hv⟩, eq⟩ := f.surjective ⟨j,hj⟩
    exact ⟨v, hv, (val v hv).trans (congrArg Fin.val eq)⟩
  · intro u hu v hv eq
    rw [val u hu, val v hv] at eq
    exact congrArg Subtype.val (f.injective (Fin.ext eq))
  intro u hu v hv step
  exact cl u hu v hv (by rintro rfl; omega)

/-- With a universal vertex, any missing edge gives an induced three-vertex path. -/
private theorem complete_at_contact (sym : ∀ u v, U u v ↔ U v u)
    (hx : x ∈ H) (adj : ∀ y ∈ H, x ≠ y → U x y)
    (no : ¬ DisconnectedOn U H → ¬ ContainsP3 U H) : Clique U H := by
  have conn : ¬ DisconnectedOn U H := by
    rintro ⟨C, a, ha, b, hb, ac, bc, closed⟩
    have same (y : V) (hy : y ∈ H) : x ∈ C ↔ y ∈ C := by
      by_cases eq : x = y
      · rw [eq]
      exact closed x hx y hy (adj y hy eq)
    exact bc ((same b hb).mp ((same a ha).mpr ac))
  intro a ha b hb ne
  by_cases xa : x = a
  · subst a
    exact adj b hb ne
  have ax := (sym _ _).mp (adj a ha xa)
  by_cases xb : x = b
  · subst b
    exact ax
  exact by_contra fun gap => no conn ⟨a, ha, x, hx, b, hb, ax, adj b hb xb, ne, gap⟩

variable [Fintype V] {z : V}

private theorem module_budget (cut : ModuleCut U A B) (X : Finset V) :
    cap U (X ∪ B) ≤ X.card + cap U B := by
  obtain ⟨D, o⟩ := simple_orientation U cut.sym cut.loopless
  have upper := cap_growth U D o B (X ∪ B) subset_union_right
  have sub : (X ∪ B) \ B ⊆ X := fun _ h =>
    (mem_union.mp (mem_sdiff.mp h).1).resolve_right (mem_sdiff.mp h).2
  have := card_le_card sub
  omega

theorem module_bound (cut : ModuleCut U A B) : cap U univ ≤ A.card + cap U B := by
  rw [← cut.cover]
  exact module_budget cut A

/-- Every spanning order outside the module begins with a clique of
length t − c(B) − 1, and none of its vertices meets the module. -/
theorem module_ends (cut : ModuleCut U A B) (hz : z ∈ B) (nt : ¬ HasPath U univ)
    (t : ℕ) (lo : cap U B + 2 ≤ t) (hi : t ≤ cap U univ) (miss : Bip.Missing U t)
    (r : V → ℕ) (ord : PathOrder U A r) :
    Clique U (before A r (t-cap U B-1)) ∧
      ∀ x ∈ before A r (t-cap U B-1), ¬ U z x := by
  let k := t - cap U B - 1
  let X := before A r k
  let P := A \ X
  have size := hi.trans (module_bound cut)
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
    apply lt_of_le_of_lt (module_budget cut X)
    unfold k at nx
    omega
  obtain ⟨e, he, re⟩ := ord.onto k bound
  have ep : e ∈ P := mem_sdiff.mpr ⟨he, fun h => (mem_filter.mp h).2.ne re⟩
  obtain ⟨v, hv, rv⟩ := ord.onto (k-1) (by omega)
  have vx : v ∈ X := mem_filter.mpr ⟨hv, by omega⟩
  have ev := (cut.sym v e).mp (ord.next v hv e he (by omega))
  have no (K : Finset V) (sub : K ⊆ X ∪ B) (vk : v ∈ K)
      (conn : ¬ DisconnectedOn U K) : ¬ ContainsP3 U K := by
    intro seed
    obtain ⟨D, o, eq⟩ := path_touch_upper cut.sym cut.loopless tail ep (by simp [re])
      (show K ⊆ univ \ P by rwa [full]) conn seed ⟨v, vk, ev⟩ t low hi
    exact miss D o eq
  have path : HasPath U X := ⟨r, head⟩
  have cl : Clique U X := (clique_or_path cut.sym path).resolve_right
    (no X subset_union_left vx (connected_order path))
  refine ⟨cl, ?_⟩
  intro x hx zx
  have adj (y : V) (hy : y ∈ X ∪ B) (ne : x ≠ y) : U x y := by
    rcases mem_union.mp hy with yx | yb
    · exact cl x hx y yx ne
    exact (cut.hom x (xs hx) z hz y yb).mp ((cut.sym _ _).mp zx)
  have all : Clique U (X ∪ B) :=
    complete_at_contact cut.sym (mem_union_left _ hx) adj
      (no _ (Subset.refl _) (mem_union_left _ vx))
  have bc : Clique U B := fun b hb c hc => all b (mem_union_right _ hb) c (mem_union_right _ hc)
  obtain ⟨s, order⟩ := complete_order bc
  obtain ⟨f, whole, _, _⟩ := concatenate order ord cut.dis.symm (by
    intro b hb _ a ha first
    have ax : a ∈ X := mem_filter.mpr ⟨ha, by omega⟩
    have ne : b ≠ a := fun eq => disjoint_left.mp cut.dis ha (eq ▸ hb)
    exact all b (mem_union_right _ hb) a (mem_union_left _ ax) ne)
  rw [union_comm, cut.cover] at whole
  exact nt ⟨f, whole⟩

end GPInterval.Rank.Pair.Top
