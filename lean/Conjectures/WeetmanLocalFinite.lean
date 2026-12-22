import Conjectures.WeetmanLocalFinite.MuGeTwo
import Conjectures.WeetmanLocalFinite.Radial

/-!
# Weetman's finiteness problem for locally strongly regular graphs

Let `G` be a connected simple graph, on a vertex type of any size. Suppose that at every vertex the
graph induced on the neighbours is a finite connected strongly regular graph, not complete, with
parameters `(v, k, l, m)` that do not depend on the vertex. Weetman's question is
whether `G` must be finite.

* `finite_of_mu_eq_one`: `G` is finite when `m = 1`, for every `l`.
* `finite_of_mu_ge_two_of_lambda_small`: `G` is finite when `m ≥ 2` and `l ≤ m` or `l² ≤ k`.
* `finite_of_mu_ge_two_of_eigenvalues`: `G` is finite when the links have nonprincipal eigenvalues
  `p ≥ 0` and `-q` with `q > 2` and `q² ≤ m (q - 2)`.

The last two are partial results for `m ≥ 2`; the general case `m ≥ 2` is not proved here.

## Outline

For `m = 1` the submodule `Growth` bounds the size of the spheres about a vertex. When `l = 0` this
bound alone gives finiteness. When `l > 0` it contradicts a spectral bound for infinite graphs: the
submodules `Link` and `Operator` bound the adjacency operator on square-summable functions, `Radial`
compares the two bounds on the functions `s ^ (-dist o x)`, and `Numeric` checks the resulting
inequality.

For `m ≥ 2` the submodules `Curvature`, `CurvatureNumeric` and `MuGeTwo` prove a curvature lower
bound, and `Diameter` shows that a positive lower bound makes `G` finite.
-/

open Finset

namespace WeetmanLocalFinite

variable {V : Type*}

/-- At every vertex `x` the graph induced on the neighbours of `x` is connected, not complete,
finite and strongly regular with parameters `(v, k, l, m)`. By `isLocallySRG_iff` the choice of the
instances does not matter. -/
def IsLocallySRG (G : SimpleGraph V) (v k l m : ℕ) : Prop :=
  ∀ x, (G.induce (G.neighborSet x)).Connected ∧ G.induce (G.neighborSet x) ≠ ⊤ ∧
    ∃ (_ : Fintype (G.neighborSet x)) (_ : DecidableRel (G.induce (G.neighborSet x)).Adj),
      (G.induce (G.neighborSet x)).IsSRGWith v k l m

/-- `IsLocallySRG` does not depend on the `Fintype` and `DecidableRel` instances. -/
theorem isLocallySRG_iff (G : SimpleGraph V) (v k l m : ℕ) :
    IsLocallySRG G v k l m ↔
      ∀ x, (G.induce (G.neighborSet x)).Connected ∧ G.induce (G.neighborSet x) ≠ ⊤ ∧
        Finite (G.neighborSet x) ∧
        ∀ (_ : Fintype (G.neighborSet x)) (_ : DecidableRel (G.induce (G.neighborSet x)).Adj),
          (G.induce (G.neighborSet x)).IsSRGWith v k l m := by
  refine forall_congr' fun x => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨i, j, h⟩
    refine ⟨Finite.of_fintype _, fun i' j' => ?_⟩
    obtain rfl := Subsingleton.elim i i'
    obtain rfl := Subsingleton.elim j j'
    exact h
  · rintro ⟨h1, h2⟩
    classical
    exact ⟨Fintype.ofFinite _, inferInstance, h2 _ _⟩

/-- **The case `m = 1`.** A connected graph whose links are connected, not complete and strongly
regular with parameters `(v, k, l, 1)` is finite. There is no condition on `l`. -/
theorem finite_of_mu_eq_one {G : SimpleGraph V} {v k l : ℕ} (hc : G.Connected)
    (h : IsLocallySRG G v k l 1) : Finite V := by
  classical
  rw [isLocallySRG_iff] at h
  have : ∀ x, Finite (G.neighborSet x) := fun x => (h x).2.2.1
  let _ : G.LocallyFinite := fun x => Fintype.ofFinite _
  have hS := fun x => (h x).2.2.2 inferInstance inferInstance
  exact finite_of_link (q := l + 1) (by omega) hc (fun x => (hS x).card) (fun x => (h x).2.1)
    fun x => Link.of_isSRGWith (hS x)

/-- The parameters of the links, read off in `G`. -/
theorem IsLocallySRG.localSRG [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] [Nonempty V]
    {v k l m : ℕ} (h : IsLocallySRG G v k l m) :
    LocalSRG G v k l m ∧ 0 < v ∧ 0 < k ∧ (m : ℝ) * (v - 1 - k) = k * (k - 1 - l) := by
  classical
  rw [isLocallySRG_iff] at h
  have hS := fun x => (h x).2.2.2 inferInstance inferInstance
  have hcard : ∀ x, #(G.neighborFinset x) = v := fun x => by
    rw [SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree,
      (hS x).card]
  have hedge : ∀ x y, G.Adj x y → #(G.neighborFinset x ∩ G.neighborFinset y) = k := by
    intro x y hxy
    rw [← (hS x).regular ⟨y, hxy⟩, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
    rw [card_link x fun z => G.Adj y z]
    congr 1; ext z; simp
  have hcommon : ∀ x y z, (hy : G.Adj x y) → (hz : G.Adj x z) →
      Fintype.card ((G.induce (G.neighborSet x)).commonNeighbors ⟨y, hy⟩ ⟨z, hz⟩)
        = #(G.neighborFinset x ∩ G.neighborFinset y ∩ G.neighborFinset z) := by
    intro x y z hy hz
    rw [Fintype.card_subtype]
    simp only [SimpleGraph.mem_commonNeighbors, SimpleGraph.comap_adj,
      Function.Embedding.subtype_apply]
    rw [card_link x fun w => G.Adj y w ∧ G.Adj z w]
    congr 1; ext w; simp
  have hL : LocalSRG G v k l m :=
    { deg := hcard
      edge := hedge
      tri := fun x y z hy hz hyz => by
        rw [← hcommon x y z hy hz]; exact (hS x).of_adj ⟨y, hy⟩ ⟨z, hz⟩ hyz
      non := fun x y z hy hz hne hyz => by
        rw [← hcommon x y z hy hz]
        have hne' : (⟨y, hy⟩ : G.neighborSet x) ≠ ⟨z, hz⟩ :=
          fun e => hne (congrArg Subtype.val e)
        exact (hS x).of_not_adj hne' hyz }
  obtain ⟨o⟩ := ‹Nonempty V›
  obtain ⟨y⟩ := (h o).1.nonempty
  have hv : 0 < v := by
    rw [← hcard o]; exact card_pos.2 ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).2 y.2⟩
  -- a link has an edge, since it is connected and not complete
  obtain ⟨a, b, hab⟩ : ∃ a b, (G.induce (G.neighborSet o)).Adj a b := by
    by_contra hcon
    push Not at hcon
    have hsub : Subsingleton (G.neighborSet o) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := (h o).1.preconnected a b
      cases w with
      | nil => rfl
      | cons e _ => exact absurd e (hcon _ _)
    exact (h o).2.1 (by ext a b; simp [Subsingleton.elim a b])
  have hk : 0 < k := by
    rw [← (hS o).regular a]; exact (SimpleGraph.degree_pos_iff_exists_adj _ a).2 ⟨b, hab⟩
  have hlk : l < k := by
    rw [← (hS o).of_adj a b hab, ← (hS o).regular a]
    exact hab.card_commonNeighbors_lt_degree
  have hkv : k < v := by
    rw [← (hS o).regular a, ← (hS o).card]; exact SimpleGraph.degree_lt_card_verts a
  refine ⟨hL, hv, hk, ?_⟩
  have h1 := SimpleGraph.IsSRGWith.param_eq _ (hS o) hv
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hlk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkv
  rw [show l + c + 1 - l - 1 = c by omega, show l + c + 1 + d + 1 - (l + c + 1) - 1 = d by omega]
    at h1
  have h2 : ((l + c + 1 : ℕ) : ℝ) * c = d * m := by exact_mod_cast h1
  push_cast at h2 ⊢
  linear_combination -h2

/-- **Part of the case `m ≥ 2`.** A connected graph whose links are connected, not complete and
strongly regular with parameters `(v, k, l, m)` is finite if `m ≥ 2` and `l ≤ m` or `l² ≤ k`. -/
theorem finite_of_mu_ge_two_of_lambda_small {G : SimpleGraph V} {v k l m : ℕ} (hc : G.Connected)
    (h : IsLocallySRG G v k l m) (hm : 2 ≤ m) (hl : l ≤ m ∨ l ^ 2 ≤ k) : Finite V := by
  classical
  have : ∀ x, Finite (G.neighborSet x) := fun x => (((isLocallySRG_iff G v k l m).1 h) x).2.2.1
  let _ : G.LocallyFinite := fun x => Fintype.ofFinite _
  have := hc.nonempty
  obtain ⟨hL, hv, hk, hpar⟩ := h.localSRG
  exact hL.finite_of_l_small hv hk hpar hc hm hl

/-- **Part of the case `m ≥ 2`.** Let `p ≥ 0` and `-q` be the nonprincipal eigenvalues of the links,
that is `p q = k - m` and `p - q = l - m`. The graph is finite if `q > 2` and `q² ≤ m (q - 2)`.
The last condition forces `m ≥ q + 2`. -/
theorem finite_of_mu_ge_two_of_eigenvalues {G : SimpleGraph V} {v k l m : ℕ} (hc : G.Connected)
    (h : IsLocallySRG G v k l m) {p q : ℝ} (hp : 0 ≤ p) (hpq : p * q = k - m)
    (hsub : p - q = l - m) (hq : 2 < q) (hqm : q ^ 2 ≤ m * (q - 2)) : Finite V := by
  classical
  have : ∀ x, Finite (G.neighborSet x) := fun x => (((isLocallySRG_iff G v k l m).1 h) x).2.2.1
  let _ : G.LocallyFinite := fun x => Fintype.ofFinite _
  have := hc.nonempty
  obtain ⟨hL, hv, -, hpar⟩ := h.localSRG
  exact hL.finite_of_eigenvalues hv hpar hc hp hq hpq hsub hqm

end WeetmanLocalFinite
