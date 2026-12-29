import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Ring.Parity

/-!
# Expanded trees with shared minimum-degree neighbours: definitions

The definitions of `integrations/prove2me/Definitions/Def_Prove2MeSharedNeighbourTrees.lean`,
restated here with narrow imports.
-/

namespace HouWangSharedNeighbors

open scoped Classical

/-- A family of subsets of `{0, …, n-1}`. -/
abbrev Family (n : ℕ) := Finset (Finset (Fin n))

/-- `y` lies outside `A` and has at least two neighbours in `A` of degree `k`. -/
def Shared {m : ℕ} (T : SimpleGraph (Fin m)) [DecidableRel T.Adj]
    (A : Finset (Fin m)) (k : ℕ) (y : Fin m) : Prop :=
  y ∉ A ∧ 2 ≤ (A.filter fun x => T.Adj x y ∧ T.degree x = k).card

/-- The edges of `T`, each written once as an increasing pair. -/
abbrev Edge {m : ℕ} (T : SimpleGraph (Fin m)) :=
  {e : Fin m × Fin m // e.1 < e.2 ∧ T.Adj e.1 e.2}

/-- `F` is `r`-uniform and contains no copy of the expansion `T^(r)`: here `f` places the vertices
of `T` and `g` places the `r - 2` private vertices of every edge. -/
def Free {n m : ℕ} (T : SimpleGraph (Fin m)) (r : ℕ) (F : Family n) : Prop :=
  (∀ X ∈ F, X.card = r) ∧
  ¬ ∃ (f : Fin m ↪ Fin n) (g : Edge T × Fin (r - 2) ↪ Fin n),
    Disjoint (Set.range f) (Set.range g) ∧
    ∀ e : Edge T, insert (f e.val.1) (insert (f e.val.2)
      (Finset.univ.image fun i => g (e, i))) ∈ F

/-- Adjacency in the two core graphs. If `second` is true this is `2 K_k` on `0, …, 2k-1`.
Otherwise it is the graph `H₁` on `0, …, 2k-2`: with `d = k - 1` and `l = d / 2`, start with
`K_{d,d}`, delete the matching `i — d + i` for `i < l`, and join its endpoints to the vertex `2d`. -/
def Core (k : ℕ) (second : Bool) (i j : ℕ) : Prop :=
  let d := k - 1
  let l := d / 2
  i ≠ j ∧
  if second then (i < k ↔ j < k) else
    (i < d ∧ d ≤ j ∧ j < 2 * d ∧ ¬ (i < l ∧ j = d + i)) ∨
    (j < d ∧ d ≤ i ∧ i < 2 * d ∧ ¬ (j < l ∧ i = d + j)) ∨
    (i = 2 * d ∧ (j < l ∨ (d ≤ j ∧ j < d + l))) ∨
    (j = 2 * d ∧ (i < l ∨ (d ≤ i ∧ i < d + l)))

/-- `F` is a copy of Family 1 (`second = false`) or Family 2 (`second = true`). The map `u`
places the core graph off `W`, and `J` is the graph of permitted pairs inside `W`. -/
def Construction {n : ℕ} (r q k b : ℕ) (second : Bool) (F : Family n) : Prop :=
  let h := if second then 2 * k else 2 * k - 1
  ∃ (W : Finset (Fin n)) (u : Fin h ↪ Fin n) (J : Family n),
    W.card = q ∧ Disjoint W (Finset.univ.image u) ∧
    (second = true →
      (∀ P ∈ J, P ⊆ W ∧ P.card = 2) ∧ J.card = q * (b - 1) / 2 ∧
      ∀ x ∈ W, (J.filter fun P => x ∈ P).card ≤ b - 1) ∧
    ∀ X : Finset (Fin n), X ∈ F ↔ X.card = r ∧
      if Disjoint X W then
        (∃ i, u i ∈ X) ∧ ∀ i, u i ∈ X → ∃ j, u j ∈ X ∧ Core k second i.val j.val
      else ¬ (second = true ∧ (X ∩ W).card = 2 ∧ X ∩ W ∉ J ∧
        Disjoint X (Finset.univ.image u))

end HouWangSharedNeighbors
