# Lean formalization of the counterexamples to Cameron's Problem 20

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3705) with Claude Opus 5.6.

The [Lean source](../../lean/Conjectures/InverseCliques.lean) proves both parts of the theorem in the [written proof](PROOF.md), and the additional statement there about products. It uses no `sorry`, no custom axioms and no unproved hypotheses. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. All names below are in the namespace `InverseCliques`.

## The question

`CameronProblem20` states the affirmative answer. It quantifies over every finite set of points, every permutation group $`G`$ that is primitive in Mathlib's sense (`MulAction.IsPreprimitive`), every regular subgroup $`H`$ of $`G`$, every $`G`$-invariant simple graph $`\Gamma`$ that is not complete or null, every base point $`o`$, and all subsets $`A`$ and $`B`$ of $`H`$ such that $`A`$ is a clique, $`B`$ is an independent set and $`|A|\cdot|B|=|H|`$. The conclusion is that $`A^{-1}`$ is a clique. An element $`h`$ of $`H`$ is identified with the point to which it takes $`o`$, and `points o A` is the set of points of $`A`$.

**Lean excerpt**

```lean
theorem cameron_problem_20_false : ¬ CameronProblem20
```

The structure `IsCounterexample G H Γ o A B` collects all these hypotheses and the statement that $`A^{-1}`$ is not a clique.

## The two families

**Lean excerpt**

```lean
theorem grid_counterexample (n : ℕ) (hn : Even n) (h4 : 4 ≤ n) :
    ∃ (H : Subgroup (Perm (ZMod n × ZMod n))) (A B : Set H),
      IsCounterexample (gridGroup (ZMod n)) H (gridGraph (ZMod n)) 0 A B ∧
      points 0 A = {p | p.1 = 0} ∧ points 0 B = {p | p.1 = p.2}

theorem matrix_counterexample {F : Type u} [Field F] {k : ℕ} (hk : 2 ≤ k)
    (hF : Nat.card F = 2 ^ k) :
    IsBasic (matrixGroup F) ∧ ∃ (H : Subgroup (Perm (M2 F))) (A B : Set H),
      IsCounterexample (matrixGroup F) H (matrixGraph F) 0 A B ∧
      points 0 A = {X | X 1 = 0}
```

- `gridGroup α` is the group $`S_n\wr S_2`$ in its product action: a permutation of each coordinate, possibly after the exchange of the two coordinates. In `gridGraph α` two distinct cells are adjacent when they agree in one coordinate.
- `matrixGroup F` consists of the maps $`X\mapsto PXQ+C`$ and $`X\mapsto PX^{\mathsf T}Q+C`$ with $`P`$ and $`Q`$ invertible. In `matrixGraph F` two matrices are adjacent when their difference has rank 1 (`Matrix.rank`). The theorem holds for every field with $`2^k\ge4`$ elements.
- `IsBasic G` means that $`G`$ is primitive and preserves no Cartesian structure. A Cartesian structure is a bijection from the points to the functions from $`m\ge2`$ coordinates to a set $`K`$ with at least two elements. The group preserves it when each of its elements permutes the coordinates and applies a permutation of $`K`$ in each coordinate. The grid group does preserve such a structure (`gridGroup_preservesCartesianStructure`).

## Further statements

- `Twist.group_regular` and `Twist.perm_inv_apply_zero` are Lemma 1, and `Twist.inv_not_clique` is Lemma 2. The map $`\chi`$ need not be surjective in them.
- `grid_four_inverse` lists the four cells of $`A^{-1}`$ for $`n=4`$.
- `grid_products_counterexample` uses the second independent set $`B'`$ in the grid, for every even $`n\ge4`$. All conditions of a counterexample hold for $`A`$ and $`B'`$. Moreover, two different pairs in $`A\times B'`$ have the same product, and some element of $`H`$ is not such a product. Lean composes permutations from right to left, so the written product $`ab`$ is `b * a` in the source. The set $`A^{-1}`$ does not depend on this convention.
- `translations_regular_comm`, `translations_le_gridGroup` and `translations_le_matrixGroup` show that both groups contain the abelian regular group of translations.
- `adj_iff_cayley` shows that adjacency of the points of $`h`$ and $`k`$ depends only on $`h^{-1}k`$ in Lean's order of composition.
- `inv_isClique_of_other_multiplications` is the positive statement recorded with Problem 20: if $`G`$ also contains the multiplications by $`H`$ on the other side, the inverse of a clique is a clique. So $`H`$ is not abelian in any counterexample (`IsCounterexample.not_comm`).

## Differences from the written proof

- The written proof cites a book for the primitivity of $`S_n\wr S_2`$. The source proves it directly from the definition of a block (`gridGroup_primitive`).
- The written proof cites a criterion for affine primitive groups to be basic, in terms of direct sum decompositions. The source does not use or prove this criterion. It applies the same counting argument directly to a Cartesian structure: the points at distance one from $`0`$ are at most $`2(q^2-1)`$ in number, and they would contain all matrices of rank 1 or all invertible matrices (`matrixGroup_not_cartesian`).
- The independent set of $`q^2`$ matrices is given explicitly, with entries $`x`$, $`ty`$ in the first row and $`y`$, $`x+y`$ in the second row. Here $`t`$ is an element of $`\mathbb F_q`$ that is not of the form $`z^2+z`$.

## Not covered

The remarks on synchronizing and separating groups are not formalized. The written proof cites them from the literature, and they are not part of the theorem. The question of Bray, Cai, Cameron, Spiga and Zhang is not answered here or in the written proof.
