# Lean formalization of the classification of vertex-transitive Seymour orientations

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3117) with Claude Sonnet 5.6.

The [Lean module](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/TransitiveSpheres.lean) uses the namespace `TransitiveSpheres`. It formalizes the written [proof](PROOF.md) and proves the sphere inequality that the written proof cites from Hamidoune.

## Model

A digraph is a relation `A : V → V → Prop`; `A x y` is an arc from $`x`$ to $`y`$, and `flip A` is the reverse digraph. In the statements below $`V`$ is finite.

- `IsOrientation A`: no loops and no opposite arcs.
- `IsVertexTransitive A`: for all $`x,y`$ some automorphism (`A ≃r A`) takes $`x`$ to $`y`$.
- `out A x`: the out-neighbors of $`x`$. `secondSphere A x`: the vertices $`z \ne x`$ that are not out-neighbors of $`x`$ but are reached by a path of two arcs.
- `lexProd Q H`: the lexicographic product. `cyclePower n k`: on `ZMod n`, the forward steps $`1,\ldots,k`$. `IsRegularTournament A`: a vertex-transitive regular tournament.
- `IsIterated A`: the smallest class, up to isomorphism, that contains the finite edgeless digraphs, `cyclePower n k` with $`1\le k`$ and $`2k\lt n`$, and the vertex-transitive regular tournaments, and is closed under `lexProd`.

## Classification

**Lean excerpt**

```lean
theorem classification {V : Type u} [Fintype V] (A : V → V → Prop) :
    (IsOrientation A ∧ IsVertexTransitive A ∧
      ∀ x, (secondSphere A x).card ≤ (out A x).card) ↔ IsIterated A
```

So a finite digraph is a vertex-transitive Seymour orientation exactly when it is an iterated product. The converse with equality of the two spheres is `secondSphere_eq_of_iterated`:

**Lean excerpt**

```lean
theorem secondSphere_eq_of_iterated {V : Type u} [Fintype V] {A : V → V → Prop}
    (h : IsIterated A) : IsOrientation A ∧ IsVertexTransitive A ∧
      ∀ x, (secondSphere A x).card = (out A x).card
```

`cayley_classification` is the Cayley case (Conjecture 7.3 of Guo, Kang and Zwaneveld): for a finite group $`G`$ and a set $`S`$ with $`s^{-1}\notin S`$ for every $`s\in S`$, if the Cayley digraph with arcs $`x\to y`$ for $`x^{-1}y\in S`$ satisfies the Seymour inequality, then it is an iterated product.

## Ingredients

- `moser_bound`: in a finite vertex-transitive orientation of outdegree $`d`$, if a set $`B`$ contains $`v`$ and no in-neighbor of $`v`$, then at least $`d`$ vertices outside $`B`$ are out-neighbors of members of $`B`$. This is the finite, oriented case of [Hamidoune's Theorem 5(i)](https://arxiv.org/pdf/0902.1680#page=7); it is proved in the module, not assumed. Digraphs with opposite arcs, infinite digraphs and cofinite sets are not covered.
- `two_ball_bound` and `card_out_le_card_secondSphere`: the closed ball of radius two has at least $`2d+1`$ vertices, so every second sphere is at least as large as the out-neighborhood.
- `fragment_divisibility`: the size of a smallest fragment of either direction, when the minimum boundary is below the degree, divides the order, the minimum boundary and every fragment size. The statement takes that fragment to be a forward one and does not need strong connectivity.

## Intermediate statements

`block_degree` and `blocks_iso` give the degree bound and isomorphism of the induced blocks. `product_decomp` states the splitting into a quotient and a block, `cycle_power_case` identifies the single cycle case as a cycle power, and `tournament_case` treats $`n=2d+1`$.

## Girth application

`girth_equality`: let a finite vertex-transitive orientation of outdegree $`d`$ have no closed directed walk of positive length below $`g\ge4`$, and exactly $`(g-1)d+1`$ vertices. Then every closed ball of radius $`j\le g-2`$ has $`jd+1`$ vertices, both spheres have equal size at every vertex, and the digraph is an iterated product. If moreover $`d\gt0`$ and every isomorphism with a lexicographic product has a one-vertex factor (`IsPrime`), then it is a power of a directed cycle. The Caccetta–Häggkvist conjecture itself is not addressed.

## Example

`example_five_three`: a directed triangle substituted at every vertex of a directed five-cycle has both spheres of size four at every vertex.
