# Lean formalization of the deficient-vertex triangle theorem

The module formalizes the headline theorem of [the proof](PROOF.md), its support statements and its extension beyond out-regular graphs. Every one of these depends on Seymour's second-neighbourhood theorem, which enters as the explicit hypothesis `SecondNeighbourhoodTheorem`. That theorem was proved in a 2026 preprint and is not formalized here. Nothing else is assumed. The derivation of the simultaneous weighted form from the ordinary theorem is proved in Lean.

[Lean source](../../lean/Conjectures/CaccettaHaggkvistPartial.lean)

## Definitions

An oriented graph is a Mathlib `Digraph V` on a `Fintype` with `IsOriented G`: no loops and no pair of opposite arcs. `outNbrs`, `inNbrs`, `outdeg` and `indeg` are the usual neighbourhoods and degrees. `secondOutNbrs G v` and `secondInNbrs G v` hold the vertices at directed distance exactly $2$ from and to $v$. `HasDirectedTriangle G` asserts arcs $a\to b\to c\to a$. `InducedAcyclic G F` says that the induced digraph on $F$ has no closed directed walk of positive length, stated as irreflexivity of the transitive closure of the arc relation restricted to $F$.

`SecondNeighbourhoodTheorem.{u}` states that every nonempty finite oriented graph in universe `u` has a vertex $v$ with $\lvert N^{+}(v)\rvert \le \lvert N^{++}(v)\rvert$. `IsReverseSNWitness G p` says that $p$ is a probability vector with $p(N^{-}(x)) \le p(N^{--}(x))$ for every vertex $x$.

## Main theorems

- `caccetta_haggkvist_deficient_acyclic`. This is the headline theorem. Let $G$ be an oriented graph on $3r$ vertices, $r\ge 1$, in which every outdegree is $r$ and every indegree is at least $r-1$. If the vertices of indegree exactly $r-1$ induce an acyclic digraph, then $G$ has a directed triangle.
- `caccetta_haggkvist_minOutdeg_extension`. Let $G$ be a nonempty oriented graph with positive minimum outdegree and $`2\,d^{+}(v)+d^{-}(v)\ge n-1`$ at every vertex. Let $F$ be the set of vertices attaining equality. Suppose $G[F]$ is acyclic and, on every arc inside $F$, the tail has outdegree at most that of the head. Then $G$ has a directed triangle.
- `reverseWeighted_of_SNC`. The ordinary theorem implies a weighted witness for every nonempty finite oriented graph. The Lean proof applies strict Hahn–Banach separation to the image of the probability simplex and the nonnegative orthant in $\mathbb{R}^V$. It rounds the separating functional to positive integer multiplicities and applies the ordinary theorem to the resulting blow-up.

**Lean excerpt**

```lean
theorem caccetta_haggkvist_deficient_acyclic (hSNC : SecondNeighbourhoodTheorem.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hG : IsOriented G) (r : ℕ) (hr : 0 < r) (hcard : Fintype.card V = 3 * r)
    (hout : ∀ v, outdeg G v = r) (hin : ∀ v, r - 1 ≤ indeg G v)
    (hacyc : InducedAcyclic G {v | indeg G v = r - 1}) : HasDirectedTriangle G
```

## Support statements

These assume a triangle-free oriented graph on $3r$ vertices with outdegree $r$, indegree at least $r-1$ and a weighted witness $p$.

- `support_deficient`: every vertex with $p(y)>0$ has indegree exactly $r-1$.
- `support_no_source`: every vertex has an in-neighbour of positive weight. In particular the support induces a digraph with positive minimum indegree.
- `not_dominates_support`: no vertex $u$ has the whole support inside its closed out-neighbourhood.

The witness forms `triangle_of_reverseWeighted` and `triangle_of_reverseWeighted_minOutdeg` assume a weighted witness for the given graph in place of `SecondNeighbourhoodTheorem`.

## Coverage

The theorem and extension of [the proof](PROOF.md) are covered. They are conditional only on the second-neighbourhood theorem. The supplements are not formalized: [cycle cores](CYCLE-CORES.md), [abelian cyclic layers](ABELIAN-CYCLIC-LAYERS.md), [nonabelian layers](NONABELIAN-LAYERS-AND-EQUALITY.md), the [in-neighbourhood criterion](deficient-in-neighborhoods.md) and the [cyclic descent](cyclic-support-descent.md).

The `#print axioms` output for the main theorems lists only `propext`, `Classical.choice` and `Quot.sound`. `lake build Conjectures.CaccettaHaggkvistPartial` succeeds under the default lakefile settings.
