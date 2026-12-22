# Lean verification of the graphical dist counterexamples

Lean proves both theorems of the [written proof](proof.md): the infinite family with arbitrarily many nonreal zeros, and the explicit graph on 71 vertices. No step is assumed. [Main module](../../lean/Conjectures/GraphicalDistFamily.lean).

## Main theorems

`GraphicalDistFamily.arbitrarily_many_roots` states that for every even $`r\ge2`$ there are an $`n`$ and a connected chordal graph of width two on the vertices $`0,\ldots,n-1`$, in this order, whose graphical dist polynomial has at least $`r`$ distinct nonreal complex zeros.

**Lean excerpt**

```lean
theorem arbitrarily_many_roots (r : ℕ) (hr : 2 ≤ r) (he : Even r) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.Connected ∧ ChordalWidthTwo G ∧
      ∃ z : Fin r → ℂ, Function.Injective z ∧
        ∀ i, (distPolynomial G).eval (z i)=0 ∧ (z i).im ≠ 0
```

`GraphicalDistFamily.explicit_witness` states that the graphical dist polynomial of the 71-vertex graph has a nonreal zero.

**Lean excerpt**

```lean
theorem explicit_witness :
    ∃ z : ℂ, (distPolynomial witness).eval z=0 ∧ z.im ≠ 0
```

`GraphicalDistFamily.witness_counts` gives more for the same graph. It has exactly $`2\cdot3^{42}\cdot10!\cdot11^{18}`$ acyclic orientations. Its polynomial, taken with real coefficients, has exactly ten distinct real zeros and exactly two nonreal zeros counted with multiplicity.

## What the definitions model

- `Oriented G E` says that the Boolean relation `E` directs every edge of `G` in exactly one way and has no other arcs. `Acyclic E` says that there is no closed directed walk of positive length.
- `earlyIndegree E v` counts the arcs into `v` from smaller vertices, and `distinctPositive E` counts the distinct positive values of this function.
- `distPolynomial G` is the sum of $`t^K`$ over all acyclic orientations, where $`K`$ is `distinctPositive`. It is not divided by the number of orientations.
- `ChordalWidthTwo G` asks for an elimination order in which every vertex has at most two later neighbors and these are adjacent, and for a triangle in `G`. This is the elimination-order form of being chordal of treewidth two. The equivalences with the absence of long induced cycles and with tree decompositions are not formalized.

[Definitions, acyclicity by ranks, and gluing at a common first vertex](../../lean/Conjectures/GraphicalDistFamily/Basic.lean).

## The infinite family

The [core](../../lean/Conjectures/GraphicalDistFamily/Core.lean) consists of the edge $`uv`$, the hubs $`h_i`$, and the degree-two vertices at each edge $`uh_i`$. Lean gives a bijection between its acyclic orientations and independent choices: the direction of $`uv`$, and one of three placements for each hub and each degree-two vertex. An explicit rank shows that every choice is acyclic. The [stars](../../lean/Conjectures/GraphicalDistFamily/Star.lean) are treated in the same way, and this module also proves that the glued graph is connected and has the elimination order.

The [limit argument](../../lean/Conjectures/GraphicalDistFamily/Asymptotics.lean) takes $`m=3q`$, so the threshold $`(2r+1)q`$ is an integer. For fixed $`r`$ a second-moment bound shows that the number of distinct hub values above the threshold has, as $`q\to\infty`$, the limiting polynomial

```math
\frac{(1+2t)^r+(2+t)^r}{2\,3^r}.
```

Then $`q`$ is fixed and the number of stars tends to infinity, so that all values up to the threshold occur with probability tending to one. Lean works with these polynomials directly and does not pass to reciprocal polynomials. A [root lemma](../../lean/Conjectures/GraphicalDistFamily/Limit.lean), based on Mathlib's continuity of roots, carries $`r`$ distinct nonreal zeros through both limits. For every positive even $`r`$ the numerator of the limiting polynomial has exactly $`r`$ distinct zeros, all nonreal. [All-order root theorem](../../lean/Conjectures/GraphicalDistMixture.lean).

## The 71-vertex graph

The graph is a core with two hubs and twenty degree-two vertices at each, glued at vertex 0 to a [clique part](../../lean/Conjectures/GraphicalDistFamily/Clique.lean) of 28 vertices. In the clique part an acyclic orientation is determined by its early indegrees, which take every value from zero to the number of earlier neighbors. This gives the number of orientations with positive values in a set $`S\subseteq\{1,\ldots,10\}`$ as

```math
(1+|S|)^{18}\prod_{j=1}^9(1+|S\cap\{1,\ldots,j\}|).
```

Lean combines this with the [core counts](../../lean/Conjectures/GraphicalDistFamily/Count.lean) by a sum over the 1024 sets $`S`$, evaluated by the kernel. The [result](../../lean/Conjectures/GraphicalDistFamily/Witness.lean) `dist_witness` is the full identity between the orientation sum and the computed polynomial of degree twelve. The coefficients agree with the two independent scripts. [Subset-inversion count](check.py) · [Independent support-union count](check_unions.py).

Lean checks the zeros of the computed polynomial exactly. The Laguerre inequality fails at $`-4/3`$ for the polynomial itself, and there are ten sign changes on disjoint rational intervals. The written proof uses the reciprocal polynomial at $`-7/10`$ instead, and that numerical value is not part of the Lean proof. [Polynomial and exact root certificates](../../lean/Conjectures/GraphicalDistPolynomial.lean).

An earlier module defines the same graph by lists of earlier neighbors, verifies its 310 edges, and defines the polynomial with sets of arcs and real coefficients. `witness_eq` and `distPolynomial_eq_map` prove that the two versions agree. The [conditional theorem](../../lean/Conjectures/GraphicalDistTheorems.lean) of that earlier work assumes the coefficient identity. `dist_witnessGraph` proves this identity, and `witness_counts` is the resulting statement without hypothesis. [Ordered graph and orientation sum](../../lean/Conjectures/GraphicalDistGraph.lean) · [Triangle insertion and finite product identities](../../lean/Conjectures/GraphicalDistInsertions.lean).

The connectedness and chordality of the 71-vertex graph are stated in the written proof and are not proved in Lean. They are not needed for the counterexample, because the conjecture concerns all ordered graphs.

## Verification

`arbitrarily_many_roots`, `explicit_witness` and `witness_counts` depend only on propositional extensionality, classical choice and quotient soundness.

For the earlier modules on the limiting polynomial, the computed polynomial, the ordered graph and the triangle insertions, two independent runs strictly compiled 10 modules and audited 138 declarations, including 111 theorems, 5 private declarations and 52 named endpoints. Both runs replayed the stock Lean kernel and found only the same three axioms. That receipt does not cover the modules of the family and of the orientation count. [Exact verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/alexandersson-graphical-dist/verification/lean-receipt.json) · [Independent review of the written proof](review.md).

If you use this verification, please credit OpenAI Codex and Cinna Davis for the construction and Per Alexandersson for the original conjecture. Cite the author’s site and the specific proof or check you used. [Cinna Davis](https://itsdavis.com/) · [Result record](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/alexandersson-graphical-dist) · [Original question](https://github.com/PerAlexandersson/RealRooted/issues/2641).
