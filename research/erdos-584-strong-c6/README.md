# Internal four-cycles in the Duke–Erdős–Rödl problem

[Issue 1347](https://github.com/1337isnot1337/solved-conjectures/issues/1347) · [Sources and scope](sources.md) · [Erdős 584](https://www.erdosproblems.com/584)

**Candidate negative answer, 11 December 2026.** The [proof](proof.md) gives a power saving against the proposed order for each fixed exponent strictly between zero and one half. This is a written argument under self-review.

Section 3 of [Duke, Erdős and Rödl (1984)](https://users.renyi.hu/~p_erdos/1984-09.pdf) asks whether one can replace $`5\varepsilon`$ by $`3\varepsilon`$ in their Theorem 3. They consider small positive exponents. The witnesses must be in the subgraph.

Specifically, let $`G`$ have $`n`$ vertices and at least $`n^{2-\beta}`$ edges. For all sufficiently small fixed $`\beta>0`$, must there be a subgraph $`H`$ with

```math
e(H)\ge c n^{2-3\beta}
```

in which each pair of distinct edges lies on a cycle of length at most six and each incident pair lies on a four-cycle? The desired constant is absolute. To disprove even the version allowing $`c=c(\beta)>0`$ it would suffice to exhibit arbitrarily small fixed positive exponents admitting a sequence with maximum size $`o(n^{2-3\beta})`$.

## What a counterexample needs

In a bipartite graph delete the isolated vertices. A strong subgraph with at least two edges must have at least two common neighbors for **every** same-side pair, by [Li, Lemma 5.1](https://arxiv.org/abs/2606.06522). A pair with no common neighbor cannot occur on a four- or six-cycle. With just one common neighbor the two edges to it have no four-cycle.

Conversely, when both active sides have size at least two, the two codegree conditions suffice. Incident edges extend to a square. Given disjoint edges $`ab,a'b'`$ with $`a,a'`$ on the left, if both cross edges are present use the square. If precisely one is present, say $`ab'`$, choose another common neighbor $`y`$ of $`a,a'`$ and another common neighbor $`x`$ of $`b,b'`$. Then $`a,b,x,b',a',y,a`$ is a simple six-cycle. With neither cross edge, any common neighbors work in the same cycle. This is the two-witness specialization of the ordinary pair-cover argument in [Gao and Zhao, Lemma 2.1](https://arxiv.org/abs/2610.34307).

Consequently it suffices to study induced rectangles. Adding missing edges between active vertices preserves the two codegree conditions. An ambient pair with at most one witness gives a forbidden pair for an entire side. Even when every ambient pair has many witnesses, two must survive the restriction to the opposite side.

## Route to the proposed answer

A direct diameter bound would still have to control the edge density on the two restricted vertex sets. The [matrix construction](proof.md) addresses these tasks separately. It bounds the size of one side by extracting an affine piece with a forbidden difference. It then controls edges between arbitrary choices of labels by character orthogonality. The final random shifts interpolate the full exponent range.
