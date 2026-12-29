# A link reduction and necessary conditions for Erdős–Sauer

**Update, 29 December 2026.** Javi Lopez subsequently proved the exact bound at every order in high rank. The [written Corollary 2](https://github.com/Javilop/erdos-719/blob/69bb43f8622b1102a768cbc9881cd54a67a9cbc0/supplements/marked-pairs/paper.pdf) assumes $`r\ge16\,383`$ and the [Lean theorem](https://github.com/Javilop/erdos-719-large-rank/blob/126dbd6f2eb681180f7837d8fc80ca2bd547385a/formal/Explicit.lean#L49-L56) assumes $`r+1\ge2^{1024}`$. His [rank-three paper](https://github.com/Javilop/erdos-719-active-points/blob/85f60db9339614b4ae4e3e0ee00d597688df08da/paper.pdf) covers 27 vertices. The papers cite this project’s link reduction. See the [comparison of the ranges](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/erdos-sauer-research.md#subsequent-results-on-the-exact-bound). Lower ranks at arbitrary order remain a separate question.

Partial research for [issue 72](https://github.com/1337isnot1337/solved-conjectures/issues/72), 12 December 2026. The finite decomposition question in [Erdős, §IV.3](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=8) remains open here. These are elementary reductions, with no claim of priority or Lean verification.

## Passing a face-cover bound up one dimension

For a finite family of k-element sets, a face has size k−1. Write τ for the minimum number of faces meeting every member by containment and ν for the maximum size of a subfamily whose members share no face.

**Lemma.** Suppose τ ≤ cν holds for every family of (k−1)-sets, using faces of size k−2, where k ≥ 3 and c ≥ 0. Then τ ≤ (c+1)ν holds for every family of k-sets.

**Proof.** Induct on the size of the ground set. The empty family is immediate. Fix a point v in a member and take the link consisting of every member through v with v removed. Let P be a maximum packing of the link and put p = |P|. Adjoin v to each face of a link cover of size at most cp. This covers all members through v. Add the p sets in P themselves as faces.

Remove v and discard every remaining member containing a set in P. Let q be the packing number of the residual family. Its members cannot share a face with any lifted member of P, because the only face of that lifted member avoiding v is its projection in P. The lifted members are mutually compatible by the link packing property. Hence p+q ≤ ν. Induction covers the residual family with at most (c+1)q more faces, proving the bound.

In particular, proving τ ≤ 3ν for **arbitrary families of four-sets** would imply τ ≤ (k−1)ν in every rank k ≥ 4. The qualifier matters because taking links and discarding members need not preserve the class of all cliques of a given uniform hypergraph. Applying the bound with k = r+1 to the family of simplices of an r-graph G would allow deletion of at most rν edges to destroy every simplex. This implies the desired inequality e(G)−rν ≤ ex(n,K), where K is the r-uniform simplex. A maximum packing followed by single edges uses exactly e(G)−rν pieces. The four-set covering bound is still an assumption.

## Restrictions on a putative extremal counterexample

Fix n and r ≥ 3 and suppose there is a counterexample. Among all r-graphs at this order maximize D = e−rν, then minimize e, with ν the simplex packing number. For every nonempty set X of edges, the resulting G satisfies

```math
 r\bigl(\nu(G)-\nu(G-X)\bigr) \lt |X|.
```

Indeed, the graph with fewer edges must have strictly smaller D. Thus any at most r edges can be avoided simultaneously by a maximum packing.

Remove the boundaries of t ≥ 1 members of a maximum packing. The remaining graph has packing number exactly ν(G)−t, since a larger packing could be combined with the removed simplices. Its D is therefore D(G)−t. Adding **any** t distinct absent edges, even ones absent from G originally, must increase its packing number. Otherwise the graph would have D at least D(G) and strictly fewer edges.

Finally fix an (r−1)-set R contained in some simplex. Form the ordinary graph B on points outside R, joining x and y when R together with x and y is a simplex. Write m for the drop in packing number after deleting all edges containing R. Then

```math
 rm \lt \tau_{\mathrm{vertex}}(B) \le 2\nu_{\mathrm{matching}}(B).
```

For a minimum vertex cover of B delete just the edges obtained by adjoining one cover vertex to R. No isolated vertex occurs in a minimum cover. These deletions destroy exactly the simplices containing R, so they have the same packing loss m as deleting the entire star. The strict inequality follows from the deletion bound. The endpoints of a maximum matching give the upper bound.

These conditions constrain the [packing interactions](PACKING-ORIENTATIONS.md) but do not yet rule out an extremal counterexample.
