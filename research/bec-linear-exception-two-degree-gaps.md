# A linear exceptional-set exact BEC theorem with two degree gaps

**Scope:** Exact-product BEC packing for target graphs with two internal degree gaps and a small positive fraction of exceptional vertices. No discrepancy, target neighborhood, or block-partition hypothesis is needed. The proof uses the [robust asymptotic list-packing theorem](bec-asymptotic-list-packing-robustness.md). Direct written self-audit; no independent mathematical review, formal verification, priority claim, or unrestricted resolution.

## Statement

Fix constants 0<δ,η<1. There exist constants σ,ξ>0 depending on them with the following property. Let H,F have order n, degree caps a≤b with a/log n tending to infinity and (a+1)(b+1)≤n+1. Suppose F has a set E with |E|≤ξn such that, writing C for its complement,

1. Δ(F[E])≤(1−δ)b;
2. Δ(F[C])≤(1−η)b;
3. each core vertex has at most σb neighbors in E.

Then H and F pack for large n. Vertices of E are not required to have degree slack in the **full** target, so the original caps can attain exact equality. The assumption permits |E| of linear order, with no exceptional coloring or cut hypothesis.

## Proof

Take the forbidden-board constant of the list theorem at product slack η/2. Choose σ well below this constant, and choose ξ≤min(η/4,δ/4) and small enough that 2(e−1)ξ/δ≤σ/4. Prepack E in any order by uniformly choosing legal unused source labels. At each step, previously used labels remove at most ξn candidates. The already booked target neighbors forbid at most a(1−δ)b≤(1−δ)n further source labels. Thus every sampling pool has at least δn/2 labels, and all bookings are legal.

For any source row x, let X count its source neighbors used in the prepack. Conditional on the entire earlier history, each step hits a neighbor with probability at most 2a/(δn). Iterating the conditional moment at exponent 1 gives E exp(X)≤exp(2(e−1)ξa/δ), hence Pr[X>σa]≤exp(−3σa/4). Since a≫log n, all source rows simultaneously satisfy X≤σa in some legal prepack. Their static forbidden counts are then at most σab because each chosen neighbor contributes at most b. Every core column also has at most σab static forbidden entries by condition 3.

The residual order N satisfies N≥(1−ξ)n. Its degree-cap product using a and ⌊(1−η)b⌋ is at most (1−η)n≤(1−η/2)N. Both caps exceed the degree threshold of the list theorem for large n. The forbidden-board maximum degree is at most σab≤σn, small enough relative to N by the choice of σ. Apply robust asymptotic list packing in the residual and extend by the prepack. This uses no degree-centered upper-cut property: the supplied target partition creates the fixed residual slack.

## A linear equality family not satisfying the earlier cut hypothesis

Take even a=b, n=b²+2b, and choose small fixed δ,η,σ,ξ as above with η<1/4. Let E be the union of as many cliques of order ⌊(1−δ)b⌋+1 as fit in ξn. This has order (ξ+o(1))n, not a vanishing fraction. Attach each exceptional vertex to the core with its full degree deficit up to b, distributing attachments in consecutive cyclic positions around the core and carrying the starting position forward between vertices. No individual demand repeats a neighbor; the maximum incoming attachment degree is at most the ceiling of the total demand divided by |C|. By shrinking ξ further this is below σb for large n. Use disjoint clique components of size at most ⌊(1−2η)b⌋+1 on C, filling as many full components as possible. Then the core internal cap is at most (1−η)b and the full cap is at most b, reducing σ further below η if necessary.

Every exceptional vertex has full degree b and the source can be b-regular, so (b+1)²=n+1 exactly. On a macroscopic cut W=T obtained by taking roughly half of the full bulk clique components, the internal oriented count is asymptotic to (1−2η)b|W|. The degree-centered term is at most (|W|/n)((1−2η)+σ)b|W|. Their difference is a positive multiple of bn for fixed small σ. Thus even the [macroscopic upper-cut assumption](bec-macroscopic-degree-gap-transfer.md) fails, while this theorem packs every source of cap b.

**Audit and attribution.** The moment bound uses conditional uniform sampling, not independence between bookings. Degree slack is used twice in different ways: the E-gap guarantees large legal greedy pools, and the C-gap guarantees list-packing slack after removing a linear fraction. The unrestricted exact case affords neither gap in general. The completion adapts [Kim–Liu](https://arxiv.org/html/2612.10346v1) through the stated list result; no priority claim is made.
