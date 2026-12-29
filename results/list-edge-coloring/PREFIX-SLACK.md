# List Edge-Coloring Conjecture: prefix-cut concentration of kernel slack

**Scope:** a quantitative barrier to one fixed kernel orientation, not a list-chromatic-index lower bound. Direct written self-audit only; no independent review, formal verification, or priority claim.

**Complete graphs.** [Amir Jafari, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2608.22895#page=2) proves that $`K_{p-1}`$ and $`K_{2p}`$ have list and online edge-chromatic indices $`p-2`$ and $`2p-1`$, respectively, for every odd prime $`p`$. This illustrates why an obstruction to a particular orientation certificate does not give a lower bound above the ordinary chromatic index.

Use the [incidence-sign refinement](https://github.com/1337isnot1337/solved-conjectures/blob/8db509c8142a080409e876254f18f47f1abc91e2/research/list-edge-coloring-balanced-kernel-barrier.md) on a finite simple k-regular graph G: center the local outgoing ranks of an ordinary kernel-perfect line orientation, keep arcs between opposing signs or neutral incidences, and delete edges with two like strict signs. Include both arcs at a zero–zero edge. Let s be the total positive outdegree excess above k−1 and set c=1 when k is odd, c=2 when k is even.

The same proof gives two simultaneous facts: at most cs edges were deleted, and **every** union S of an initial segment of a topological order of the auxiliary strong components satisfies |δ_G(S)|≤cs. The source-cut accounting uses only that there are no incoming auxiliary arcs to S, not that S is one component. The retained underlying graph of each auxiliary strong component is bipartite.

If a positive graph expansion parameter h satisfies |δ_G(S)|≥h min(|S|,n−|S|) on all cuts and cs/h<n/2, a strong component contains at least n−2cs/h vertices. In fact for the first prefix whose size exceeds cs/h, its own size must be at least n−cs/h, while the preceding size was at most cs/h. In the original graph the induced subgraph on this entire component becomes bipartite by deleting at most cs edges. This provides a form of stability: an expander with little certificate slack has a large almost bipartite induced subgraph.

For the complete graph K_n one obtains the explicit bound

```math
s \ge \frac{n(n-2)}{8c}.
```

If cs≥n²/4 the inequality is immediate. Otherwise let w<n/2 be the smaller root of w(n−w)=cs. Since the cut of a prefix with a vertices in K_n has size a(n−a), every prefix size lies in [0,w] or [n−w,n]. The same first-jump argument gives a strong component of size m≥n−2w. Making its original complete graph bipartite requires deleting at least m(m−1)/2−floor(m²/4) edges, which is at least m²/4−m/2. Hence

```math
cs \ge \frac{m^2}{4}-\frac m2
\ge \frac{(n-2w)^2}{4}-\frac n2
= \frac{n^2}{4}-cs-\frac n2.
```

This proves the bound. For even n the underlying graph is class 1, so for any kernel orientation having outdegree at most n−1, at least n(n−2)/8 of the line vertices must use the extra unit above the exact chromatic-index certificate budget n−2. Such a certificate, if it exists, cannot localize its repairs to a few edges. This does not assert a list-colouring failure or the existence of an orientation using only that one extra unit.

[McDonald](https://arxiv.org/abs/1508.01820) already proves obstructions for orientations obtained from an ordinary edge-colouring and a vertex partition. [Borodin, Kostochka and Woodall](https://doi.org/10.1016/S0012-365X(98)00091-0) characterize kernel-perfect line orientations. The concentration argument concerns arbitrary ordinary orientations and uses total surplus, not a maximum-outdegree bound for a particular Galvin rule. Earlier priority for the exact inequality is unverified.

[Immutable research proof and audit](https://github.com/1337isnot1337/solved-conjectures/blob/73ae23f0feaccd71d7c4b1bce6adfad95fdfece9/research/list-edge-coloring-kernel-slack-prefixes.md), blob `0d56e029466995ebc5622d3112cbc6247552628e`.
