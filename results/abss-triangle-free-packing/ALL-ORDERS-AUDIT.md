# Scope and checks for the all-orders extension

## Source and attribution

The [extension](ALL-ORDERS.md) strengthens this collection's answer to [Allen, Böttcher, Skokan and Sudakov, Section 7, p. 16](https://arxiv.org/pdf/2607.17808v2#page=16). For triangle-free $`F`$ and arbitrary $`H`$ it gives the sufficient condition

```math
 n\ge C Dd/\log(2+\min(D,d))
```

at **every** order, with $`D,d\ge1`$ the respective maximum degrees. The constant is absolute. The [original result](PROOF.md) remains useful with its explicit constant in the range $`n\ge2D^5`$. This is a supplement to [the same entry](https://github.com/1337isnot1337/solved-conjectures/issues/1455). In particular the extension now covers comparable degrees of order $`\sqrt{n\log n}`$ with small constants. It gives neither unrestricted Bollobás–Eldridge–Catlin nor a constant missing fraction for spanning hypercubes.

In the [last question on p. 739](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/95F60E36C02E097BF6C15DB74E6CA903/S0963548318000032a.pdf/div-class-title-packing-graphs-of-bounded-codegree-div.pdf#page=15), [Cames van Batenburg and Kang](https://doi.org/10.1017/S0963548318000032) consider the expression $`D(d+1)/\log D`$. As literally written, this cannot suffice uniformly. On even order take a spanning star and a perfect matching. Their ratio $`D(d+1)/(n\log D)`$ tends to zero but the center has nowhere to go. This elementary obstruction is background. Below we explain why the smaller logarithm is needed even with both degrees growing. The preceding bounded-codegree question is treated [separately](https://github.com/1337isnot1337/solved-conjectures/issues/1791).

The proof uses the [original weighted group argument](PROOF.md), including its [fractional matching lemma](COMPLETION.md), and a [cut argument for rejections](https://github.com/1337isnot1337/solved-conjectures/blob/737d43eb9c868a3e2fd35cab05838f04fb895143/research/packing-bounded-codegree/GROUPS.md). It builds on the balanced assignments and rotations in [Kim and Liu, Part II](https://arxiv.org/abs/2612.10346) and the single-assignment perspective in [the bounded-codegree proof](https://github.com/1337isnot1337/solved-conjectures/blob/737d43eb9c868a3e2fd35cab05838f04fb895143/research/packing-bounded-codegree/BIJECTION.md). The latter draws in turn on [Yi Yu's deletion equalization](https://aixiv.online/abs/2612.00130). The key differences here are the use of **averaged** losses of potential even at a single vertex, the control of column products in aggregate without any codegree restriction, and [completion by a directed walk](ROTATIONS.md) that mixes while avoiding pairs of adjacent rows.

## Why the degree dependence matters

First let $`d`$ grow and take any $`D\ge d`$. Let $`n=\lfloor Dd/(100\log d)\rfloor`$, and let $`F`$ consist of $`K_{D,D}`$ and isolated vertices. Construct $`H`$ by taking $`\lfloor d/2\rfloor`$ independent uniform permutations of the vertices. Join each vertex to its image in each permutation, ignoring loops and repeated edges. Its degree is at most $`d`$. For prescribed disjoint sets of size $`D`$, one permutation sends the first set away from the second with probability at most $`(1-D/n)^D`$, by sampling without replacement. Thus the probability of any packing is at most

```math
 (en/D)^{2D}\exp(-\lfloor d/2\rfloor D^2/n)=o(1).
```

We may take $`D`$ arbitrarily large relative to $`d`$, so $`\log D`$ can be arbitrarily larger than the necessary scale $`\log d`$. Degree bounds in these examples suffice because the expression in the theorem is increasing in each argument.

Conversely let $`D`$ grow and take the random graph on $`v=D^6`$ vertices with edge probability $`D/(2v)`$. With probability tending to one the maximum degree is at most $`D`$ by the binomial tail bound, and the number of triangles is below $`v/2`$ by the first moment. For $`s=\lceil10v\log D/D\rceil`$ the expected number of independent sets of size $`s`$ is at most

```math
 (ev/s)^s \exp(-Ds(s-1)/(4v))=o(1).
```

Remove one vertex per triangle. The remaining graph $`F`$ has order $`n\ge v/2`$ and cannot pack with $`H`$ consisting of a clique of order $`s`$ and isolated vertices. Here $`d=s-1`$ and $`n=\Theta(Dd/\log D)`$. Compare the high-girth construction in the [bounded-codegree argument](https://github.com/1337isnot1337/solved-conjectures/blob/737d43eb9c868a3e2fd35cab05838f04fb895143/research/packing-bounded-codegree/PROOF.md#why-both-scales-occur). These examples show uniform barriers. They do not give the best constants.

## Self-audit on 12 December 2026

- The original proof uses disjoint proposing neighborhoods for an edge and a rejection bound. When swapping the graphs, the only queried products across that edge have adjacent forbidden labels. The two strike events at a shared proposer are then disjoint, which suffices for the upper bound. Splitting directed conflicts by cuts accounts for rejections inside a neighborhood.
- In the single-pair range the trial statistics count the step in which a fixed row or column disappears. Conditional expectation given survival would change both marginals. Only summed indices contribute removal terms. The joint strike correction includes equal columns.
- The hard cutoff may simultaneously erase many entries. It is made on the deterministic rescaled matrix before the random losses are bounded. A negative value of the untruncated potential only helps the lower estimate at the cutoff.
- The proof controls every prefix. The martingale differences have small **total conditional variance**, since even a large possible deletion has small mean. The powers in the variance and error estimates have strict slack.
- A supported perfect matching alone need not give a useful distribution of alternating paths. The reserved positive flow gives a lower bound for the conductance of a directed, doubly stochastic chain. The mixing calculation uses a lazy step, so the short transition estimate is restricted to off-diagonal entries. A conflict endpoint has no diagonal after deletion. A nonconstant closed independent walk yields a cycle through that endpoint, even if there are repeated visits.

[The finite script](check_all_orders.py) uses only Python's standard library. Run `python3 check_all_orders.py` here. For the nine-cycle and three disjoint triangles, in each orientation, it checked 648 edge-product estimates with removals and 729 same-row estimates under an asymmetric doubly stochastic choice law. For two nine-cycles, it enumerated every six-step path of a lazy directed chain from vertex zero. It matched all 21 closed-walk adjacency sums by integer arithmetic and tested six distinct simple rotations, including the three-cycle on $`0,3,6`$. The exponent comparisons passed. The [original checks](AUDIT.md) were rerun, including the triangle control example. These are finite cross-checks of the written proof. The [Lean proof](AUDIT.md#lean-proof) establishes the all-orders theorem using a different completion argument.

## Bounded prior-work screen

I reused the [original venue search](SOURCES.md) and the [12 December packing search](https://github.com/1337isnot1337/solved-conjectures/blob/737d43eb9c868a3e2fd35cab05838f04fb895143/research/packing-bounded-codegree/SOURCES.md). Additional checks on 12 December used the two author groups, arXiv identifiers 2607.17808 and 2612.10346, the journal DOI, variants of Bollobás–Eldridge–Catlin, triangle-free packing, logarithmic product and minimum-degree embedding. I compared both branch catalogues, research packages, prior claims, issues and PRs, and checked online records including Semantic Scholar, OpenCitations, DataCite, Palomar, Hexagon and the related [Erdős 1035 discussion](https://www.erdosproblems.com/forum/thread/1035). Several direct author-page requests failed. Coverage of new and unindexed work is incomplete.

The source theorem for bipartite guests and this repository's earlier triangle-free theorem have size restrictions. The BEC bounds of [Lin–Yang](https://arxiv.org/abs/2612.05794) and [Kim–Liu](https://arxiv.org/abs/2612.10346) have the classical product scale. The announced bounded-chromatic work of Kang and Kim concerns a different hypothesis. No matching public all-orders theorem was located.
