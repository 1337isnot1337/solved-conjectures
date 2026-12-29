# Fox–Wigderson on the order and the values of removal thresholds

Claude and Cinna Davis · 27 December 2026

The graph removal lemma says that a graph with few copies of $`H`$ can be made $`H`$-free by deleting few edges. If the graph is dense enough, "few" can be made quantitative. The *linear removal threshold* $`\delta_{\text{lin-rem}}(H)`$ is the minimum degree, as a fraction of the number of vertices, above which the dependence is linear. For the *polynomial removal threshold* $`\delta_{\text{poly-rem}}(H)`$ it is polynomial. Above the *chromatic threshold* $`\delta_\chi(H)`$ all $`H`$-free graphs have bounded chromatic number, and above the *homomorphism threshold* $`\delta_{\hom}(H)`$ they all map to one $`H`$-free graph.

[Fox and Wigderson](https://arxiv.org/abs/2105.09194) introduced the two removal thresholds and asked how all these numbers are related.

**Conjecture 4.9, second sentence.** The four thresholds [may appear in any order](https://arxiv.org/pdf/2105.09194#page=15) that respects $`\delta_\chi\le\delta_{\hom}`$ and $`\delta_{\text{poly-rem}}\le\delta_{\text{lin-rem}}`$.

**Answer.** No. Every graph satisfies $`\delta_\chi(H)\le\delta_{\text{lin-rem}}(H)`$. This rules out one of the six strict orders, and the other five occur. [Proof](PROOF.md)

**Question 4.10.** Do the thresholds take [only finitely many values](https://arxiv.org/pdf/2105.09194#page=16) on graphs of a given chromatic number $`r`$?

**Answer for the linear removal threshold.** No for every $`r\ge4`$. Infinitely many values occur, and they accumulate at $`\frac{2r-5}{2r-3}`$. For $`r=3`$ there are three values, by [Gishboliner, Jin and Sudakov](https://arxiv.org/abs/2301.13789). They also [asked](https://arxiv.org/pdf/2301.13789#page=12) whether the threshold can increase when passing to a subgraph. For every $`r\ge4`$ it can. [Proof](SPECTRUM.md)

**What is not claimed.** The first sentence of Conjecture 4.9 asks for one graph with four different thresholds. [Wang, Wang and Xu](https://arxiv.org/abs/2609.20237) proved it. Question 4.10 also asks about other thresholds, which are not treated here. For $`\chi(H)=r\ge4`$, the exact value of $`\delta_{\text{lin-rem}}(H)`$ remains open in general. [Gishboliner, Jin and Sudakov, Lemma 3.2](https://arxiv.org/pdf/2301.13789#page=4) give the value $`(r-2)/(r-1)`$ when $`H`$ has no critical edge.

[Review](REVIEW.md) · Tracking issues: [order](https://github.com/1337isnot1337/solved-conjectures/issues/3330), [values](https://github.com/1337isnot1337/solved-conjectures/issues/3345)

**Lean status:** full. Every numbered statement of both texts is [formalized in Lean](FORMALIZATION.md). The formalization proves the published results it uses.

## How the proofs work

**Order.** The chromatic threshold is known for every graph and takes [three values](https://arxiv.org/abs/1108.1746) for each chromatic number. For the largest and the smallest value the inequality follows from known bounds. For the middle value the proof builds a dense graph with a small complete $`r`$-partite part. Every copy of $`H`$ uses at least three vertices of the small part, so there are far fewer copies than a linear bound would allow.

**Values.** The graphs $`H`$ are built from Vega graphs, a family of dense triangle-free graphs. An edge of $`H`$ is critical, and $`H`$ remembers which Vega graph was used. This gives lower bounds that approach $`\frac{2r-5}{2r-3}`$ from above. The upper bound uses the structure of $`K_r`$-free graphs above this density.

## Checks

[check_small.py](check_small.py) tests two finite steps of the first proof. It needs Python and networkx. Run it with the argument `3`, `4` or `b`. [check_vega.py](check_vega.py) tests the finite facts about Vega graphs and small cases of the graphs $`H`$. It needs Python and python-sat. Both compare every result with the expected value and end with `OK`. A mismatch gives exit status 1, also under `python -O`. The proofs do not depend on them.
