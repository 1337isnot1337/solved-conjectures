# Chen’s diameter bound for neighbor counts

**Unranked supplement.** The five-cycle in [Armchair Mathematics, entry 213](https://github.com/incrediblecrab/armchair-mathematics/blob/b5804d120e6abf0aaed63abdfcc23c15189210b3/results/arxiv-sweeps/paper-check.md#L58) already refuted the reading with an arbitrary label on an empty distance layer. The theorem here gives a positive bound for actual intersection numbers and for labels at most the maximum degree. The catalogue gives no new solved-conjecture credit for the empty-layer example.

**The diameter is at most $`C_s k/c`$.** The [proof](PROOF.md) gives this bound for every connected $`(s,c,a,k)`$-graph with $`s\ge2`$, $`2\le c\le k`$ and $`a\le c`$. Here $`k`$ is the maximum degree, the girth is $`2s-1`$ or $`2s`$, and there are $`c`$ choices for a step toward a vertex at distance $`s`$ and $`a`$ choices to stay at the same distance from a vertex at distance $`s-1`$.

For $`s\ge3`$ and $`c\ge3`$ we obtain the stronger estimate

```math
 \mathop{\mathrm{diam}}G=O_s\!\left(\frac{\log k}{\log c}\right).
```

For instance, at fixed $`s\ge3`$ the diameter is bounded independently of $`k`$ when $`c\ge3`$ and $`c\ge k^\varepsilon`$ for a fixed $`\varepsilon\gt0`$. We need no intersection numbers at larger distances.

The proof averages over the ball of radius $`s-1`$. At adjacent centers the comparison reduces to matching paths starting away from the central edge. The sum of the squared matching coefficients controls the variance over the neighbors of each vertex. Allowing up to $`s-1`$ extra steps of ordinary random walk at each iteration removes the need for a degree restriction relative to $`a`$.

This proves the estimate of [Chen, Conjecture 3.4](https://arxiv.org/pdf/2610.36620v2#page=14) with $`c`$ interpreted as a neighbor count. If no pair is at distance $`s`$, the [empty-layer observation](PROOF.md#statement) also handles the reading allowing unbounded labels $`c`$. Chen already obtained the requested bound at $`s=2`$ and several logarithmic ranges at larger scales. [Terwilliger’s general finiteness conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1666) remains open for $`a\gt c`$ in general.

[Sources and author checks](REVIEW.md) · [Finite tests](check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1775). No independent mathematical review or external refereeing.

**Lean status:** full. The [Lean proof](FORMALIZATION.md) gives the explicit constants in both bounds. It also formalizes the odd-cycle examples for an unrestricted label on an empty layer.
