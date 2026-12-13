# Exact Lagrangian density for large linear triple systems

[Overview](README.md) · [Cell argument](CELLS.md) · [Sampling](ROUNDING.md) · [Selection](SELECTION.md) · [Spanning lemma](NEAR.md) · [Audit](EXACT-AUDIT.md)

**Written proof of the triple case of [Yan and Peng, Conjecture 1.5(1)](https://arxiv.org/pdf/1810.13077v1#page=4).** The reduction below works for every fixed uniformity. Its spare-vertex input is proved here for triples, via the [earlier robust theorem](ROBUST.md). The [full proof](GENERAL.md) now supplies the input for every fixed uniformity through the [new embedding theorem](SPARE.md). No Lean verification.

## Target

If $`F`$ is a linear triple system on $`t`$ vertices, for all sufficiently large $`t`$ its normalized Lagrangian density is

```math
\pi_\lambda(F)=\frac{(t-1)_3}{(t-1)^3}
=\frac{(t-2)(t-3)}{(t-1)^2}.
```

Here $`(n)_k=n(n-1)\cdots(n-k+1)`$. For a simple $`r`$-uniform hypergraph $`F`$, its normalized Lagrangian density is the supremum over finite $`F`$-free simple $`r`$-graphs and probability distributions on their vertices of the probability that $`r`$ independent draws form an edge. The normalization multiplies the usual edge polynomial by $`r!`$. A copy is injective including on isolated vertices. Linearity means that each pair occurs in at most one edge.

In particular **every sufficiently large Steiner triple system** has ordinary Turán density exactly $`(t-2)(t-3)/(t-1)^2`$. Uniform distributions give the upper bound in the limit as host order tends to infinity. For the lower bound take a complete balanced $`(t-1)`$-partite 3-graph. Since every pair in the pattern is covered, a copy would need $`t`$ distinct parts. This lower bound for ordinary Turán density is asserted only in the pair-covering case.

## Reduction in all uniformities

Fix $`r\ge3`$. Suppose the following embedding property holds for this $`r`$.

> For any positive constants $`\xi,C,\kappa`$ and all sufficiently large $`t`$, an $`r`$-graph on between $`(1+\xi)t`$ and $`Ct`$ vertices, with at most $`Ct^{r-2}`$ missing sets through each vertex and at least $`\kappa t^{r-2}`$ ordered completions of each pair, contains every linear $`r`$-graph on $`t`$ vertices.

Then for all sufficiently large $`t`$ every linear $`r`$-graph on $`t`$ vertices has normalized Lagrangian density exactly $`d_{t-1}=(t-1)_r/(t-1)^r`$. The same ordinary Turán consequence holds for all systems in which each pair occurs exactly once.

**Proof.** The clique on $`t-1`$ vertices gives the lower bound. Otherwise take a sequence with $`t\to\infty`$ of linear patterns and finite hosts avoiding them with edge probability strictly greater than $`d_{t-1}`$. By the [quadratic range theorem](QUADRATIC.md) we can suppose each pattern has at least $`ct^2`$ edges, with $`c>0`$ fixed. The following steps now apply to this sequence.

1. [Concentration in cells](CELLS.md). At a maximizing distribution, square roots of pair completion probabilities give a pseudometric. If too few pairs are close, taking the first arrivals in small neighborhoods gives a host to which the assumed embedding property applies. Otherwise almost all mass lies in $`t+o(t)`$ disjoint cells. This step is the only use of that property.
2. [Counting and sampling](ROUNDING.md). The deficit of the cell count from $`t-1`$ is bounded by the usable remainder mass and by the contribution of edges with two entries in one cell. The latter need not have many completions. The same inequality pays for discarding entries with excessive missing degree. It has errors relative to the available surplus, even if there are exactly $`t-1`$ cells.
3. [Selecting stars](SELECTION.md). Pairs within a cell with a fixed positive completion probability give two usable colors directly. When extremely weak pairs carry the gain, use whole edges with such a pair, allowing a shared center. In either regime a strict expected count above $`t-1`$ gives a sample with at least $`t`$ colors.
4. [Spanning lemma](NEAR.md). Plant those stars and embed the pattern using exactly $`t`$ colors. The lemma uses disjoint lists for the few exceptional colors, conflict-free matching, conditional estimates for the other special assignments and a permutation for the final step.

This contradicts avoidance. For the ordinary Turán consequence the same argument as for triples uses a complete balanced $`(t-1)`$-partite $`r`$-graph. $`\square`$

For $`r=3`$ apply [the robust theorem](ROBUST.md) with its parameter at most $`\min(\xi,\kappa,1/4)/10`$ and its upper bound enlarged if necessary. This proves the triple statement.
