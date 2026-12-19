# Erdős–Faudree–Ordman's clique-partition ratio

For a graph with at least one edge, how much more expensive can
it be to partition its edges into cliques than to cover them by
cliques? If $`\mathrm{cp}`$ and $`\mathrm{cc}`$ denote the two
minimum numbers, then

```math
 \max_{|V(G)|=n,\ E(G)\ne\varnothing}
 \frac{\mathrm{cp}(G)}{\mathrm{cc}(G)}
 =\left(\frac1{56}+o(1)\right)n^2.
```

The [original question](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CpOverCc.html)
requires a strict inequality for infinitely many orders. The answer
is **1/56**, including that endpoint. For example, join a clique on
$`3t`$ vertices to four disjoint cliques on $t$ vertices each. The
four cliques obtained by adding the center to each periphery cover
every edge. An exact partition needs at least $`(7t^2+11t)/2`$ cliques.

**[Proof and case table](PROOF.md)** · [Sources and self-review](REVIEW.md) · [Reproduction instructions](../../docs/verification.md#clique-partition-ratio)

## Why a finite computation helps

An unbounded cover number makes the normalized ratio vanish.
For bounded cover number, vertices with the same set of covering
cliques can be grouped. A [rounding argument](PROFILES.md) then
reduces the upper bound to inequalities on the proportions of these
groups. The proportions are continuous. The finite checks cover
entire regions of possible values.

The four-cover bound is tight. A [geometric reduction](FOUR-GRAM.md)
forces any putative violation into one of two configurations.
The [star](FOUR-STAR.md) and [square](FOUR-SQUARE.md) tests use
stationarity of the objective to rule out both configurations, even
with other groups present. With [five](FIVE.md) or [six](SIX.md)
covering cliques, one must account for repeated use of the same
edge when combining local inequalities. Choosing cliques within
neighborhoods lets one control that overlap.

This is a computer-assisted written proof in Cinna Davis's project.
No independent review or external refereeing is claimed.

**Lean status:** partial. [`ErdosFaudreeOrdmanCliqueRatio.lean`](../../lean/Conjectures/ErdosFaudreeOrdmanCliqueRatio.lean) proves the lower half: the four-periphery construction, the strict inequality for infinitely many orders and $`\liminf R_n\ge1/56`$, using only the standard axioms. The upper bound is not formalized. See the [formalization scope](FORMALIZATION.md).
 The result concerns the ratio only. The problem about the
difference and the exact maximum at each finite order are separate.

<details>
<summary>Citation and sources</summary>

If you use this result, please credit Cinna Davis and the AI
collaborators named in the [attribution record](REVIEW.md#attribution).
Please cite [Cinna Davis](https://itsdavis.com/) and the
[specific proof](https://itsdavis.com/solved-conjectures/results/erdos-faudree-ordman-clique-ratio/proof/)
or the exact certificate you used, and cite
[Erdős, Faudree and Ordman's original paper](https://doi.org/10.1016/0012-365X(88)90197-5)
for the question. Where author context helps, you can link to Davis
on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>
