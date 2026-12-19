# In-degree loss and small vertex cuts

**Status:** completed scoped corollary for the first failing Bermond–Thomassen integer. Direct written self-audit; no independent review, formalization, priority claim or unrestricted resolution.

Let $`k`$ be the first failing integer, and let $`D`$ be a smallest-order counterexample at $`d=2k-1`$. Let $`r=\delta^-(D)`$ and let $`g`$ be its directed girth. The [deletion-budget checkpoint](DELETION-BUDGET.md) gives 3-strong connectivity and the half-size separator packing bound. Here a lower bound on in-degree improves that connectivity further.

**Theorem.** There is no strong vertex cut of size $`s\ge1`$ if $`t=\lceil s/2\rceil\lt k`$ and $`r\ge s+2t-1`$. The same exclusion holds if $`r`$ in that inequality is replaced by the directed girth $`g`$.

**Proof.** If $`D-W`$ is not strong, choose a sink component $`A`$ and a different source component $`B`$. To find the latter, choose a source within the complement of the sink in the condensation DAG: as the sink sends no arcs outside itself, that component remains a source of the full condensation. Every outgoing arc from $`A`$ to its exterior in $`D`$ goes to $`W`$. Every incoming arc from outside $`B`$ into $`B`$ comes from $`W`$. Thus
```math
\delta^+(D[A])\ge d-s\ge 2(k-t)-1,\qquad
\delta^-(D[B])\ge r-s\ge 2t-1.
```
The assertions at $`k-t`$ and $`t`$ both hold by first failure. Apply the first assertion to $`D[A]`$ and the second to the reversal of $`D[B]`$. Reversing arcs preserves cycle packing. The two sets of cycles lie in disjoint components and total $`k`$, a contradiction.

The classical safe contraction shows that every in-neighborhood of a minimum counterexample contains a directed cycle. See [Alon (1996), §2](https://www.tau.ac.il/~nogaa/PDFS/dicycles3.pdf) and [Bang-Jensen, Wang and Wang (2026), Lemmas 4.1–4.2](https://arxiv.org/html/2610.11517v1#S4). The loop conversion remains valid at $`d=2k-1\ge k`$: a graph of order $`d`$ meeting the degree bound with loops has $`d`$ loops, and otherwise the looped rows can be completed and their loops removed as in the earlier audit. Each in-neighborhood therefore has at least $`g`$ vertices, proving $`r\ge g`$ and the second assertion. □

## Local version

For a hypothesized cut $`W`$ with components $`A,B`$ as above, let $`a=\max_{x\in A}|N^+(x)\cap W|`$ and $`b=\max_{x\in B}|N^-(x)\cap W|`$, and let $`r_B=\min_{x\in B}d^-(x)`$. Strong connectivity gives $`a\ge1`$. If $`t_A=\lceil a/2\rceil\lt k`$ and $`r_B-b\ge 2t_A-1`$, the same stacking of disjoint packings rules out this cut. Thus a component with high original indegree or few incoming edges per vertex from the cut cannot be a source opposite a lightly affected sink. The simple global bound is the case $`a,b\le s`$, $`r_B\ge r`$.

## Consequences and scope

- At the first failing integer, a hypothetical minimum counterexample with minimum in-degree at least 6 has no three-vertex strong cut, and one with minimum in-degree at least 7 also has no four-vertex strong cut, assuming the smaller packing numbers used above. In fact the known cases through $`k=3`$ make these assumptions automatic on this lane; these are illustrations of the general rule, not finite-instance results.
- If the minimum counterexample is $`(2k-1)`$-diregular, then it is $`k`$-strong when $`k`$ is odd and $`(k+1)`$-strong when $`k`$ is even. The threshold $`s+2\lceil s/2\rceil-1`$ is nondecreasing in $`s`$; check $`s=k-1`$ or $`s=k`$ respectively. The order is large enough because minimum out-degree $`2k-1`$ requires at least $`2k`$ vertices.
- Out-regularity alone is classical and does not imply in-regularity. No reduction to the diregular case is claimed. At low in-degree and small girth the earlier unconditional 3-strong result may be stronger.

Attribution: the original [Bermond–Thomassen survey](https://doi.org/10.1002/jgt.3190050102), the in-neighborhood contraction above, and the 2026 [asymptotic bound](https://arxiv.org/abs/2610.11517v1) do not give the unrestricted exact threshold. The two-component argument uses a previously proved smaller instance on each side; neither is applied at the first failing integer. The argument was directly checked for empty complements, the choice of two different components, arc reversal, and the parity condition. No independent review.

Research provenance: [TWO-SIDED-CUT.md research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/21a67867fa16bb401db076dadbc5e0fa819d451a/research/bermond-thomassen-two-sided-cut.md), blob `e9ea50030bf6ef10960018f5a8b4c44627510de1`.
