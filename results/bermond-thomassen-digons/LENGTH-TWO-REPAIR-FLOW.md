# A rank-sensitive cut criterion for length-two private repairs

**Status:** completed flow and cut criterion for a Bermond–Thomassen suppression certificate. Direct self-audit; no independent review, formalization, priority claim, or general resolution.

In a digraph $`D`$ of minimum out-degree at least $`d`$, fix vertices $`S`$ to suppress and put $`U=V(D)\setminus S`$. Each retained tail $`u`$ has demand $`\ell_u=\max(0,d-d^+_{D[U]}(u))`$. A permissible triple $`(u,z,h)`$ is an allowed length-two route $`u\to z\to h`$ with $`z\in S`$ and $`u\to h`$ absent in $`D[U]`$. Lists may restrict permissible triples. If loops are allowed in a repaired graph, the case $`h=u`$ is a permissible original digon. Distinct repairs at a tail must use distinct heads. For private repairs each $`z`$ is used at most once. More generally, capacities $`c_z\ge1`$ are allowed when a shared interior vertex has a preassigned common head and all its permissible triples use only that head. This retains the [shared-port lifting condition](SHARED-PORT-SUPPRESSION.md).

For $`T\subseteq S`$ let $`r_u(T)`$ count the distinct permissible heads of $`u`$ with a witness in $`T`$. Put $`c(Z)=\sum_{z\in Z}c_z`$. The minimum number of unsatisfied demand units is exactly
```math
\max_{Z\subseteq S}\left[
\sum_{u\in U}\max\{0,\ell_u-r_u(S\setminus Z)\}-c(Z)
\right].
```
In particular, the repairs exist exactly when every cut test in this formula is nonpositive. A maximum flow constructs them or a minimum cut produces a violating set. No bound on the number of length-three or longer repairs is implied.

## Network and projected cuts

Build a layered network with source, tails $`u`$, tail-head pairs $`(u,h)`$, interior witnesses $`z`$, and sink. Capacities are $`\ell_u`$ from the source to $`u`$, one from $`u`$ to each pair $`(u,h)`$, one from that pair to $`z`$ for each permissible triple, and $`c_z`$ from $`z`$ to the sink. Integral flow paths are precisely selected repairs: the pair capacity forbids using the same head twice at a tail, and the final capacity sets the witness limit. Write $`L=\sum_u\ell_u`$.

In a cut, fix the source-side witnesses to be $`Z`$. They contribute exactly $`c(Z)`$. If a tail is on the sink side it contributes $`\ell_u`$, optimally placing its pair vertices on that side too. If the tail is on the source side, each pair with any witness outside $`Z`$ contributes at least one: cutting its edge from the tail costs one, and leaving it on the source side cuts at least one witness edge. Each other pair can stay on the source side for free. The minimum contribution of a source-side tail is therefore $`r_u(S\setminus Z)`$. Choices for different tails are independent once $`Z`$ is fixed; their total optimal contribution is $`\sum_u\min(\ell_u,r_u(S\setminus Z))`$. Subtract the minimum cut capacity from $`L`$ and apply [integral max-flow/min-cut](https://doi.org/10.4153/CJM-1956-045-5) to obtain the formula.

## A balanced supply condition and exact robustness

For private repairs, suppose that for a positive integer $`q`$, each tail $`u`$ can nominate $`q\ell_u`$ head-witness pairs with distinct heads and distinct witnesses for that tail, and each witness is nominated by at most $`q`$ different tails. Then a full repair exists. Indeed let $`b_u`$ count nominated witnesses of $`u`$ in $`Z`$. We have $`r_u(S\setminus Z)\ge q\ell_u-b_u`$ and $`0\le b_u\le q\ell_u`$, so $`\max(0,\ell_u-r_u(S\setminus Z))\le b_u/q`$. Sum and use $`\sum_u b_u\le q|Z|`$. This includes the unit-demand Hall condition when each tail offers at least $`q`$ distinct witnesses and each witness appears at at most $`q`$ tails.

For private repairs that must remain possible after any $`b`$ witnesses are lost, with “any” meaning every subset of size at most $`b`$, the exact condition is instead
```math
\sum_u\max\{0,\ell_u-r_u(S\setminus Z)\}\le \max(0,|Z|-b)
\quad\text{for all }Z\subseteq S.
```
After losses $`X`$, the residual cut uses $`Z\setminus X`$ for a set $`Z`$ containing $`X`$. Its right-hand side is $`|Z|-|X|`$ and its left-hand side counts heads witnessed outside $`Z`$. For each fixed $`Z`$, taking $`|X|=\min(b,|Z|)`$ is both possible and strongest. The displayed test is an exact characterization, not a claimed polynomial-time robustness algorithm.

## Relation to the conjecture

A full repair yields a smaller degree-preserving graph whose cycle packings lift by the shared-port rule, including loops handled by the usual conversion. Thus a minimum-order counterexample cannot have a full certificate for any prescribed suppression set. Even with all length-two private routes available it must exhibit some $`Z`$ where the sum of the **distinct-head** deficits outside $`Z`$ exceeds $`|Z|`$. Counting routes or counting witness vertices per tail without respecting duplicate heads does not supply this condition. The flow construction gives a polynomial test for private repairs or fixed head labels, not for finding unrestricted shared-port labels. The [two-versus-three theorem](SHARED-PORT-COMPLEXITY.md) concerns that latter selection problem.

The algorithmic ingredients are standard flow and Hall methods. The specific cut projection and the repair interpretation are stated with a written proof; no priority is asserted. Checked capacities, distinct heads, the empty-cut case, varying demands, and the order of losses versus choosing the remaining repairs.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/22d0c06f448e7e156e39d0efe5a767dcfa6c85e4/research/bermond-thomassen-length-two-repair-flow.md), blob `176a6a60d19f0262c6187b4b97bf49da06b5d3d8`.
