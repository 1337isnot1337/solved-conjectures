# Pareto optimality for a maximum of product terms

Let $`n`$ agents have strictly positive additive values for $`m`$ goods. Suppose their single-good values have the form

```math
v_i(g)=\max_{1\le t\le k} a_{it} b_{tg},\qquad a_{it},b_{tg}\ge0.
```

**Theorem.** There is a complete Pareto-optimal allocation that is $`1/(2k+4)`$-EFX. In particular, this applies to $`k`$ proportionality classes of agents, or to $`k`$ proportionality classes of goods. Neither the multiplicities nor the value ratios enter the bound. The maximum in the hypothesis describes one good at a time. Bundles are still evaluated by summation.

For agent classes, use their defining valuations as the $`b`$ rows and put the scale of each agent in her own column of $`a`$, with zero entries elsewhere. For goods classes, use the defining vectors as the columns of $`a`$ and put a good's scale in the corresponding row of $`b`$.

This advances the question of an absolute constant in [Mahabadi, Ramakrishnan and Tarnawski, Open Problem 1](https://arxiv.org/html/2610.29201v1). The representation length can grow with the instance. We use the market, weighted matching and final reassignment argument of the [one-over-n proof](https://github.com/1337isnot1337/solved-conjectures/blob/d74ac409f3e994d3dd8fdf35c98b0530e1f8a578/research/efx-additive-goods/PO-ONE-OVER-N.md).

## A market with one auxiliary buyer per term

We can assume $`k\ge1`$ and all factors positive. Indeed, as all $`v_i(g)`$ are positive and there are only finitely many entries, replace zero factors by the same sufficiently small positive number. Each previously zero product stays strictly below the existing maximum.

If $`m\le n`$, assign goods to distinct recipients with maximum total value. This gives exact EFX and Pareto optimality, as each current recipient must remain positive. If $`n\lt m\le n+k`$, skip to the small-inventory case below.

For $`m>n+k`$ introduce $`k`$ auxiliary buyers, indexed by $`t`$, with values $`b_{tg}`$. In the spending-restricted market all $`n+k`$ buyers spend one, good $`g`$ collects $`c_g=\min(1,s_g)`$, and positive spending occurs only at the highest scaled bid $`s_g`$. Here write $`w_i=\rho_i v_i`$ for the scaled real buyers and $`\sigma_t b_{tg}`$ for the auxiliary bids. All scalars are positive. The first section of the one-over-n proof gives this equilibrium with budget $`b=1`$ because $`m>n+k`$.

Set $`z_t=\max\{\sigma_t,\max_i \rho_i a_{it}\}`$, so $`s_g=\max_t z_t b_{tg}`$. Route each real payment of $`i`$ on $`g`$ through a term realizing its valuation maximum. Both $`\rho_i a_{it}=z_t`$ and $`z_t b_{tg}=s_g`$ must then hold. Route the payment of auxiliary buyer $`t`$ through its own term, which again satisfies $`z_t b_{tg}=s_g`$. Write $`x_{it}`$ for the real buyers' routed totals and $`y_{tg}`$ for the fraction of good $`g`$ routed through $`t`$, thus the routed amount divided by $`c_g`$. Then

```math
\sum_t x_{it}=1,\qquad \sum_t y_{tg}=1,\qquad
\sum_g c_g y_{tg}=1+\sum_i x_{it}.
```

Any real buyer using term $`t`$ bids $`s_g`$ on every good using it, including goods bought by the auxiliary buyer.

## Rounding goods and buyers together

We assign each good and each real buyer integrally to a term on which it had positive weight. Let $`A_t`$ be the resulting number of buyers, $`Y_t`$ the sum of $`c_g`$ of the resulting goods. The assignment will have

```math
A_t<Y_t<A_t+2.
```

To prove this, for each term form a list consisting of fraction $`y_{tg}`$ of every good, of size $`c_g`$, and fraction $`1-x_{it}`$ of every real buyer, of size one. The complement in the buyer fraction is essential. The list has total weighted size $`n+1`$, independent of the term. Sort by decreasing size and cut into slots of one unit of fractional count, possibly with a shorter final slot.

The slots and the objects form a bipartite graph. Fractions define a fractional incidence vector with slot degrees at most one, full slots of degree one, good degrees one and buyer degrees $`k-1`$. This vector is a convex combination of integral vectors with these degree requirements by bipartite flow integrality, using only positive incidences. In every outcome with positive coefficient an object fully present in a particular list still appears there exactly once. To enforce this, use an intermediate node for each object and list, with capacity one between the object and that node and arcs from the node to its possible slots. These capacities preserve the given fractional flow. Any edge saturated in the fractional flow stays saturated in each positive-coefficient outcome.

Hence each good goes to one term, and each buyer is absent from exactly one list. Assign the buyer to that missing term. If $`x_{it}=0`$ the buyer was fully present in the list, so the assignment is on the required support.

At a fixed term the total rounded size has range of length at most one. Each occupied slot in one outcome has size at least that of the next slot in another outcome. Treat an empty last slot as zero. Summing and interchanging outcomes gives the range bound. Its expectation is $`n+1`$, so every positive-coefficient outcome has size strictly between $`n`$ and $`n+2`$. That size is $`Y_t+n-A_t`$, proving the claim. Fix one such outcome.

## Matching goods with unit capped size

Let $`H=\{g:s_g\ge1\}`$ and $`L`$ be its complement. Write $`h_t`$ for the number of goods from $`H`$ assigned to term $`t`$. Within $`t`$ pair $`\min(h_t,A_t)`$ such goods with distinct buyers of that term. These witnesses use highest bids at least one. Call their buyers constrained.

Among partial matchings between the real buyers and $`H`$, maximize the sum of edge weights $`\log w_i(g)`$, breaking ties in favor of covering as many constrained buyers as possible. The matching covers all constrained buyers. Indeed, starting at a missed one, follow witness goods and their current owners until finding a free good or an unconstrained owner. The distinct witnesses and matching edges ensure such a path exists. Replacing the edges along it with witnesses keeps or improves the weight, and covers one more constrained buyer.

In the small-inventory case $`n\lt m\le n+k`$, take $`H`$ to be all goods, scale each real valuation so every entry exceeds one, and choose a maximum-weight matching by the same rule without constraints. It matches all buyers.

Matching duality gives numbers $`\lambda_i,q_g\ge1`$ such that $`w_i(g)\le\lambda_i q_g`$ on $`H`$, with equality on matched pairs and value one for unmatched vertices on either side. These are the exponentials of the nonnegative vertex variables. If all buyers are matched and all matched prices exceed one, divide the matched prices by their minimum and multiply the buyer factors by it. The inequalities remain valid.

Set $`u_i=w_i/\lambda_i`$. Give each matched buyer her matched good, of price and threshold $`t_i=q_g`$. Unmatched goods in $`H`$ have price one. Give each good in $`L`$ price $`s_g`$. Prices dominate all scaled values.

## Distributing the remaining goods

An unmatched buyer retains her scale $`w_i`$. Write $`r_t`$ for the number of such buyers in term $`t`$, so $`r_t\le\max(0,A_t-h_t)`$. Where $`r_t>0`$, the price $`P_t`$ of the assigned goods in $`L`$ satisfies

```math
P_t=Y_t-h_t>A_t-h_t\ge r_t.
```

Distribute all these goods among the $`r_t`$ buyers, always giving the next good in decreasing price order to a buyer with the smallest current total. For these buyers the scaled values equal the prices. The final loads differ by at most one, since every item has price below one. Also every load is at least $`1/2`$. If the minimum were below $`1/2`$, each buyer with only one good has load below one, and for each buyer with multiple goods her load before the last good was below $`1/2`$. By the decreasing order, her last good is also below $`1/2`$. This would make the total below $`r_t`$, impossible. Use the resulting loads as the thresholds $`t_i`$. Set aside any other unassigned goods.

Let $`B=\sum_g p_g-\sum_i t_i`$ be unused price. It is nonnegative and, writing $`D_t=P_t-r_t`$ for $`r_t>0`$,

```math
B\le k-\sum_{t:r_t>0} D_t.
```

Indeed, matched prices cancel, unmatched goods in $`H`$ have price one, and the total capped price was $`n+k`$. In the small-inventory case $`B=m-n\le k`$. For any unmatched buyer of term $`t`$ the range bound gives $`t_i\le P_t/r_t+1\le 2+D_t`$. Consequently $`B+t_i\le k+2`$. This also holds for any buyer matched at unit price.

## Pareto optimization

Take the unmatched buyers and the unit-price matched buyers as roots. There is at least one by normalization. All other buyers have distinct original singleton goods with price equal to their threshold. Choose one root and maximize its utility among complete allocations satisfying all thresholds. Then maximize total utility subject to that first optimum. This is Pareto optimal.

For clarity, draw arrows from each nonroot to the new recipient of its original singleton. The nonnegative excesses $`p(X_i)-t_i`$ sum to $`B`$. Along each arrow $`i\to j`$ we have $`t_i\le p(X_j)`$. Summing along a path to root $`r`$ gives $`p(X_i)\le t_r+B\le k+2`$, including the initial excess. The set of buyers whose arrows reach cycles has all their own original singletons inside it. If it contained any further goods, restoring those singletons and giving all extras to the chosen root would preserve feasibility and increase its utility by strict positivity. Thus all buyers in this set have singletons, since all thresholds are positive.

Every nonsingleton has price at most $`k+2`$ and every observer receives scaled utility at least $`1/2`$, proving the stated guarantee.

## Scope and review, 27 December 2026

Two other OpenAI Codex sessions reviewed the proof at SHA-256 `35e44a031d5d902253df20f7b8c79c7f5d21e36d8be9821ce175944df1c09153`, relying on the linked market lemma and ordinary flow integrality and matching duality. They checked the auxiliary buyers, the support equalities, per-list capacities, strict endpoints after simultaneous rounding, the witness and dual adjustments, the lower bound for ordinary holdings and the price budget after rematching. Neither found a mathematical gap. This copy adds the review and formats the mathematics.

The slot method builds on [Shmoys and Tardos](https://www.cs.cornell.edu/~eva/Approx.Algorithm.Generalized.Assignment.Prob.pdf#page=1). The spending caps build on [Cole and Gkatzelis](https://www.cs.drexel.edu/~vg399/NashSW_SICOMP.pdf#page=11). A search by the original question, Pareto optimality together with approximate EFX, agent and goods types, and max-times and tropical factorizations found no earlier proof of this guarantee. This bounded search does not establish priority. No algorithmic or formal verification claim is made.

OpenAI Codex developed the argument for Cinna Davis's project.
