# EFX and Pareto optimality with exceptionally valuable goods

The last question in [*Pareto Inefficiency of EFX*](https://arxiv.org/html/2610.29201v1) asks about average-case models that allow valuable goods to obstruct envy-freeness. Here is one such model. The result concerns the random setting. The worst-case [additive EFX question](https://github.com/1337isnot1337/solved-conjectures/issues/2451) and the separate question about an absolute approximation factor with Pareto optimality remain open in this work.

## Result

Fix $`n\ge2`$ agents and any fixed finite number $`h`$ of exceptional goods. In addition there are $`m`$ ordinary goods. Valuations are additive. Each ordinary good has a random vector of $`n`$ values, independently sampled from the same distribution on $`[0,1]^n`$. Assume the law has a density, is invariant under permutations of agents, and gives positive probability to every nonempty open box inside the cube. Independent uniform values are an example.

Draw a positive vector $`z=(z_1,\ldots,z_h)`$ from any joint density independently of the ordinary goods. Good $`a`$ among the exceptions is worth $`mz_a`$ to every agent. There is no upper bound on $`z_a`$ or assumption that $`h\lt n`$.

**Theorem.** With probability tending to one as $`m`$ grows, a complete allocation exists that is both EFX and Pareto optimal. If one draws $`z`$ once and uses successive prefixes of an infinite ordinary sample, the conclusion holds almost surely for every sufficiently large $`m`$.

Here EFX compares one's holding with each rival holding after deletion of any single good. Pareto optimality concerns arbitrary reallocations of all goods. For a single exceptional good its values may even differ among agents, as described below.

The model includes regimes where envy-freeness fails. If an exceptional good is worth more than all other goods combined to every observer, every nonrecipient envies its recipient. For example, take one exceptional good with $`z_1`$ uniform on $`[2,3]`$. Envy-freeness fails on every instance.

## The limiting allocation of ordinary goods

Write $`V`$ for a single ordinary value vector. Fix the exceptional values and assign all exceptional goods to agents, allowing any number per agent. Let $`d_i`$ be the resulting sum of coefficients $`z_a`$ received by agent $`i`$. We measure utilities in units of $`m`$.

For a nonnegative weight vector $`w`$ of sum one, define

```math
H(w)=\mathbb E\max_i w_i V_i,\qquad
\lambda(d)=\min_w\big(H(w)+w\cdot d\big).
```

There is a minimizer by compactness. Fix one for each of the finitely many assignments. With probability one the largest weighted value is unique and positive. Write $`J`$ for the winning agent. The derivative of $`H`$ in any feasible direction $`v`$ is $`\sum_i v_i b_i`$, where

```math
b_i=\mathbb E[V_i\mathbf 1_{\{J=i\}}].
```

Indeed the pointwise directional derivative exists off ties and the difference quotients are bounded by $`\max_i |v_i|`$. Moving weight away from any positive coordinate to any other coordinate gives the optimality conditions

```math
d_i+b_i\ge\lambda(d),\qquad
d_i+b_i=\lambda(d)\quad\text{if } w_i>0 .
```

The common value at positive coordinates follows by taking the weighted sum. Also $`b_i>0`$ exactly when $`w_i>0`$, by full support. Thus the agents with $`d_i\lt\lambda(d)`$ have positive weights. Every other agent has weight zero and receives no ordinary goods in this rule.

If there are at least two positive weights, then for each winner of positive weight $`j`$ and each $`i\ne j`$ we have

```math
\mathbb E[V_i\mathbf 1_{\{J=j\}}]\lt b_j . \tag{1}
```

To see this, pair each vector with the one obtained by interchanging its coordinates $`i,j`$. On $`V_j>V_i`$, the indicator that $`j`$ wins can only decrease upon this interchange. It decreases strictly on an open box. If $`w_i>0`$, take $`V_j`$ large and all other coordinates small with $`V_i`$ sufficiently small. If $`w_i=0`$, use a third agent of positive weight whose weighted value lies strictly between $`w_j V_i`$ and $`w_j V_j`$, and take the other coordinates small. Exchangeability gives (1). With only one positive weight, the winner gets all ordinary goods and all observers have the same mean value for them.

## A finite choice and a strict margin

Let $`\lambda`$ be the maximum of $`\lambda(d)`$ over assignments. It is positive, since $`H(w)\ge \mathbb E[V_1]/n`$. For now assume that in each maximizing assignment no $`d_i`$ equals $`\lambda`$. Call an agent with $`d_i>\lambda`$ a high recipient in such an assignment. All other agents are active. There is at least one active agent.

For every high recipient, deleting **any** one exceptional good leaves exceptional value strictly below $`\lambda`$ in the normalized units. Suppose instead that after deleting a good of size $`z_a`$, agent $`i`$ would still have $`d_i-z_a\ge\lambda`$. Give that good to an active agent $`j`$ to obtain loads $`d'`$. At any minimizer $`w'`$ for $`d'`$ the coordinate $`w'_i`$ must be zero, since $`d'_i\ge\lambda\ge\lambda(d')`$. Therefore

```math
\lambda(d')=H(w')+w'\cdot d + w'_j z_a
\ge\lambda+w'_j z_a .
```

Maximality forces $`w'_j=0`$ and makes $`w'`$ a minimizer for $`d`$ too. This is impossible because $`d_j\lt\lambda`$.

Among maximizing assignments select one with the largest number of high recipients and then with the largest sum of their exceptional values. Write $`B`$ for its set of high recipients. Use this assignment and give each ordinary good to its weighted winner. Denote the full allocation by $`X_m`$. By the strong law, every active recipient's normalized utility converges to $`\lambda`$, and every member of $`B`$ has exactly $`d_i`$.

## All improvements have a restricted form

Consider any sequence of allocations weakly improving all the utilities of $`X_m`$, possibly on a subsequence of sample sizes tending to infinity. Pass to a further subsequence on which the assignment of exceptional goods is fixed, with loads $`e`$. Let $`w`$ now be the chosen minimizer for $`e`$.

For any allocation, the weighted sum of its normalized utilities is at most

```math
w\cdot e+\frac1m\sum_{s=1}^m\max_i w_i V_{is}.
```

Here $`V_{is}`$ is the value of ordinary good $`s`$ to agent $`i`$. Almost surely this upper bound tends to $`\lambda(e)`$, simultaneously for all the finitely many chosen weight vectors. Each agent has normalized utility at least $`\lambda-o(1)`$ by the improvement requirement. Hence $`\lambda(e)=\lambda`$ and the weighted loss from assigning goods away from their winners is $`o(1)`$ after normalization.

This last conclusion determines the ordinary values of all the bundles up to $`o(1)`$. For any positive $`\eta`$, each good whose winning margin over the second largest weighted value is greater than $`\eta`$ incurs loss greater than $`\eta`$ if allocated differently. Only $`o(m)`$ such goods can be misplaced. The fraction with margin at most $`\eta`$ converges to its probability. Taking $`\eta`$ down to zero through reciprocal integers shows that altogether only $`o(m)`$ goods are misplaced, since ties have probability zero. The strong laws used here hold simultaneously for the finite list of weights and countably many cutoffs. Bounded values then give the asserted error for every observer.

Consequently the limiting own utilities are $`\max\{e_i,\lambda\}`$. In particular each $`i\in B`$ must have $`e_i\ge d_i>\lambda`$. Our two tie-breaks imply that the high recipients are precisely $`B`$ and $`e_i=d_i`$ for all $`i\in B`$. Because there are finitely many exceptional assignments, for all sufficiently large $`m`$ these conclusions hold for **every** allocation weakly improving $`X_m`$. Otherwise a violating subsequence would give the contradiction just proved.

## Choosing a Pareto optimum

Among allocations weakly improving $`X_m`$ and giving no ordinary goods to agents in $`B`$, choose one of maximum total utility. Call it $`Y_m`$. This family contains $`X_m`$.

For all sufficiently large $`m`$, $`Y_m`$ is Pareto optimal without the extra restriction. Indeed a Pareto improvement still weakly improves $`X_m`$, so it keeps every high recipient's exceptional value unchanged. If it sends ordinary goods to any high recipient, return all such goods to one active agent. That agent strictly gains, since ordinary values are positive almost surely. High recipients retain their utilities in $`Y_m`$, so we have a strict improvement inside the restricted family. An improvement sending no ordinary goods to $`B`$ would already contradict maximality.

To see that $`Y_m`$ is EFX for all sufficiently large $`m`$, again pass to a subsequence with fixed exceptional assignment if needed. Every deletion from a high recipient leaves strictly less than $`\lambda`$ in normalized units. For a rival who is active, even the full bundle has limiting value strictly below $`\lambda`$ to any other observer by (1), since the exceptional values are common. In the case of only one active agent the other observers instead have utilities strictly above $`\lambda`$ and assign limiting value $`\lambda`$ to that agent's bundle. These strict comparisons exclude any persistent violation. This proves the result for fixed coefficients with the stated non-equality condition.

## Why equality has probability zero

Fix any exceptional assignment and an agent $`i`$. For $`d_i=0`$ equality with $`\lambda(d)`$ is impossible. Otherwise vary the coefficient of a good assigned to $`i`$ while holding the others fixed. If equality holds and that coefficient increases by $`s>0`$, a previous minimizing weight has $`w_i=0`$, so $`\lambda(d)`$ cannot increase. But $`d_i`$ increases by $`s`$. Equality thus occurs for at most one coefficient on that line. Fubini's theorem and finiteness exclude all such equalities almost surely. Conditioning on $`z`$ now proves the random statement.

## One exceptional good with different values

Let the one good be worth $`m z_i`$ to agent $`i`$ and let $`z_*=\max_i z_i>0`$. Use the common-value reference problem with value $`mz_*`$ and suppose its maximizing assignments are noncritical as above. This holds, for instance, if $`z_*`$ has a density independent of the ordinary sample.

By symmetry, we can start the reference construction with this good assigned to an agent who actually values it at $`mz_*`$. Initial own utilities are therefore unchanged. Every weak improvement under the true values is a weak improvement under the reference values. Along any fixed-assignment subsequence of such improvements, the new holder must attain the maximum coefficient. Otherwise her limiting reference utility, either $`\lambda`$ or $`z_*`$ according to her role, falls by a fixed amount under her actual value. If $`z_*>\lambda`$ the original high recipient already has to retain the good by the argument about $`B`$. If $`z_*\lt\lambda`$ every initial utility tends to $`\lambda`$. Either way the lower bound forbids a holder with a smaller coefficient. Thus for large $`m`$ the improvement families agree on recipients' own utilities where they are used. Choose $`Y_m`$ by the same restricted maximization with true utilities. The Pareto argument applies and rival evaluations can only fall, so EFX follows.

OpenAI Codex developed this argument for Cinna Davis's project. It makes no claim to resolve the worst-case EFX problem.

Read the [fixed-value extension](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/CRITICAL.md), [one-good transition](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/PHASE.md) and [source and review record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/AVERAGE-AUDIT.md).
