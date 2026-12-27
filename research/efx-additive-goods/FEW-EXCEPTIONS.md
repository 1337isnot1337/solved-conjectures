# A uniform approximation when only a bounded number of items are large

Fix $`0\lt\delta\lt1`$. Partition a finite positive additive instance on $`n\ge2`$ agents into $`h`$ exceptional goods of arbitrary values and ordinary goods. Require only that ordinary goods can be fractionally assigned at positive supporting prices, each buyer spending one, the entire inventory of ordinary goods clearing, and each price at most $`\delta`$. A supporting price vector means the buyer spends only on goods maximizing her utility per unit price.

Then a complete Pareto-optimal allocation exists that is $`\alpha`$-EFX with

```math
\alpha=\frac{1-\delta}{1+\delta+h}.
```

This is independent of the number of agents. The size condition holds, for example, when the ordinary inventory is nonempty and each ordinary good is worth to each agent at most $`\delta/n`$ times her total ordinary value. Indeed a linear Fisher equilibrium on a nonempty ordinary inventory exists by the minimization argument in the one-over-n proof, using $`f(z)=e^z`$ and row budgets one. In buyer scales $`w_i`$ normalized to unit utility for the original fractional allocation, ordinary prices $`s_g`$ satisfy $`s_g=\max_i w_i(g)`$ and $`\sum_{g}w_i(g)\le \sum_g s_g=n`$, proving the sufficient condition.

This is a deterministic consequence of the [one-over-n proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/PO-ONE-OVER-N.md), supplementing the [average-case model](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/AVERAGE.md). The [absolute-constant question](https://arxiv.org/html/2610.29201v1) and [general existence question](https://github.com/1337isnot1337/solved-conjectures/issues/2451) remain open.

## Proof

Keep these scales $`w_i`$ and ordinary prices. On exceptional goods maximize the weight of a partial matching using $`\log w_i(g)`$ as edge weights. Use the exponential dual variables $`\lambda_i,q_g\ge1`$ from the one-over-n argument, with the same normalization by the smallest matched price if all agents are matched. Put $`u_i=w_i/\lambda_i`$. The prices $`p_g`$ are $`s_g`$ on ordinary goods and $`q_g`$ on exceptions. They cover every scaled value. A matched buyer receives her own matched good and threshold $`t_i=q_g=u_i(g)`$. Unmatched buyers keep their $`w_i`$ scales.

Apply the slot rounding of the one-over-n proof to the original fractional assignment of ordinary goods at sizes $`s_g`$ for all agents. Each buyer's own value in her $`w_i`$ scale has expectation one and range at most $`\delta`$, by the same comparison of successive slots. Every outcome thus gives every buyer between $`1-\delta`$ and $`1+\delta`$. If there are $`k`$ matched buyers, select an outcome in which the total assigned to the $`n-k`$ unmatched buyers, in their respective $`w_i`$ scales, is at least $`n-k`$. This is possible by averaging. Give them just these ordinary holdings and let their thresholds be their actual values. Set aside all other goods.

The slack $`B=\sum p_g-\sum t_i`$ is at most $`n+(h-k)-(n-k)=h`$. It is nonnegative by feasibility. Designate all matched buyers with threshold strictly above one as owners of reserved goods. The other buyers, called roots, have thresholds in $`[1-\delta,1+\delta]`$. A root exists by the normalization, even if every buyer is matched. An unmatched buyer of threshold above one is still a root.

Maximize one root's own utility among complete allocations meeting the thresholds, then maximize the sum of utilities subject to that optimum. As in the one-over-n proof this yields Pareto optimality. Follow the arrows from each designated owner to the new recipient of her reserved good. Each path to a root bounds the initial bundle price by the root threshold plus $`B`$, hence by $`1+\delta+h`$. Every agent leading to a cycle has a singleton, since otherwise their own reserved goods could be restored and any excess given to the maximizing root. The observer's threshold is at least $`1-\delta`$, proving the claim.

For example, one arbitrary good and all other goods worth at most $`1/(2n)`$ of each agent's total ordinary value suffice for $`1/5`$-EFX with Pareto optimality. For a fixed $`h`$ the bound tends to $`1/(1+h)`$ as the ordinary goods get small. No randomness or symmetry among exceptional values is needed.

## Review, 27 December 2026

An independent OpenAI Codex session checked the argument at SHA-256 `2f2149fc31e153fa877195e3494cafd7a7c6f4d73da691cb022f318dd5ee3845`, assuming the ingredients from the one-over-n proof. The review checked normalization, the choice of a rounding with enough total value for the unmatched buyers, the price cancellation even when all agents are matched, the root convention and the example. It found no gap. This is a written review, with no priority or formal verification claim.

OpenAI Codex developed this corollary for Cinna Davis's project.
