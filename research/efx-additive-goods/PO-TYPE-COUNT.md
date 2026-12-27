# Pareto optimality with a guarantee depending only on the number of types

**Theorem.** Suppose a finite inventory of goods has $`k\ge1`$ types. Copies of a given type have the same strictly positive value to each agent, with unrestricted differences across agents and types. For any number $`n\ge1`$ of agents with additive values, a complete Pareto-optimal allocation exists that is $`1/(k+1)`$-EFX. Thus for all observers $`i`$, recipients $`j`$ and $`g\in X_j`$,

```math
(k+1)v_i(X_i)\ge v_i(X_j\setminus\{g\}).
```

There is no common ranking assumption. The bound is independent of the inventory of each type, the number of agents and the ratios of values. [Mahabadi, Ramakrishnan and Tarnawski, Open Problem 1](https://arxiv.org/html/2610.29201v1) asks for a positive absolute constant on all positive additive instances. This theorem does not give one. It also leaves open the exact three-type questions of [Davidiuk et al.](https://arxiv.org/pdf/2601.03438#page=26).

The proof sets the unit price at which a type can support a given number of agents *after integer division*. It then assigns each agent to just one maximizing type. The loss in total price comes entirely from types that serve nobody. The [one-over-n argument](https://github.com/1337isnot1337/solved-conjectures/blob/d74ac409f3e994d3dd8fdf35c98b0530e1f8a578/research/efx-additive-goods/PO-ONE-OVER-N.md) controls the effects of Pareto optimization. We include that last step.

## Prices and recipients

Write $`m_t`$ for the positive multiplicity of type $`t`$, $`v_{it}`$ for one copy's value to $`i`$, and $`m=\sum_t m_t`$. If $`m\le n`$, assign goods to distinct recipients, maximizing the sum of utilities among such assignments. A Pareto improvement has to keep all these recipients positive, so would still give a distinct good to each and would increase the sum. This is exact EFX.

Suppose $`m>n`$. For each type $`t`$, create $`m_t`$ places indexed by $`h=1,\ldots,m_t`$, with nondecreasing thresholds

```math
\theta_{th}=\frac1{\lfloor m_t/h\rfloor}.
```

Minimize over real $`x_i`$ the convex piecewise linear function

```math
\sum_{t,h}\max\Big\{0,\max_i(x_i+\log v_{it}-\log\theta_{th})\Big\}-\sum_i x_i.
```

This function is coercive. For $`M=\max_i x_i`$ tending to positive infinity it is bounded below by $`(m-n)M-O(1)`$. With $`M`$ bounded above and a coordinate tending to negative infinity the nonnegative first sum and the negative of the coordinate sum give divergence. Fix a minimizer and write

```math
u_i=e^{x_i}v_i,\qquad p_t=\max_i u_i(t).
```

Each place strictly below $`p_t`$ must be filled, each strictly above $`p_t`$ must be empty, and one at equality is optional. Only agents with $`u_i(t)=p_t`$ can fill a place for type $`t`$. There is an assignment under these rules giving each agent exactly one place. Indeed, at the minimum the zero subgradient condition gives a fractional assignment. In each maximum, distribute one unit among the active affine functions, counting weight on the constant zero as vacancy. The $`i`$th coordinate condition is that agent $`i`$ gets total weight one. The feasible assignments form a face of the bipartite matching polytope, since the agents and the compulsory places must be covered. Integrality gives the assignment.

Let $`a_t`$ count the recipients of type $`t`$. The place rules give

```math
p_t\ge\theta_{t,a_t}\quad(a_t>0),\qquad
p_t\le\theta_{t,a_t+1}\quad(a_t<m_t).
```

Give each served type's entire inventory to its recipients, with counts differing by at most one. Leave the other types aside. For any recipient $`i`$ put $`t_i`$ equal to her scaled utility in this allocation, which is the total price of her goods. The lower bound on $`p_t`$ ensures $`t_i\ge1`$.

## Prices of the bundles

If $`a_t=m_t`$, each recipient has a singleton. If $`1\le a_t\lt m_t`$, put $`q=\lfloor m_t/(a_t+1)\rfloor\ge1`$. Then $`p_t\le1/q`$ and

```math
m_t\le(a_t+1)(q+1)-1=a_t(q+1)+q.
```

Thus the maximum number of copies received is at most $`q+1+\lceil q/a_t\rceil\le 3q`$. Every nonsingleton bundle has price at most three. Every unserved type has $`p_t\le1/m_t`$, so its total price is at most one. At least one type is served, hence the unused price satisfies

```math
0\le B=\sum_t m_t p_t-\sum_i t_i\le k-1.
```

Let $`C=3`$ when at least two types are served and $`C=2`$ when just one type is served. In the first case $`B\le k-2`$. If every $`t_i`$ then exceeds three, all assigned bundles are singletons, and we divide utilities, prices and thresholds by $`\min_i t_i`$ to make the minimum one. In the second case all recipients of the only served type pay the same per copy. Their counts differ by at most one, so their maximum and minimum thresholds have ratio at most two. Normalize by dividing by the minimum threshold here as well. These divisions never increase unused price, and we have no further need for the place inequalities. After this possible normalization all thresholds are at least one, $`C+B\le k+1`$, and the set of roots $`R=\{i:t_i\le C\}`$ is nonempty. For each nonroot $`i`$ let $`g_i`$ be the distinct singleton initially assigned to her, of price and own scaled utility $`t_i`$.

## Removing the allocation restrictions

Choose one root $`r`$. Among complete allocations meeting $`u_i(X_i)\ge t_i`$ for every agent, maximize $`u_r(X_r)`$, then maximize the sum of scaled utilities. Feasibility follows by assigning any unserved goods arbitrarily. The result is Pareto optimal, since a Pareto improvement would remain feasible and improve the first or second objective.

Draw an arrow from each nonroot $`i`$ to the final holder of $`g_i`$. Put $`e_j=p(X_j)-t_j\ge0`$, where $`p`$ sums prices. The $`e_j`$ sum to $`B`$. On an arrow $`i\to j`$ we have $`t_i\le t_j+e_j`$. Along a path ending at any root this telescopes, including $`e_i`$ at the starting vertex, to

```math
p(X_i)\le C+B\le k+1.
```

There are no repeated vertices on such a path. This includes the path of length zero for any root.

Consider the set of agents whose arrows eventually enter cycles. Each original singleton of an agent in the set stays inside, and no original singleton of a nonroot outside can enter it. If any extra goods were there, one could restore all the original singletons in the set and give all its extra goods to $`r`$. This would keep the thresholds and strictly improve the first objective by positivity. Consequently exactly one good per agent is available there, and all agents need a positive utility. Each such bundle is a singleton.

Every final nonsingleton has price at most $`k+1`$, bounding every observer's scaled value. Each observer receives at least one in her own scale, and removing the only good from a singleton leaves value zero. This proves the theorem.

## Scope and review, 27 December 2026

Two other OpenAI Codex sessions reviewed the written proof. The initial version at SHA-256 `521a6127486b2277c70c9e1962e6b1afed437f0dd012c15d63381ddc76a867b0` gave the denominator $`k+2`$. One reviewer contributed the normalization for a single served type. Both checked the improved version at SHA-256 `782e28ff5135d348ca5b14131807b13276d4d145e8997cac6063fc6707574159`. They found no mathematical gap. Their review covered the pricing function, the matching with compulsory places, rounding the counts, the price budget, and the removal of assignment restrictions. This copy adds the review and formats the mathematics.

The [two-type theorem](https://arxiv.org/abs/2601.03438) gives exact EFX with Pareto optimality in that case. Our estimate is aimed at arbitrarily many types and agents. The [four-agent Pareto obstruction](https://arxiv.org/abs/2610.29201) addresses much higher factors. Searches for simultaneous EFX and Pareto guarantees by number of goods types, by positive value classes, by the posing authors and by their paper identifiers found no earlier proof of the bound stated here. This bounded search does not establish priority. This is a written existence proof with no runtime or formal verification claim.

OpenAI Codex developed the argument for Cinna Davis's project.
