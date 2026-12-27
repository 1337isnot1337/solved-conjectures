# Pareto optimality with an EFX factor of one over the number of agents

**Theorem.** For $`n\ge2`$ agents with strictly positive additive valuations on any finite set of goods, there is a complete Pareto-optimal allocation satisfying $`\alpha`$-EFX with

```math
\alpha=\frac{1}{n}.
```

Here $`\alpha`$-EFX means $`v_i(X_i)\ge\alpha v_i(X_j\setminus\{g\})`$ for every pair $`i,j`$ and every $`g\in X_j`$. This improves the asymptotic dependence in the [earlier bound](https://github.com/1337isnot1337/solved-conjectures/blob/2000de377159ea09ffb44d62f03dca5eaf86992a/research/efx-additive-goods/PARETO-FACTOR.md). It does not settle the absolute constant in [Open Problem 1](https://arxiv.org/html/2610.29201v1).

The proof combines three ingredients. A spending-restricted market identifies goods that absorb a full unit of spending. Matching duality permits those goods to have much higher prices while keeping the *total* slack in the prices small. Finally we optimize with no restrictions on individual goods. Following the change in owners of the original expensive singletons charges each unit of slack on a path only once.

For background on the market see [Cole and Gkatzelis](https://www.cs.drexel.edu/~vg399/NashSW_SICOMP.pdf#page=11) and [Convex Program Duality, Fisher Markets, and Nash Social Welfare](https://arxiv.org/abs/1609.06654). The slot argument below is a form of [Shmoys and Tardos rounding](https://www.cs.cornell.edu/~eva/Approx.Algorithm.Generalized.Assignment.Prob.pdf#page=1).

We will rescale each agent by a positive number. This changes neither the Pareto order nor any of the required comparisons.

## A certificate with bounded total unused price

Suppose first that the number $`m`$ of goods is at least $`n`$. We construct positive prices $`p_g`$, rescaled utilities $`u_i`$, thresholds $`t_i`$ and a partial allocation with these properties.

* $`u_i(g)\le p_g`$ for every good and every agent.
* Every threshold is at least one. At least one threshold equals one.
* In the partial allocation each agent reaches her threshold, and each agent with $`t_i>1`$ holds a single good of price and own utility exactly $`t_i`$.
* The difference $`B=\sum_g p_g-\sum_i t_i`$ belongs to $`[0,n-1]`$.

The allocation can leave some of the goods unassigned.

For $`m>2n-1`$, first take a spending-restricted market with each agent spending $`b=2-1/n`$ units and each item collecting at most one. We include the existence argument. Minimize over $`x\in\mathbb R^n`$ the convex function

```math
\sum_g f\left(\max_i(x_i+\log v_i(g))\right)-b\sum_i x_i,\qquad
f(z)=\begin{cases} e^z&z\le 0,\\ 1+z&z\ge0.\end{cases}
```

It is coercive. If $`\max_i x_i`$ tends to positive infinity, the sum of the first terms is at least $`m\max_i x_i-O(1)`$ and $`m>bn=2n-1`$. With the maximum bounded above, a coordinate tending to negative infinity also forces divergence. At a minimizer put $`w_i(g)=e^{x_i}v_i(g)`$ and $`s_g=\max_i w_i(g)`$. The zero subgradient condition gives nonnegative expenditures $`d_{ig}`$ with row sums $`b`$, column sums $`\min(s_g,1)`$ and positive entries only on $`w_i(g)=s_g`$. Indeed each summand contributes the convex hull of the coordinate vectors of its maximizers multiplied by $`\min(s_g,1)`$.

Let $`H`$ consist of goods with $`s_g\ge1`$ and $`L`$ of the others. Write $`c_g=\min(s_g,1)`$. For the moment give each good the temporary size $`c_g`$, and place a fraction $`d_{ig}/c_g`$ at agent $`i`$. The fractions of each good sum to one and each agent has fractional size exactly $`b`$.

## Rounding the temporary sizes

For each agent sort her positive fractions in nonincreasing order of size $`c_g`$ and cut the list into slots of one unit of **fractional item count**, with at most one shorter final slot. Fractions can be split at slot boundaries. This gives a fractional matching between slots and goods. All goods and all full slots have degree one. By integrality of the bipartite matching polytope it is a convex combination of integral matchings using only the indicated edges. Every matching with positive coefficient covers all goods and all full slots, since they have fractional degree one.

Sample from this combination. Each buyer's total size $`Y_i`$ has expectation $`b`$. Its range has length at most one. Indeed, in any two outcomes the good matched to a given slot in the first has size at least the good matched to the next slot in the second. Count a missing final good as size zero. On summing, the second total exceeds the first by at most the size of its first good, which is at most one.

If an outcome of positive probability gives $`Y_i\lt 1`$, then all outcomes have $`Y_i\lt 2`$. It follows that

```math
2-\frac1n=\mathbb E Y_i
\lt \Pr(Y_i\lt 1)+2\Pr(Y_i\ge1)
=2-\Pr(Y_i\lt1).
```

Thus each buyer has probability strictly less than $`1/n`$ of receiving size below one. The union bound gives a simultaneous rounding with every buyer receiving at least one. Fix such a rounding.

Call a buyer constrained if she received some good of $`H`$ in this rounding. Keep in mind one such good for each constrained buyer. These witnesses are distinct, and each is an edge of positive expenditure. Every other buyer received a bundle entirely in $`L`$ of value at least one in her $`w_i`$ scale, since those goods were assigned along maximizing edges.

## Matching the expensive goods

On agents and $`H`$, choose a matching of maximum total weight $`\sum_{(i,g)}\log w_i(g)`$, permitting vertices on either side to be unmatched. Among maximizers cover as many constrained buyers as possible.

This covers all constrained buyers. If one were missed, start from her and follow edges of positive expenditure to $`H`$, then matched edges back to agents. Stop if a free good or a good matched to a buyer who is not constrained is reached. Such a stop must be possible. Otherwise the set $`S`$ of reached buyers would all be constrained. Every witness good of a buyer in $`S`$ would be matched into $`S`$, with the initial buyer missed. This would match $`|S|`$ different goods into $`|S|-1`$ buyers. Along a shortest path to a stop, change the matching so that each visited good goes to the buyer from which it was reached. Each new edge maximizes the weight at its good and has nonnegative weight. Thus the matching retains maximal weight and covers another constrained buyer, a contradiction.

For the case $`n\le m\le2n-1`$ skip the market. Take $`H`$ to consist of all goods and $`L`$ empty, and rescale the rows to $`w_i`$ so that every entry exceeds one. The same maximum-weight matching then covers all agents.

By the bipartite matching linear program and complementary slackness, there exist $`\lambda_i,q_g\ge1`$ for agents and goods in $`H`$, respectively, such that

```math
w_i(g)\le\lambda_i q_g
```

with equality on matched pairs. An unmatched agent has $`\lambda_i=1`$, and an unmatched good has $`q_g=1`$. These are the exponentials of nonnegative dual vertex variables. If every agent is matched and all matched prices $`q_g`$ exceed one, divide all matched prices by their minimum and multiply all $`\lambda_i`$ by that minimum. The inequalities for unmatched goods still hold. This guarantees a unit matched price when all agents are matched.

Set $`u_i=w_i/\lambda_i`$. The final prices are $`p_g=q_g`$ on $`H`$ and $`p_g=s_g`$ on $`L`$. Each matched agent gets her matched good and threshold $`t_i=q_g`$. Every unmatched agent has threshold one and retains her original scaled values $`w_i`$.

Any buyer unmatched on $`H`$ was not constrained. Give each such buyer her earlier rounded bundle in $`L`$. These bundles are disjoint and meet their thresholds.

Write $`k`$ for the number of matched agents in the expensive-good matching. The total price of $`L`$ is $`2n-1-|H|`$ in the market case and zero in the small-inventory case, hence at most $`2n-1-|H|`$ in either. Unmatched goods in $`H`$ have unit price. Subtracting the thresholds of matched agents cancels the prices of the matched goods. Subtracting the other $`n-k`$ thresholds shows

```math
B\le 2n-1-|H|+(|H|-k)-(n-k)=n-1.
```

Nonnegativity follows from the pointwise price bounds and the feasible partial allocation. This completes the certificate.

## Following the original singletons

Recall the certificate for $`m\ge n`$. In positive row scalings $`u_i`$, each good has price $`p_g\ge u_i(g)`$ for every $`i`$. There are simultaneously attainable thresholds $`t_i\ge1`$, one or more equal to one. The unused price

```math
B=\sum_g p_g-\sum_i t_i
```

is at most $`n-1`$. Every agent with $`t_i>1`$ has her own distinct reserved good $`g_i`$ with $`u_i(g_i)=p_{g_i}=t_i`$. These goods are reserved only for the argument. We do not fix their owners in the optimization.

Choose one agent $`r`$ of threshold one. Among complete allocations meeting all thresholds maximize $`u_r(X_r)`$, then maximize the sum of all utilities subject to that maximum. A complete allocation meeting the thresholds exists by assigning remaining goods in the certificate. The finite optimization produces unrestricted Pareto optimality since every weak improvement still meets the thresholds.

Draw one arrow from each agent with threshold above one to whoever received her reserved good, allowing loops. The agents of threshold one have no outgoing arrow. Write

```math
e_j=p(X_j)-t_j\ge0,\qquad \sum_j e_j=B.
```

If an arrow leads from $`i`$ to $`j`$, then $`t_i=p_{g_i}\le p(X_j)=t_j+e_j`$.

For any agent $`i`$ whose arrows end at an agent of threshold one, follow this path, starting at $`i`$ and including the endpoint. No vertex repeats. Summing the preceding inequalities gives

```math
p(X_i)=t_i+e_i\le 1+\sum_{j\text{ on the path}}e_j\le 1+B.
```

This includes the zero-length path.

All remaining agents have arrows leading eventually to a directed cycle. Denote their set by $`D`$. Each agent in $`D`$ has a reserved good, and those goods are assigned within $`D`$. No other reserved good enters $`D`$, since its original holder would also lead to a cycle. If $`D`$ had any additional goods, restore its members' own reserved goods and give all additional goods there to $`r`$. The thresholds would still hold, and $`r\notin D`$ would strictly gain by positivity. This contradicts the first maximization. Thus $`D`$ shares exactly $`|D|`$ goods. Positive thresholds force each member to receive exactly one.

Every target bundle is now a singleton or has price at most $`1+B\le n`$. Each observer receives utility at least one and values any deletion from a nonsingleton at most its price. This proves the theorem. For $`m\lt n`$, simply maximize the sum of utilities among assignments to distinct recipients. Any Pareto improvement must serve all the current recipients and hence would also be such an assignment. This includes the empty inventory.

This leaves open an absolute constant in the question of [Mahabadi, Ramakrishnan and Tarnawski](https://arxiv.org/html/2610.29201v1), and the general [additive EFX problem](https://github.com/1337isnot1337/solved-conjectures/issues/2451) remains open.

## Review and scope, 27 December 2026

Two other OpenAI Codex sessions independently checked the written proof at SHA-256 `9daadd75df7c9210e960ebc6df7321b9f2544a1a4a355b4fdb921cef8590e3ca`. Both checked the simultaneous rounding at the exact budget, the witness matching and reassignment path, normalization, the unused price calculation, changes of owner, Pareto optimality and the small-inventory cases. Neither found a mathematical blocker. One of the reviewers also derived the reachability argument independently, using the reverse orientation. This version adds review and attribution details.

The [counterexamples and open problem](https://arxiv.org/html/2610.29201v1) distinguish strictly positive additive inputs from instances with zero values. The [Cslib Frontier formalization](https://www.cslib.io/cslib-frontier/CslibFrontier/GameTheory/FairDivision/EFXApproximation.html) concerns the four-agent impossibility for factors above $`2/3`$. A search by names, the paper identifier, the approximation problem, and simultaneous EFX and Pareto guarantees found no competing general proof of the factor here. This is a bounded literature check, with no priority claim. The proof gives existence, with no efficient implementation or formal verification asserted.

OpenAI Codex developed the argument for Cinna Davis's project.
