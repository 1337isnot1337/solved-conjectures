# Bounded degrees and advance information

[Random-order matching](README.md) · [Finite policy](policy.md) · [Base certificate](bounds.md) · [Additional rational checks](check_information.py)

**Theorem.** No algorithm achieves a competitive ratio greater than or equal to $0.8169$ on all balanced instances in random vertex order, even when each online vertex has at most **256 neighbors** and the algorithm can receive $o(n)$ bits of advice about the instance and order. Here the graph has $n$ vertices on each side. There is also a bound for a noisy signal of arbitrary length, given below.

This uses a single hidden partition across the entire instance. Even knowing the schedule of request types and the future order of the online names for free does not remove the linear information requirement. In particular an unknown i.i.d. policy given a compressed description of the sampling law needs linear information to reach the stated ratio on this family.

## From expectations to distributions

The [cap comparison](policy.md) works for **every nondecreasing utility of final cardinality**. Include the accumulated number of matches in the state and compare systems with equal counts. When comparing matches, both counts increase by one. When comparing matching to passing, the simulation that omits one later match if necessary has final count at least as large on every path. The comparison after revealing information on an unavailable label still uses the same tie order for every conditioning. The induction is otherwise unchanged. Taking threshold utilities gives stochastic domination by the cap rule. Taking exponential utilities bounds moment generating functions.

Use the original three pools. Change the universal request into 256 independent uniform draws with replacement from all labels. Keep only distinct neighbors. Call the resulting input the bounded input and the original one the reference input. Let $S$ give the entire sequence of classes and sample lengths, together with the ordered online names. For each schedule $s$, let $\mu_s$ be the expected score of the reference cap rule conditional on $S=s$. On the bounded input, any policy without further information can be simulated on the reference input by sampling the 256 draws independently whenever a universal request arrives. The resulting matches are legal. Consequently, conditional on each $s$, its score is stochastically dominated by the reference cap score. Revealing sample multiplicities and the order of draws is harmless, since their likelihood still only imposes cap constraints.

## Concentration of the reference score

Use an independent uniform tie order at every step. Given $s$ and the hidden partition, the samples with their tie orders are independent across requests. By permutation symmetry the mean is the same $\mu_s$ for every partition.

**Bounded differences.** Changing one sample and its tie order changes the reference score by at most 45. Each sample outside the universal class contains at most 22 labels. A universal observation changes no cap. Thus outside a set of at most 44 labels, all cap histories agree. Once the draws and tie orders are fixed, each step has an ordered preference list independent of past decisions. Deleting those labels from the lists in both runs leaves identical lists except possibly at the changed step.

For clarity, deleting one offline label from fixed lists can only decrease the greedy count, by at most one. Initially the larger system has one extra free label. If this changes a choice, the larger system takes that label. The other system either takes a different label, which becomes the new extra free one, or passes, leaving identical free sets and a difference of one match. Similarly, inserting one online list changes the count by zero or one, since using one label now can lose at most one subsequent match. Hence replacing one list changes the count by at most one, by comparison with its deletion. In each of the two runs restoring all deleted offline labels adds between zero and 44 matches. The difference between these two gains has absolute value at most 44.

Expose the independent inputs one at a time. Each increment of the conditional expectation martingale lies conditionally in an interval of length at most 45, by using identical future inputs. Hoeffding's lemma and the preceding stochastic domination give for every $\theta>0$ and any uninformed bounded-input policy with score $X$

```math
 \mathbb E[\exp(\theta(X-\mu_s))\mid S=s]
 \le \exp(45^2 n\theta^2/8).
```

The conditional estimate has been averaged over the hidden partition, using the common mean of the reference rule.

## A quantitative information bound

Let $D$ contain the hidden assignment and all the neighborhood draws in the bounded input. Give the algorithm a signal $J$ before play, allowing arbitrary dependence on $D,S$. Private random bits after this are independent. Public randomness independent of the input may be included in $S$, or included with an advice message in $J$. In nats put $I=I(D;J\mid S)$. Then the informed score satisfies

```math
 \mathbb E X \le \mathbb E\mu_S +45\sqrt{nI/2}.
```

Indeed, let $P$ be the joint law and $P_0$ the law that keeps the schedule and the two conditional marginals given the schedule but makes $D,J$ conditionally independent. Keep the same independent private coins. The relative entropy is exactly $I$. Under $P_0$ the preceding exponential estimate holds by conditioning on $S,J$. If $I$ is finite, Jensen's inequality applied under $P$ to the logarithm of $\exp(\theta(X-\mu_S))/(dP/dP_0)$ gives

```math
 \theta\,\mathbb E_P(X-\mu_S)
 \le I+\log\mathbb E_{P_0}\exp(\theta(X-\mu_S))
 \le I+45^2 n\theta^2/8.
```

Optimizing over $\theta$ proves the claim, taking a limit for $I=0$. For a message in an alphabet of size $2^b$, the information is at most $b\log 2$. This also covers choosing among a subexponential list of policies with knowledge of the future.

## Controlling the offline change

As in the [offline computation](README.md#the-offline-comparison), condition on the partition and use the Poisson–exponential identity, then couple back to exactly $n$ requests. With fractions $x,y,v$ included from $A,B,C$, put $m=ax+by+cv$. All three strata now contribute to the continuous maximum. The normalized limiting deficit is the maximum of

```math
 F(x)+G((ax+by)/\ell)+p m^{256}
 -a\Psi(x)-b\Psi(y)-c\Psi(v).
```

We bound this expression by $1/10000$. Set $u=1-m$.

* For $0\le u\le 0.003$, convexity of $\Psi$ and $F(1)+G(1)=1-p$ bound the expression above by the following expression.

```math
 u(1-\log u)-p(1-(1-u)^{256}),
```

The expression has continuous value zero at $u=0$. The subtracted term is concave in $u$, vanishes at zero and is at least $9.3u$ at $0.003$ by direct integer comparison. Thus the difference is at most $\exp(-9.3)<1/10000$, by maximizing $u(1-9.3-\log u)$. The exponential inequality uses the first 21 terms of the series for $\exp(9.3)$.
* For the four intervals with endpoints $0.003,0.004,0.008,0.016,0.030$, let $l,r$ be consecutive endpoints. We have $v\ge 1-r/c$. On each interval $p(1-l)^{256}\le c\Psi(1-r/c)$, checked by the [rational logarithm bound](bounds.md#offline-deficit). Thus the original deficit estimate $\delta<0.00006$ suffices.
* For $u\ge0.030$, use $p(0.97)^{256}<0.00003$ in addition to the original deficit estimate.

Run `python3 -O -B results/random-order-online-matching/check_information.py` after the [original certificate](certificate.py) to check these comparisons.

## Consequence

By the [online limit](README.md#the-online-limit), $\limsup \mathbb E\mu_S/n\le 0.81680389742114$. With $I=o(n)$ the expected score divided by $n$ has the same upper bound. Dividing by the limiting offline fraction of at least $0.9999$ gives a strict upper bound below $0.8169$. A guarantee on each fixed graph, averaged over its uniform arrival order, would imply the same guarantee after taking expectations over these graphs. This proves the theorem. The argument allows an adviser to see the whole realization, including the order, so it applies as well when advice depends only on the underlying graph or only on the hidden sampling law.

## Scope and related work

The objective is still [ProofAtlas 499](https://www.proofatlas.ai/open-problems/#problem-strictly-greater-than-1-1-e-competitiveness-in-online-bipartite-matching-with-random-arrivals). This strengthens the hard family and does not provide a matching algorithm. [Mikkelsen](https://arxiv.org/abs/1511.05886) gives a general direct product approach to sublinear advice. [Choo et al.](https://arxiv.org/abs/2405.09784) study imperfect advice for online bipartite matching. Here the quantitative information bound uses stochastic domination within one hidden-partition instance, conditional on the full schedule. It uses the original [sources and verification record](audit.md), with further searches for random-order advice, unknown laws, sublinear information, hidden sets and degree bounds. The internal review is recorded in the audit. No separate priority claim or formal verification.
