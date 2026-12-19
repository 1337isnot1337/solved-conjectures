# Combining the estimates

**Theorem.** There exists one set of positive integers $`A`$ for which, at every sufficiently large integer $`n`$,

```math
 r_A(n)\asymp \frac{\log n}{(\log\log n)^{1/100}}.
```

Use [the construction](setup.md) and [schedule](schedule.md). Fix the [field and carry choices](fields.md) and the realizations in [the interval and distant estimates](ranks.md). This is possible on a tail by summability. We now choose the independent Bernoulli variables. We use the upper and lower graphs of [nearby stages](near.md), including [their list bound](lists.md), and the graphs of [intermediate gaps](middle.md).

Merge parallel edges and remove loops. The latter cost $`o(g)`$ even if all their variables succeed. In each graph the degree without multiplicity is at most $`2^{h/4}`$ and the largest vertex probability is at most $`2^{-0.49h}`$ eventually. Write $`I_e`$ for the indicator that both ends of an edge are selected, $`p_e=\mathbb E I_e`$, $`w_e`$ for its positive weight and $`b`$ for an upper bound on the weights. Write $`Z=\sum w_e I_e`$ and $`\mu=\mathbb E Z`$. In the nearby graphs we can use $`b=C d^{0.01}`$, and in the intermediate graphs $`b\le D`$.

## 1. An upper tail

We first control collisions between edges that share vertices, using a union bound even over all $`O(X)`$ targets. Put $`K=\lceil d\rceil`$. The number of nonisolated vertices in the deterministic graphs is at most $`2^{O(j)}`$, for instance by counting low residues and legal corrected indices. A vertex has at least $`K`$ selected neighbors with probability at most $`(2^{h/4}2^{-0.49h})^K`$. The expected number of selected paths on three distinct vertices is at most

```math
 2\mu\cdot 2^{h/4} 2^{-0.49h}\le 2^{-0.2h},
```

since one first selects an edge and then a neighbor of either endpoint. For $`K`$ vertex-disjoint paths the probability of their simultaneous selection factors. Thus the probability of such a collection is at most $`2^{-0.2hK}`$. These estimates are summable after multiplying by $`2^{O(j)}`$, since $`hK/j\to\infty`$.

Outside those failures, remove a maximal family of vertex-disjoint selected three-vertex paths and all edges incident to their vertices. This costs at most $`3K^2 b=o(g)`$ in weight. The remaining selected edges form a matching. For any $`\theta>0`$, the expected sum of

```math
 \prod_{e\in M}(\exp(\theta w_e)-1)
```

over selected matchings $`M`$, including the empty one, is at most $`\exp(\sum_e p_e(\exp(\theta w_e)-1))`$. This follows by independence on a matching and then allowing all edge subsets in the deterministic product. A selected matching of weight $`u`$ contributes at least $`\exp(\theta u)`$ through its submatchings. By convexity the probability of seeing one of weight at least $`u`$ is at most

```math
 \exp\left(\mu\,\frac{\exp(\theta b)-1}{b}-\theta u\right).
```

In the nearby upper union $`\mu=O(g)`$. Take $`\theta=1/b`$ and $`u=C' g`$ for a sufficiently large absolute $`C'`$. The exponent is $`-\Omega(g/b)`$, which pays for the list bound $`\exp(j/d^{0.18})`$ and leaves summable probabilities, since $`g/b\gg j/d^{0.05}`$. In the intermediate union $`\mu\le2^{-cT}`$. Take $`\theta b=cT/4`$ and $`u=g`$. Here $`Tg/b\gg j`$ with ratio tending to infinity, so we can pay for all targets.

## 2. A lower tail

For the nearby lower graph $`\mu\gg g`$. We give the argument for weights explicitly. Let $`\psi(s)=\mathbb E\exp(-sZ)`$. For a fixed edge write $`Z=w_e I_e+N_e+Q_e`$, with $`N_e`$ the weight on other selected edges meeting it. Given $`I_e=1`$ we have

```math
 \mathbb E(N_e\mid I_e=1)\le 2b\,2^{h/4} 2^{-0.49h}=o(b).
```

Under this conditioning the remaining variables are independent. The two decreasing functions $`\exp(-sN_e)`$ and $`\exp(-sQ_e)`$ have nonnegative covariance, by conditioning successively on independent binary variables. Moreover $`Q_e`$ is independent of $`I_e`$ and $`\mathbb E\exp(-sQ_e)\ge\psi(s)`$. Using $`\exp(-x)\ge1-x`$ we obtain, for $`0\le s\le1/(4b)`$,

```math
 -\psi'(s)=\sum_e w_e\mathbb E(I_e\exp(-sZ))
 \ge e^{-1/4}(1-o(1))\mu\psi(s)\ge\tfrac23\mu\psi(s).
```

Integration and Markov's inequality show that $`Z<\mu/3`$ has probability at most $`\exp(-\mu/(12b))`$. This again pays for all the nearby graphs with a summable remainder.

## 3. One infinite set

By the first Borel–Cantelli lemma, with probability one only finitely many stages fail these tests. The two upper graphs and the distant bound together give $`O(g)`$ representations with specified largest stage, counting distinct earlier summands in the distant part. The lower graph gives $`\gg g`$ actual ordered representations using just that stage on its inner interval. Part 4 of the construction now applies. Since $`j=\log n+O(1)`$ on the relevant intervals and $`d=(\log j)^{1/4}`$, it gives the stated order. The [same argument with changed parameters](rates.md) permits every fixed exponent strictly between zero and one half. The [construction using large auxiliary powers](guards.md) extends the range to every fixed exponent strictly between zero and one.
