# A 0.8169 upper bound for online bipartite matching in random vertex order

**Lean status:** partial. [Lean checks the optimal policy for nested hidden sets](FORMALIZATION.md); the bounds are not formalized. Written proof with integer certificates and an [internal review and correction](audit.md#publication-review-and-correction-15-december-2026-utc) by a second AI worker. No external refereeing.

**Partial theorem, 14 December 2026.** For unweighted online bipartite matching on a fixed graph with one side arriving in uniformly random order, the supremum competitive ratio is at most $0.8169$. In fact the bound below is strictly smaller. It holds even for balanced graphs. We also give an [exact optimal policy for nested hidden sets](policy.md). The [bounded-degree and information extension](information.md) keeps the 0.8169 bound when every arrival has at most 256 neighbors and the algorithm receives sublinear advice.

The [perfect-matching theorem](perfect.md) gives a separate high-probability bound for every sufficiently large size. Even with linear advice at an explicit small rate, some fixed graph with a perfect matching, degrees bounded on both sides and logarithmic girth makes reaching $0.81689$ exponentially unlikely.

[ProofAtlas importance rank 499](https://www.proofatlas.ai/open-problems/#problem-strictly-greater-than-1-1-e-competitiveness-in-online-bipartite-matching-with-random-arrivals) · [Issue 2442](https://github.com/1337isnot1337/solved-conjectures/issues/2442) · [Integer certificate and proof](bounds.md) · [Sources and checks](audit.md)

## Model and prior results

The offline labels are known. Each arrival reveals its neighbors and may be matched irrevocably to one unused neighbor. For a graph of positive matching number the ratio is the expected matching size divided by the maximum matching size. The expectation includes both the order and the policy's coins. ProofAtlas asks for the supremum, over policies, of the infimum over graphs. Its short title mentions beating $1-1/e$, which was already known. **The supremum remains undetermined.**

[Chierichetti, Giacchini, Panconesi and Vattani](https://doi.org/10.4230/LIPIcs.ICALP.2025.58) gave the upper bound $1-\exp(1-e)$, about $0.820626$. [Dütting, Feldman and Molina](https://arxiv.org/abs/2610.19866) (DFM) prove optimality of that constant for known Poisson laws and a strict separation for unknown laws. Their Theorem 6.1 uses a single hidden set and universal requests. Their introduction reports a numerical estimate near $0.816$. Our bound quantifies the separation and is **above** that numerical estimate. We use their offline equality, Theorem 3.1.

## Three pools

Take $n$ divisible by 100. Uniformly permute the offline labels into three strata of sizes $an,bn,cn$, where

```math
 a=0.90,\qquad b=0.06,\qquad c=0.04,\qquad \ell=a+b.
```

Call the strata $A,B,C$. Conditional on this permutation generate $n$ independent requests. The following polynomials encode probabilities per arrival of the request types, with degree equal to the number of draws.

```math
\begin{aligned}
10^6 F(x)&=452771 x^2+123818 x^3+145213 x^4+57887 x^8+57057 x^9,
\\ 10^6 G(x)&=5670 x^{20}+79815 x^{21}+25138 x^{22},
\\ p&=1-F(1)-G(1)=52631/10^6.
\end{aligned}
```

* For a term of $F$, draw that many neighbors independently and uniformly with replacement from $A$.
* For a term of $G$, use $A\cup B$ instead.
* With probability $p$, offer every label.

A repeated draw gives only one edge. Give the policy the type and draw count on each arrival. The [policy theorem](policy.md) applies after conditioning on any schedule. It allows us to analyze the optimum using uniform tie breaking. At a universal request, prefer free labels unseen by either smaller pool. At a $G$ request, prefer free neighbors unseen by $F$. At an $F$ request, all current neighbors tie.

After generating the graph, sending its online vertices in uniformly random order has the same request law as taking the samples in sequence. Even the names of the online vertices in order are independent of that sequence and of the hidden permutation. Thus an upper bound on expected policy size divided by expected optimum under this experiment bounds every policy's worst fixed-graph ratio, by averaging with weights proportional to the offline optimum. The same experiment also bounds the unknown i.i.d. model by averaging over the hidden permutation alone.

## The online limit

Scale time by $n$. Write $z$ for the matched fraction of all labels, and $y,w$ for the fractions matched **within** $B,C$ respectively. Put

```math
 d=F'(1)/a,\qquad e_0=G'(1)/\ell,\qquad
 M(t)=b+a\exp(-dt),\qquad U(t)=c+M(t)\exp(-e_0t).
```

Here $M$ measures labels inside the middle pool unseen by $F$ and $U$ measures all labels unseen by both $F$ and $G$. Define $Q(r)=(G(1)-G(1-r))/r$ for $r>0$, extended at zero by continuity.

**Limit equations.** Start all three functions at zero. Up to time one they satisfy

```math
\begin{aligned}
 w' &=p/U,
 \\ y' &=\frac{p}{M+c\exp(e_0t)}
       +\frac{1-y}{\ell}Q\left(\frac{M(1-y)}{\ell}\right),
 \\ z' &=1-F\left(\frac{z-by-cw}{a}\right)
          -G\left(\frac{z-cw}{\ell}\right).
\end{aligned}
```

In particular the optimal expected matched fraction converges to $z(1)$. To avoid any issue at exhaustion, for the deterministic equations clip the arguments of $F,G,Q$ to $[0,1]$. The functions are Lipschitz since $Q$ is a polynomial and $U,M$ stay positive. All three solutions are nondecreasing. The [integer estimates](bounds.md) give $w(1)<0.51$, $y(1)<0.56$, $z(1)<0.817$. The stochastic derivation below also shows that clipping has no effect along the limit.

### Exposure counts and free labels

Let $n$ be the size parameter. The error $o(1)$ is uniform over the $n+1$ time points with probability tending to one. Until deriving the limit use $z,y,w$ for the actual current fractions.

Let $D$ be the labels of $A\cup B$ unseen by $F$, and $E$ the labels of all three strata unseen by either $F$ or $G$. Let $R$ denote the free labels. Then

```math
 |D|/n=M+o(1),\qquad |E|/n=U+o(1).
```

Indeed, conditional on the partition the per-request probability of hitting a particular label of $A$ via $F$ is $d/n+O(n^{-2})$. For a label in $A\cup B$ the analogous $G$ probability is $e_0/n+O(n^{-2})$. The two types are mutually exclusive, giving the stated exponential survival probabilities after $nt$ requests. Changing a single request affects either count by at most 44, so the bounded differences inequality and a union bound apply. Universal requests do not count as exposures here.

Two further symmetries are essential. Condition on the history of requests, decisions and independent coins, without revealing the partition. The set $C$ is uniform among subsets of $E$ of size $cn$. Indeed every admissible partition has the same likelihood, and any permutation of $E$ preserves the constraints. Conditional also on $A\cup B$, the set $B$ is uniform among subsets of $D$ of size $bn$, by the same reasoning. In particular $E\setminus C\subseteq D$ is fixed under this second conditioning. Hypergeometric concentration, applied at each time with a union bound, now gives

```math
\begin{aligned}
 |E\cap R|/n &= U(1-w)+o(1),
 \\ |D\cap R|/n &= M(1-y)+o(1),
 \\ |B\cap E\cap R|/n &= b\exp(-e_0t)(1-w)+o(1).
\end{aligned}
```

For the last line, subtract $c(1-w)$ from the first line to count free labels of $E\setminus C$. Multiply by $b/M$ using the second conditioning. No independence between availability and exposure is assumed.

### Drifts and convergence

Stop at the first step with $w\ge 0.8$ or $y\ge 0.8$. Before stopping, all the free sets used as denominators below have size bounded below by a fixed positive multiple of $n$ on the concentration event. For the drift only, condition on the full partition and past, leaving fresh request randomness and tie coins.

* A universal request takes a uniform free member of $E$. The probabilities of using $C$ and $B$ are $c/U+o(1)$ and $b\exp(-e_0t)/U+o(1)$ respectively.
* A $G$ request of degree $j$ has a preferred option with probability $1-(1-r)^j+o(1)$ where $r=M(1-y)/\ell$. Conditional on this event the selected label is uniform on $D\cap R$ by permutation symmetry of the draws and the tie rule. Its probability of belonging to $B$ is $b/M+o(1)$. With no preferred option it cannot use $B$. After dividing by $b$ to express the matched fraction within $B$, the contribution of these requests to its drift is therefore $(G(1)-G(1-r))/M=(1-y)Q(r)/\ell$ up to $o(1)$. An $F$ request uses neither $B$ nor $C$.
* The failure probabilities for a request of degree $j$ from the two smaller pools are exactly the $`j`$th powers of $(z-by-cw)/a$ and $(z-cw)/\ell$ respectively. Universal requests succeed before stopping.

Dividing the expected increments by $1/n$ and using the within-stratum normalizations gives the displayed drifts up to $o(1)$. The stopped increments are bounded by $1/(cn)$. Their centered partial sums are uniformly $o(1)$ in probability by the martingale maximal inequality, since the total second moment of the differences is $O(1/n)$. Summing the drift errors up to stopping costs $o(1)$ in probability. The deterministic Euler local errors sum to $O(1/n)$ by Lipschitz continuity. Thus the running maximum discrepancy up to step $j$ before or at stopping is bounded by an $o(1)$ term in probability plus $L/n$ times the sum of the earlier discrepancies, for a fixed Lipschitz constant $L$. Iteration costs at most $\exp(L)$. The certified endpoint bounds keep the deterministic trajectory away from both stopping thresholds, so the probability of stopping tends to zero. This proves convergence in probability. Boundedness gives convergence of the expected fractions.

## The offline comparison

Let $\Psi(x)=x+(1-x)\log(1-x)$ on $[0,1]$, continuously extended. Define

```math
 \delta=\max_{0\le x,y\le1}
 \left\{F(x)+G\left(\frac{ax+by}{\ell}\right)-a\Psi(x)-b\Psi(y)\right\}.
```

The expected maximum matching size divided by $n$ tends to $1-\delta$.

To prove this, fix the hidden partition and first take a Poisson number of requests of mean $n$. The resulting neighborhood counts are independent Poisson variables with the specified means. [DFM, Theorem 3.1 and the exponential deficiency formula](https://arxiv.org/pdf/2610.19866#page=17) identify the expected maximum matching size with the expected offline allocation value for independent mean-one exponential demands $Z_i$ on the labels and divisible neighborhood capacities equal to the Poisson means. By a flow cut this value on a realized demand vector is

```math
 n-\max_{T\subseteq [n]}
 \left(\text{capacity of requests contained in }T-\sum_{i\in T}Z_i\right).
```

Indeed for any set of request nodes on the source side of a finite cut, all their neighbors must be on that side. For fixed labels $T$ on the source side one can therefore include every request node whose neighborhood is contained in $T$.

For a proper $T$, taking fractions $x,y$ of the two inner strata gives contained capacity $n(F(x)+G((ax+by)/\ell))$. A maximizing proper set can omit $C$ entirely and take the cheapest labels at the two specified counts. For $T$ equal to the full set the normalized excess tends to zero in mean absolute value by the law of large numbers and finite variance.

For $m$ exponential demands the sum of the smallest $\lfloor mx\rfloor$ divided by $m$ converges uniformly in $x$ to $`\int_0^x -\log(1-u)\,du=\Psi(x)`$. For instance first cap the demands at $K$. The lower partial sum for $j$ entries equals the integral over $[0,K]$ of $`(j-\#\{i:Z_i\le t\})_+`$. After normalization the expected absolute CDF error at each $t$ is at most $1/(2\sqrt m)$, giving uniform convergence in mean after integration. Removing the cap costs at most the mean excess $\exp(-K)$ in expectation for both empirical and limiting sums. The continuous maximum is approximated by the two count grids since their mesh vanishes. This proves the claim for Poisson counts. Coupling to exactly $n$ requests costs at most the expected absolute count difference, at most $\sqrt n$, by adding or removing requests at the end.

## Conclusion

The [certificate](bounds.md) gives

```math
 \frac{z(1)}{1-\delta}
 \le \frac{408401948710570}{499974815724577}
 \lt 0.8169.
```

This is an upper bound for every policy in the original model, including policies tailored to the order $n$. The exact finite optimality of the cap rule only holds under the indicated prior. A matching guarantee against general graphs is still missing.
