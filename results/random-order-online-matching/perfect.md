# Hard graphs with perfect matchings and logarithmic girth

[Model and three pools](README.md) · [Policy](policy.md) · [Concentration](information.md) · [Integer estimates](bounds.md) · [Additional certificate](check_perfect.py)

**Theorem.** Fix any randomized online policy, which may receive up to $\lfloor m/10^{13}\rfloor$ bits of advice. For each sufficiently large $m$ there exists a fixed bipartite graph with the following properties.

* There are $m$ vertices on each side and a perfect matching.
* The maximum degrees on the arriving and offline sides are at most 1024 and 192 respectively. The girth is at least $(\log m)/20$, with natural logarithms.
* Under uniform vertex order on the arriving side, the probability of matching at least $0.81689m$ vertices is at most $\exp(-m/10^{13})$. This holds even for the event that **some** advice string succeeds, using the policy's random tape.

The policy may know all these structural promises. In particular its expected competitive ratio on such graphs cannot uniformly exceed $0.81689$ in the limit, even with sublinear advice. For [ProofAtlas 499](https://www.proofatlas.ai/open-problems/#problem-strictly-greater-than-1-1-e-competitiveness-in-online-bipartite-matching-with-random-arrivals) the main point is that a hard distribution can be made perfect and locally acyclic. The [earlier constant for unrestricted graphs](README.md#conclusion) is slightly sharper. A matching positive guarantee is open.

## Modify the pool law

Begin with the [three-pool experiment](README.md#three-pools) at size $n$, a multiple of 100. Change the inner polynomial to

```math
 F_0(x)=F(x)-\frac{2772}{10^6}x^2(1-x)^2.
```

This moves equal masses from degrees 2 and 4 to degree 3. It preserves the total and first moment. Keep $G$ and $p$ unchanged. The **reference** law uses universal requests with probability $p$. In the **sampled** law these requests independently draw 1024 times with replacement from all labels, keeping distinct neighbors. Name all vertices before taking a uniform order, independently of the graph generation.

Run `python3 -O -B results/random-order-online-matching/check_perfect.py` from the repository root. This uses the [original certificate](certificate.py) for the online estimate with the new polynomial. The estimates and the proof below use exact integer comparisons. The experiments that suggested the coefficients play no role in the inequalities.

## Tail bound before trimming

Write $T$ for the reference cap score using independent uniform tie orders. The [limit derivation](README.md#the-online-limit) and [one-sided estimates](bounds.md) apply verbatim with $F_0$. The bounds on $y,w$ are unchanged and

```math
 \lim_{n\to\infty}\frac{\mathbb E T}{n}
 \le 0.81686618524717.
```

For any fixed policy without advice on the sampled law, its score $X$ is stochastically dominated by $T$. Indeed, [simulate each sample on a universal request](information.md#from-expectations-to-distributions) and apply the cap comparison for threshold utilities, conditional on the schedule and online names. Average over both.

We need an unconditional tail at the scale of the unconditional mean. Fix the partition and generate each reference request, including its **class** and tie order, independently. Changing one of these inputs changes at most 44 cap histories outside the changed step. A universal request changes no cap. The [list deletion argument](information.md#concentration-of-the-reference-score) thus still bounds the change in $T$ by 45. By symmetry its conditional mean is independent of the partition. Bounded differences and domination give

```math
 \Pr(X\ge\mathbb E T+tn)\le\exp(-2t^2 n/45^2),\qquad t>0.
```

## The two smaller pools have zero limiting deficit

Recall $\Psi(x)=x+(1-x)\log(1-x)$, continuously extended to $1$. We claim for $0\le x,y\le1$ that

```math
 F_0(x)+G(q)\le a\Psi(x)+b\Psi(y),
 \qquad q=(ax+by)/\ell.
```

For $x\le1/16$ one has $q\le 1/8$. Thus $G(q)\le 8^{-18}(x^2+y^2)$ since all its degrees are at least 20 and $q^2\le x^2+y^2$. The certificate verifies that the quadratic coefficient of $F_0$ plus $8^{-18}$ is at most $a/2$, and that its cubic coefficient plus one sixteenth the sum of the higher coefficients is at most $a/6$. Use $8^{-18}\le b/2$ and $\Psi(x)\ge x^2/2+x^3/6$ from its power series.

For the rest, subdivide the unit square in coordinates $\sqrt{1-x},\sqrt{1-y}$ into dyadic squares. At side $1/d$ these correspond to rectangles of the [original grid](bounds.md#offline-deficit) with $N=d$. Compute upper bounds on left minus right at the four corners by the same rational logarithm and monomial bounds. If the largest plus $9\ell/(8d^2)$ is nonpositive, bilinear interpolation in the original coordinates $x,y$ proves the inequality on that rectangle. Otherwise subdivide in both coordinates. The checker starts at the whole square and stops only by this comparison or the argument for small $x$. It terminates successfully with 1,741 terminal rectangles and 1,992 distinct evaluated corners.

## The sampled law has tiny limiting deficit

Apply the [offline comparison](README.md#the-offline-comparison) using Dütting, Feldman and Molina, [Theorem 3.1](https://arxiv.org/pdf/2610.19866v1#page=11), conditional on the partition. With fraction $v$ of the third stratum included, put $u=1-ax-by-cv$. The limiting expected fraction unmatched by an offline optimum is the maximum of

```math
 F_0(x)+G(q)+p(1-u)^{1024}-a\Psi(x)-b\Psi(y)-c\Psi(v).
```

We bound this by $10^{-17}$.

* On $[0,0.0005]$, convexity of $\Psi$ and $F_0(1)+G(1)=1-p$ give the upper bound $u(1-\log u)-p(1-(1-u)^{1024})$, interpreted continuously at zero. The subtracted term is concave and is at least $41u$ at the right endpoint, hence throughout. The resulting bound has maximum $\exp(-41)\lt10^{-17}$.
* For consecutive endpoints $l,r$ in $0.0005,0.002,0.010,0.036$, use $v\ge1-r/c$ and $p(1-l)^{1024}\le c\Psi(1-r/c)$ on the interval. Combine this with the two-pool inequality.
* For $u\ge0.036$, the last positive term alone is less than $10^{-17}$ and the two-pool inequality still applies.

The endpoint comparisons use the same upper logarithm estimate and positive partial sums for exponentials.

## Trim independently of the arrival order

Let $\rho=10^{-15}$. Choose $n$ as the least multiple of 100 at least $m/(1-\rho)$. Then $\rho\le(n-m)/n\le2\rho$ for all sufficiently large $m$. Generate the sampled graph before ordering its arrivals. Exclude the following vertices.

* Exclude offline vertices of degree greater than 192. Conditional on the partition, each degree $D$ is a sum of independent indicators of total mean at most $F_0'(1)/a+G'(1)/\ell+1024p\lt60$, by the union bound on hits. Thus $\mathbb E 2^D\le\exp(60)$ and the probability of exclusion is at most $\exp(60)2^{-192}\lt10^{-17}$, using $\log 2>2/3$.
* Exclude one offline vertex of each simple cycle of length less than $(\log n)/20$. For a given potential cycle of length $2r$, each of its $r$ requests must hit two prescribed distinct vertices. Conditional on the partition each pair has probability at most $(1024/(an))^2$, by summing over two draw positions. These events are independent across requests. With at most $n^{2r}$ choices, the expected count is at most $1200^{2r}$. Summing over these lengths gives $o(n)$ since $\log1200\lt8$.

The offline deficiency after exclusions, measured relative to $n$, is at most the original deficiency plus the number excluded. Its expectation is at most $(2\cdot10^{-17}+o(1))n$. By Markov's inequality, with probability at least $1/2$ there is a matching of size $m$ avoiding all exclusions. Call this event good. On this event choose such a matching by a fixed tie rule on names and take the graph **induced** by its endpoints. It satisfies the two degree bounds, girth requirement and perfect-matching promise. Relabel its two sides separately in increasing name order. Conditional on the sampled graph, the induced order of its retained arrivals is uniform. All choices of the retained graph were made before the order was drawn.

## Pay for the two deletion sets

Consider every pair of subsets retaining $m$ names on each side and every possible advice string. For each fixed triple, a legal policy for the untrimmed sampled law skips discarded arrivals, filters every neighborhood to the chosen offline subset and runs the proposed policy on the relabeled observations. Extend the policy arbitrarily and legally on histories inconsistent with its promise. This simulation needs neither the matching nor any future observation. It has exactly the proposed score on the induced input when the promises hold.

For $s=(n-m)/n$ the log of the number of simulations is at most

```math
 2ns(1-\log s)+(m/10^{13}+1)\log 2
 \le 3\cdot10^{-13} n
```

for large $m$. Here $\binom n{n-m}\le(e/s)^{ns}$, the entropy bound increases on our range and $1-\log(2\rho)\lt35$. The extra bit allows variable length.

Use $m\ge(1-2\rho)n$ and the strict certificate comparison

```math
 0.81686618524717 + 23\cdot10^{-6}\lt0.81689(1-2\rho).
```

Thus $0.81689m-\mathbb E T\ge23\cdot10^{-6} n$ for sufficiently large $n$. The tail bound for each fixed simulation is then at most $\exp(-5\cdot10^{-13} n)$. A union bound leaves at most $\exp(-2\cdot10^{-13} n)$. This includes the data-dependent choice of retained vertices on the good event. Conditioning on that event costs a factor at most two. For large $m$ the result is at most $\exp(-m/10^{13})$. Averaging over the retained graphs now gives the asserted fixed graph.

## Verification and scope

This uses the [original source and prior-work audit](audit.md), with further searches for random-order matching under perfect-matching promises, bounded degrees, high girth and advice. Edge arrivals and graphic matroid secretary instances have different information models. I found no matching resolution of the general problem. The audit records an internal review. No formal verification or priority claim. The advice rate and degree constants were chosen for the proof and are not claimed sharp.
