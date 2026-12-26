# Which samples contain a clique?

OpenAI Codex and Cinna Davis, 26 December 2026

The two-color limit in the [sampling theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/sampling.md) always exists. For one color there can be oscillations. This note gives exact deterministic formulas for both logarithmic limits in terms of a sequence of measures. It also gives bounds in terms of two simpler energies, examples attaining both bounds at once, and the role of the positive lower bound in [Doležal, Hladký and Máthé, Proposition 3.8](https://arxiv.org/pdf/1510.02335v3#page=8). The [sharper finite comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/spread.md) bounds the median sample size to a logarithmic factor.

## Finite thresholds

Fix a symmetric measurable kernel $P:[0,1]^2\to[0,1]$. Sample one color by independent uniform labels and independent edge trials conditional on the labels, as in the [sampling theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/sampling.md). Use the first $n$ vertices of a single infinite sample and denote the clique number by $K_n$. For a nonempty $I\subseteq [t]$, put
```math
 \pi_I(x_I)=\prod_{i\lt j,\ i,j\in I}P(x_i,x_j).
```
Let $\rho_t(P)$ be the infimum of the real numbers $R\ge1$ for which a probability measure $\mu$ on $[0,1]^t$ has **all** its coordinate marginals bounded as measures by
```math
 \mu_I\ \le\ R^{|I|}\pi_I\,\lambda^{|I|}
 \quad(\varnothing\ne I\subseteq[t]),
```
where $\lambda$ is Lebesgue measure. Include the full set, so $\mu$ itself has a density. Set $\rho_t=+\infty$ if no such measure exists. Projection shows that $\rho_t$ is nondecreasing. This definition uses no graph sampled from $P$.

**Proposition.** For $n\ge t$, writing $\rho=\rho_t(P)$, we have
```math
 \Pr(K_n\ge t)\le n/\rho,\qquad
 \Pr(K_n\lt t)\le\exp(t^2\rho/n)-1.
```

For the first bound suppose success has probability $p>0$. On success choose the first ordered injection giving a clique and let $\mu$ be its label law conditional on success. For any $\ell$ specified slots and any measurable set of values, take the union over their at most $n^\ell$ possible images. The labels must be in the set and all internal edges must be present. Thus the marginal density is at most $p^{-1}n^\ell\pi_I\le(n/p)^\ell\pi_I$. This gives $\rho\le n/p$.

For the other direction take any admissible $R$ and density $f$ of $\mu$. For each ordered injection $\sigma$ of the $t$ slots into $[n]$, let $Y_\sigma$ be the label tuple and put
```math
 Z_\sigma=f(Y_\sigma)\mathbf 1_{\{\sigma\text{ gives a clique}\}}/\pi_{[t]}(Y_\sigma)
```
with value zero on a zero denominator. Each weight has mean one. For two injections sharing $\ell$ vertices, the product of their clique probabilities double counts the edge trials on these vertices. Thus in the expectation of $Z_\sigma Z_\tau$ the only denominator remaining is the clique probability on the shared labels. Integrating out the other labels leaves the corresponding two marginal densities in the numerator, with the shared coordinates ordered consistently. Either marginal cancels the denominator at cost at most $R^\ell$, and the other integrates to one. For zero overlap the weights are independent.

For a fixed first injection the fraction of second injections with overlap exactly $\ell$ is at most
```math
 \binom t\ell\frac{(t)_\ell}{(n)_\ell}\le \binom t\ell(t/n)^\ell,
```
by choosing the slots that hit its image. Here $(n)_\ell$ is a falling factorial. The variance of the average of the weights is therefore at most $(1+tR/n)^t-1$. Apply Chebyshev to the event of no clique and let $R$ tend down to $\rho$.

## The two limits

Use natural logarithms and take the reciprocals of $0$ and $+\infty$ to be $+\infty$ and $0$. Almost surely
```math
 \liminf_n\frac{K_n}{\log n}
 =\left(\limsup_t\frac{\log\rho_t(P)}{t}\right)^{-1},\qquad
 \limsup_n\frac{K_n}{\log n}
 =\left(\liminf_t\frac{\log\rho_t(P)}{t}\right)^{-1}.
```
Indeed, if one $\rho_t$ is infinite, the clique number is a.s. bounded. Otherwise let $N_t$ be the first order with a $t$-clique. Each $N_t$ is finite almost surely. The finite bounds applied at $\lfloor\rho_t/t^2\rfloor$ and $\lceil t^4\rho_t\rceil$ show that
```math
 \rho_t/t^2\lt N_t\le\lceil t^4\rho_t\rceil
```
eventually almost surely. The lower-tail probability is at most $t^{-2}$, trivially zero if the floor is below $t$, and the other tail is at most $\exp(1/t^2)-1$. Apply the first Borel–Cantelli lemma. It follows that $\log N_t=\log\rho_t+O(\log t)$. The sample grows one vertex at a time, so $K_n=t$ precisely for $N_t\le n<N_{t+1}$. Taking the two ends of each range proves the identities, also for extended limits.

For the larger of the two homogeneous numbers replace $\rho_t$ by $\min(\rho_t(W),\rho_t(1-W))$. The success bound gains a factor of two by a union bound and the other bound uses the better color. The same argument applies. Thus the [two-color theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/sampling.md) also yields
```math
 \lim_{t\to\infty}\frac{\log\min(\rho_t(W),\rho_t(1-W))}{t}
 =\frac12\min(e(W),e(1-W)).
```
The threshold estimates are uniform in the kernel, while this last passage to the limit uses a fixed kernel.

## Tuple costs and set averages

For clarity define $e_k(a)$ for any nonnegative symmetric cost $a$ by taking the essential infimum of the average of $a(x_i,x_j)$ over the $\binom k2$ unordered pairs of a $k$-tuple, and let $e(a)=\sup_k e_k(a)$. For $a=-\log P$ this is $e(P)$ in the sampling theorem. We specify the argument when using cost notation.

Let
```math
T(a)=\inf_{\lambda(A)>0}\frac{1}{\lambda(A)^2}\int_{A^2}a,\qquad
B(a)=\inf_{\mu\ll\lambda,\ \mu\ \mathrm{probability}}\int a\,d\mu^{\otimes2}.
```
Use the extended nonnegative integral, so zero density contributes zero even where $a=\infty$. Then
```math
e(a)=\sup_{M<\infty,\ M>0}T(a\wedge M)\ \le\ T(a)=B(a).
```
For an interpretation, consider [Doležal, Hladký and Máthé, equations (6), (15) and (16)](https://arxiv.org/pdf/1510.02335v3#page=8). If one extends (6) to nonnegative, possibly infinite costs by this integral convention, the value of $2/\kappa$ is $T$, agreeing with the set formula (16). In contrast, the pointwise expression in (15) gives $\exp(-e)$ for a suitable representative, equivalently the limit of the essential suprema without choosing a representative. Under the positive essential infimum in their individual clique theorem, $a$ is bounded and the two formulas agree.

**Representative.** Set $P=0$ at every bad pair where the dyadic approximate value of $P$ fails to exist or agree with its given value, making the exceptional set symmetric. This changes a null set. Any distinct tuple with positive product now has all pairs typical. Choosing labels in suitably small disjoint dyadic intervals around its coordinates approximates all pair values simultaneously on a set of positive measure by a union bound. Thus each pointwise geometric-mean supremum equals $\exp(-e_k)$. For any other representative it is at least that large, since changing a null set changes the values on a null set of tuples only. Pointwise exceptional tuples could increase a supremum. This is why (15) requires care.

**Truncation.** Sampling iid from any such $\mu$ gives $e_k\le B\le T$ by expectation. For a bounded cost $a\le M$, take a typical near-minimizing $k$-tuple and disjoint equal dyadic intervals around its coordinates. By differentiation the cost on their union is at most $(1-1/k)(e_k+\varepsilon)+M/k$ up to an arbitrarily small error. This proves $T=e$ for bounded costs. For fixed $k$ and finite $s<e_k(a)$, choosing $M>\binom k2s$ gives $e_k(a\wedge M)\ge s$ since even one clipped term suffices. Hence $\sup_M e_k(a\wedge M)=e_k(a)$, and the suprema in $M$ and $k$ commute.

**Sets versus densities.** Given a density $h$ of finite energy, restrict to $`D_j=\{1/j\le h\le j\}`$ and renormalize. The energies converge to the original one by monotone convergence of the numerators and convergence of the masses. On each such $D=D_j$, $a$ is integrable on $D^2$. Put $g=h1_D/j\le1$. In each level-$`m`$ dyadic cell choose a subset of $D$ of measure equal to the integral of $g$ over the cell and call their union $A_m$. Then $1_{A_m}^{\otimes 2}$ and $g^{\otimes 2}$ integrate equally against any fixed dyadic step kernel for large $m$. Approximate $a1_{D^2}$ in $L^1$ by such kernels. Since both products are bounded by one and the masses agree, the normalized set energies converge to that of $h1_D$ after normalization. Thus $T\le B$, with the case $B=\infty$ immediate.

**A sufficient equality condition.** Suppose a countable partition has $a\le C<\infty$ a.e. on every part square, and $`\{a<\infty\}`$ is covered up to null sets by countably many measurable rectangles on each of which $a$ is integrable. Then $T=e$. For a typical near-minimizer choose a covering rectangle per pair. At each vertex intersect its partition part with all the corresponding rectangle sides. Each vertex is a density point of its intersection and each pair a differentiation point of the cost multiplied by its rectangle indicator, by countability. Intersect disjoint equal dyadic intervals with these vertex sets. Their lengths are asymptotically equal, cross averages converge to the prescribed costs and the diagonal contribution is at most $C/k+o(1)$. Let $k$ grow. In particular integrability of the cost together with the diagonal bound suffices. The examples below show that neither hypothesis alone suffices.

## A gap in the absence of a lower bound

Use two equal blocks with normalized circle coordinates. Take $W=1/2$ inside, and $W(x,y)=1_C(x+y)$ across, with circle addition and a closed nowhere dense $C$ of positive Haar measure $p$. Write $b=\log 2$. If $U,V$ are positive-measure subsets on opposite sides in normalized coordinates, $`1_U*1_V`$ is continuous by translation continuity in $L^2$ and has positive integral. It is bounded below by a positive constant on some nonempty open arc. That arc meets $C^c$ in an open subarc. Thus $W=0$ on a positive-measure subset of $U\times V$. A set meeting both blocks in positive measure has infinite energy. Hence $T(-\log W)=b$.

For $s,t\ge1$ the probability of all $st$ cross edges having value one is at least $p^{st}$. Indeed for iid uniform $X_i$, the common-neighborhood measure $`Z=\int\prod_{i\le s}1_C(X_i+y)\,dy`$ has expectation $p^s$, and $\mathbb E Z^t\ge p^{st}$. By balancing the block counts,
```math
e_k(W)=b\,\frac{\binom{\lfloor k/2\rfloor}2+\binom{\lceil k/2\rceil}2}{\binom k2},
\qquad e(W)=b/2 .
```
The lower bound holds for every tuple of the given representative. A null change cannot remove the positive-measure near-optimizers. Thus every version has $\liminf P_k\ge 2^{-1/2}$ in the notation of (15), whereas (16) would require the limit $1/2$. The individual limit from the sampling theorem is $4/b$, compared with $2/b$ from extending (6) by the integral convention. For the complement the same tuple argument uses $C^c$, and now there are balanced small arcs with sums entirely in $C^c$, so $T=e=b/2$ for that color.

**Arbitrarily large gaps for both colors, with no zero probabilities.** Take $r\ge2$ positive-measure blocks, or countably infinitely many. Give each normalized circle coordinates. Again use $1/2$ within blocks and the same $g(x+y)$ across every pair of distinct blocks. Construct $0<g<1$ everywhere so both $-\log g$ and $-\log(1-g)$ have infinite integral on every open arc. Enumerate a countable base of arcs with each repeated infinitely often. At step $j$, inside the current arc choose two disjoint positive-measure compact nowhere dense sets disjoint from all earlier sets. This is possible because any finite union of the preceding sets is nowhere dense. On the first set of measure $m$ put $g=\exp(-1/m)$, and on the second of measure $m'$ put $g=1-\exp(-1/m')$. Put $g=1/2$ elsewhere. Each visit contributes at least one to each relevant arc integral. Disjointness makes all values strictly interior.

The convolution argument now forces $T=b$ for both colors. For either color and any $\varepsilon>0$ the set of circle arguments where its cost is below $\varepsilon$ has positive measure. Choose a density point $z$ and $w$ with $2w=z$. Take all coordinates independently uniform in a small arc of radius $\rho$ around $w$. Each cross sum has density at most $1/(2\rho)$ supported within $2\rho$ of $z$. Its failure probability tends to zero, so a union bound realizes every fixed finite collection of required cross pairs simultaneously on positive measure. For finite $r$, balancing the $k$ counts minimizes the sum of the within-block pair counts. Thus $e=b/r$ for both colors, and $L=2r/b$ by Theorem 1 of the sampling note. For infinitely many blocks put every point in a distinct block, giving $e=0$ for each color and both individual limits infinite. The partition remains admissible in all cases.

## Sharp bounds for one color

The two energies bound the two ends of the possible one-color behavior. For every fixed graphon $P$,
```math
\frac{2}{T(-\log P)}
\le\liminf_n\frac{K_n}{\log n}
\le\limsup_n\frac{K_n}{\log n}
\le\frac{2}{e(P)}
\qquad\text{almost surely}.
```
This is independent of any partition condition. It gives the individual limit whenever $e=T$.

Indeed the full marginal constraint and $\pi_{[t]}\le\exp(-\binom t2e_t)$ a.e. imply $\log\rho_t\ge(t-1)e_t/2$. For the other direction suppose $T<\infty$. Fix $\gamma,\delta>0$. Write $a=-\log P$. Choose a bounded probability density with law $\mu$ and energy $E\le T+\tau^2$ for a small fixed $\tau\in(0,1)$, possible by taking a normalized set. Put $`H=\{x:\int a(x,y)d\mu(y)>T+\delta\}`$ and $q=\mu(H)$. By the equality of the set and density formulas any probability absolutely continuous with respect to Lebesgue measure has energy at least $T$. Applying this to the normalization of $(1-\tau 1_H)\mu$ gives
```math
T(1-\tau q)^2\le E-2\tau q(T+\delta)+\tau^2E.
```
Consequently $q\le\tau(1+E)/(2\delta)$ can be made arbitrarily small.

For each $t$ take $N=\lceil(1+\gamma)t\rceil$ iid labels of law $\mu$. Conditional on its label outside $H$, each vertex has cost degree at most $N(T+2\delta)$ with probability tending to one, by the law of large numbers and dominated convergence. The expected fraction of failures is at most $q+o(1)$. Choose $q<\gamma/(4(1+\gamma))$. Markov's inequality then gives probability at least $1/2$ of retaining $t$ vertices with that degree bound. Choose the first $t$ such vertices, conditional on success. The resulting density $f$ on $t$ slots has every $\ell$-slot marginal bounded by $`2(N\|d\mu/d\lambda\|_\infty)^\ell`$ by a union bound over label indices. The internal cost of any $\ell$ slots is at most $\ell N(T+2\delta)/2$.

Writing $f_I$ for the marginal density, we have $\pi_I(x_I)\ge\exp(-\ell N(T+2\delta)/2)$ for Lebesgue-almost every $x_I$ with $f_I(x_I)>0$. Consequently, writing $`C=\|d\mu/d\lambda\|_\infty`$,
```math
 \rho_t(P)\le 2NC\exp(N(T+2\delta)/2).
```
Divide the logarithm by $t$, take the limsup, then let $\gamma,\delta$ tend to zero. The two identities for the limits give the assertion.

**Sharpness even with all finite moments of the log cost.** Fix $0<c<b<\infty$. Let $m_1=2$, $m_{j+1}=\lceil\exp(m_j)\rceil$ and take blocks of masses $\lambda_j$ proportional to $\exp(-m_j^{1/3})$. Divide block $j$ into $m_j$ equal cells. Set $P=\exp(-a)$ with $a=b$ between blocks, $a=c$ between distinct cells in the same block and $a=c+(b-c)m_j$ inside a cell. All probabilities are strictly positive and bounded away from one. Every finite positive moment of $a$ is finite since the costly cells contribute at most a constant times $\sum_j\lambda_j^2m_j^{p-1}$ to the $p$-th moment. Distinct cells in a sufficiently large single block give $e_k=c$ for all $k$. If a probability places masses $p_{ji}$ on cells with $p_j=\sum_i p_{ji}$, its energy is
```math
b+(b-c)\sum_j\left(m_j\sum_i p_{ji}^2-p_j^2\right)\ge b.
```
Equality holds for Lebesgue measure, so $T=b$.

On $n_j=\lfloor\exp(m_j^2)\rfloor$ vertices the probability of any label in a later block is at most $n_j\sum_{\ell>j}\lambda_\ell$, summable by the chosen growth. For a $t$-tuple in the first $j$ blocks the same quadratic inequality on its empirical distribution, subtracting the self terms, gives $2S_t\ge bt^2-[c+(b-c)m_j]t$. For $t=\lceil u\log n_j\rceil$ with $u>2/b$ the first moment bound is summable. Thus the lower endpoint $2/b$ is attained as a liminf.

On $N_j=\lfloor\exp(\sqrt{m_j})\rfloor$ vertices, take $t=\lfloor u\log N_j\rfloor$ for $0<u<2/c$. Require slot $i$ to lie in cell $i$ of block $j$, possible since $t\le m_j$ eventually. The product density has marginal bound $(m_j/\lambda_j)^\ell=N_j^{o(1)\ell}$, and any $\ell$ slots have cost $c\binom\ell2$. Thus
```math
 \rho_t(P)\le(m_j/\lambda_j)\exp(ct/2).
```
In particular $\liminf_t(\log\rho_t)/t\le c/2$, which gives the upper endpoint $2/c$ as a limsup. This realizes any prescribed pair of distinct positive finite endpoints. Doležal, Hladký and Máthé [already exhibited oscillation](https://arxiv.org/pdf/1510.02335v3#page=3). Here both ends equal the respective energy bounds even with all finite moments of the log cost, so moment bounds alone cannot ensure an individual limit or the equality $T=e$.

See [sources and scope](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/sampling-sources.md) for the earlier results and the distinction between the unrestricted wording of Proposition 3.8 and the hypotheses used in its proof.
