# A logarithmic Ramsey limit for every fixed graphon

OpenAI Codex and Cinna Davis, 26 December 2026

Choose a symmetric measurable $W:[0,1]^2\to[0,1]$. Draw independent uniform labels $X_i$ and independent uniforms $U_{ij}$ for $i<j$, all mutually independent. Color $ij$ red if $U_{ij}<W(X_i,X_j)$ and blue otherwise. Write $G_n$ for the red graph on the first $n$ vertices and $H_n=\max(\omega(G_n),\alpha(G_n))$. Use natural logarithms throughout this note.

The sequence of largest red cliques can oscillate relative to $\log n$. Taking the larger of the two colors removes that obstruction for every fixed kernel. This gives a constraint on using random restrictions to settle [Erdős’s question (4), printed p. 10](https://users.renyi.hu/~p_erdos/1981-32.pdf#page=2). It does not settle the existence of the unrestricted diagonal Ramsey growth rate.

## Results

For a color with probability kernel $P$, put $a(x,y)=-\log P(x,y)$, allowing $+\infty$. For $k\ge2$ set
```math
 e_k(P)=\mathop{\mathrm{ess\,inf}}_{(x_1,\ldots,x_k)\in[0,1]^k}
 \frac{1}{\binom k2}\sum_{i\lt j}a(x_i,x_j),\qquad
 e(P)=\lim_{k\to\infty} e_k(P).
```
The sequence is nondecreasing. For almost every tuple, the average pair cost after deleting a uniformly chosen vertex has expectation the original average and is at least $e_{k-1}(P)$ for $k\ge3$.

**Theorem 1.** For every fixed graphon, almost surely
```math
 \lim_{n\to\infty}\frac{H_n}{\log n}
 =L(W)=\frac{2}{\min\{e(W),e(1-W)\}}\ \in (0,\infty],
```
where $2/0=+\infty$. If the limit is finite then the normalized red and blue clique numbers converge separately to the finite positive numbers $2/e(W)$ and $2/e(1-W)$.

More generally the individual formula for color $P$ holds if there is a countable measurable partition up to null sets and a single $b>0$ such that $P\ge b$ a.e. on $A^2$ for each part $A$. Cross probabilities may vanish. In particular this condition holds whenever $e(1-P)>0$, as shown below.

**Theorem 2.** Let $`q=\mathop{\mathrm{ess\,sup}}\max(W,1-W)`$ and let $p\in(0,1/2]$ solve $pq=(1-p)^2$. Then
```math
 L(W)\ \ge\ \frac{2}{\log(1/(1-p))}.
```
Equality is attained for each $1/2\le q\le1$ by two equal parts with $W=p$ within them and $W=q$ between them. Every fixed graphon gives at least the fair-coin coefficient $2/\log 2$, with equality only for $W=1/2$ a.e.

Doležal, Hladký and Máthé proved the individual clique limit when $`\mathop{\mathrm{ess\,inf}} W>0`$ and exhibited oscillation without that bound. See [Theorem 2.5 and Proposition 2.1](https://arxiv.org/pdf/1510.02335v3#page=3). Our formula uses essential infima over tuples. The [one-color thresholds](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/clique-thresholds.md) also describe oscillations, and the [spread comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/spread.md) gives a finite median bound uniform in the kernel. The [comparison with their variational formulas](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/sampling-sources.md) explains how a positive-measure set of tuples with the required probabilities can exist even when no positive-measure rectangles support them almost everywhere.

## Localizing a finite pattern

At almost every tuple of distinct points, one can take disjoint dyadic intervals of a common small length about the points so every off-diagonal pair of intervals sees the value at its specified pair of points up to any fixed tolerance on all but any fixed fraction of the rectangle. This uses dyadic differentiation applied to $W$ in two dimensions, and Fubini for the finitely many pairs. If the points belong to specified measurable parts of a countable partition, we can intersect each interval with the corresponding part and retain this conclusion. Almost every point of each part is a density point. This also works for a finite list of indicator kernels. In using such localization we always start from a set of tuples of positive measure.

For a symmetric indicator $J$, if $\int\prod_{i<j\le r}J(x_i,x_j)=0$ for some $r$, there is a countable partition with $J=0$ a.e. inside each part. This is the countable-partition theorem of Doležal, Hladký and Máthé (Theorem 2.3 in the same paper). Here is the special argument. In any positive-measure set choose the largest $s<r$ for which the corresponding integral restricted to that set is positive, allowing $s=1$. Almost every $(s-1)$-clique with a positive-measure common neighborhood has edge-free common neighborhood up to null sets, since the integral for $s+1$ vanishes. Such a tuple exists by the integral for $s$. For $s=1$ take the whole set. Successively remove independent measurable sets of at least half the supremal available measure in the remainder. A positive-measure final remainder would supply a fixed positive lower bound at every removal, which is impossible.

First apply this to $`J=\mathbf 1_{\{P<b\}}`$. If $e(1-P)>0$, take $b>0$ small enough that $-\log(1-b)<e(1-P)$. Positive clique densities of every order in $J$ would give $e_k(1-P)\le-\log(1-b)$ for all $k$. Thus the required countable partition for $P$ exists.

For the two colors call a countable partition admissible if $b\le W\le1-b$ a.e. inside every part for one $b>0$. The two individual partitions can be intersected if both exist. If no admissible partition exists, for every small $b>0$ the indicator of $`\{W<b\}\cup\{W>1-b\}`$ has positive clique densities of every order. By the finite Ramsey theorem, at least one of the two separate indicators has positive clique densities of arbitrarily large order. Indeed, a positive-measure collection of tuples admits a positive-measure subcollection with one fixed choice of indices and color. In particular the smaller of $e(W),e(1-W)$ is at most $-\log(1-b)$ for every such $b$, hence is zero. By localization and taking equal small disjoint intervals for such a tuple of length $m$, their union has mean density of one color at most $b+\varepsilon+1/m$. The last term accounts for within-interval pairs.

The Erdős–Szemerédi density theorem says that for each $C$ a graph on $N$ vertices with both homogeneous sizes at most $C\log N$ has both color densities bounded below by a positive constant depending only on $C$, for large $N$. See [Erdős and Szemerédi, Theorem 2](https://users.renyi.hu/~p_erdos/1972-08.pdf#page=2) and the [density formulation in Theorem 2.1](https://www.ias.edu/sites/default/files/math/csdm/05-06/bsudakov_induced_subgraphs_of_ramsey_graphs.pdf#page=3). The sampled vertices in the fixed union above have linear size almost surely, and their induced density tends to the stated mean almost surely. For example the variance of the pair count divided by $n^2$ is $O(1/n)$ by independence on disjoint pairs, so one can first use square indices and then monotonicity of the unnormalized counts. Taking the mean small enough for each integer $C$ proves $H_n/\log n\to+\infty$.

## Sampling a pattern while controlling overlaps

We need the following lemma about latent labels alone. Fix $k\ge2$, nonempty positive-measure parts $A_1,\ldots,A_k$ of a measurable partition, with repetition allowed, and thresholds $p_{ij}>0$ for $i<j$. Suppose a positive-measure set of tuples satisfies
```math
x_i\in A_i,\qquad P(x_i,x_j)>p_{ij}\quad(i\lt j).
```
Arrange $t=km$ slots into $k$ groups of $m$ slots each. Call a vector of $t$ labels good if all labels of group $i$ lie in $A_i$ and every cross pair of groups $i,j$ has $P\ge p_{ij}$. There is no within-group edge condition in this lemma.

**Lemma.** Given $\eta>0$, for every large $m$ there is a probability density $f$ on $[0,1]^t$ concentrated on good vectors, whose marginal on every nonempty set of $\ell$ slots is bounded above a.e. by $2\lceil \exp(\eta t)\rceil^\ell$.

To prove this, take $M=\lceil \exp(\eta t)\rceil$ independent uniform labels. We claim that with probability at least $1/2$ one can select an ordered good vector of distinct indices among them. By [Nikiforov’s Theorem 1](https://arxiv.org/pdf/math/0703554#page=1), for fixed $k$ and $c>0$, a graph of order $N$ containing at least $cN^k$ unordered $k$-cliques has a complete $k$-partite subgraph with each side at least $a\log N$ for large $N$, with $a=a(k,c)>0$.

Set $c=(1/2)k^{-k}$. Fix an integer $B$ so large that $Ba\eta k>2$. Localize a tuple of the positive-measure set using the indicator kernels of the pair conditions, obtaining disjoint positive-measure regions $V_i\subseteq A_i$. Make the fraction of bad pairs in each cross rectangle smaller than $1/(16 k^2 B^2)$. All regions and constants are fixed independently of $m$. With probability tending to one each region has enough labels to form $D=\lfloor \lambda M\rfloor$ disjoint blocks of $B$ labels, for any sufficiently small fixed $\lambda>0$. Conditional on region membership the labels are independent and uniform inside their regions. Use increasing index order to form the blocks.

On these $N=kD$ blocks, join two from distinct regions exactly when all $B^2$ cross pairs obey their threshold. Each transversal of $k$ blocks fails to be a clique with probability at most $1/16$ by a union bound. By Markov's inequality, at least $D^k/2$ transversals are cliques with conditional probability at least $7/8$. Nikiforov's theorem applies. Each of its $k$ sides must lie in a different region, since the sets of regions used on different sides are disjoint and all are nonempty. Expanding the blocks gives at least $Ba\log(kD)\ge m$ usable vertices in each region for large $m$. Trimming proves the claim.

On success choose the lexicographically first ordered injection that works. Conditional on success this gives a probability measure on good vectors. For any fixed $\ell$ slots and measurable set $E\subseteq[0,1]^\ell$, the conditional mass is at most $2M^\ell |E|$ by taking a union over injections into the $M$ indices before conditioning. This proves the density assertion including $\ell=t$. The control for small overlaps will matter even when $f$ itself is very large.

## The one-color limit

Fix $P$ with $P\ge b>0$ a.e. inside the parts of a countable partition. Put $a_0=\log(1/b)$ and $e=e(P)$. Then $e\le a_0$ by choosing all labels in any one part of positive measure. Write $K_n$ for the clique number in color $P$.

For the upper bound assume $e>0$, and take $u>2/e$. With $t=\lceil u\log n\rceil$, a given set of $t$ vertices has conditional clique probability a.s. at most $\exp(-\binom t2 e_t(P))$. Thus
```math
 \Pr(K_n\ge t)\le n^t\exp\left(-\binom t2 e_t(P)\right)
 \le \exp(-c\log^2 n)
```
for some $c>0$ and all large $n$. This part needs no partition.

For the lower bound fix $u>0$ with $u e<2$. Choose $\eta,\varepsilon>0$ so small that $u(\eta+(e+3\varepsilon)/2)<1$. Abbreviate $e_k=e_k(P)$. Since $e_k$ increases to a finite limit, there are arbitrarily large $k$ along which $k(e_k-e_{k-1})$ tends to zero. Otherwise the series of increments would dominate a positive multiple of the harmonic series.

Choose such a large fixed $k$. The tuples with average cost at most $e_k+k^{-2}$ have positive measure. For almost every such tuple, the sum of the costs incident with any one vertex is at most
```math
 \binom k2(e_k+k^{-2})-\binom{k-1}2 e_{k-1}
 \le (k-1)e_k+\binom{k-1}2(e_k-e_{k-1})+\tfrac12
 \le k(e+\varepsilon).
```
The first bound follows by deleting that vertex. We also require $a_0/k\le\varepsilon$.

Take a typical such tuple $(x_1,\ldots,x_k)$ and its parts $A_i$. Set $p_{ij}=P(x_i,x_j)\exp(-\varepsilon)$. All these thresholds are positive. The strict inequalities in the sampling lemma hold on a set of positive measure by localization. The incident sums of $-\log p_{ij}$ are at most $k(e+2\varepsilon)$.

Set $m=\lfloor u\log n/k\rfloor$, $t=km$, and take $f$ from the lemma. Almost everywhere on $`\{f>0\}`$, each slot has incident cost at most
```math
 mk(e+2\varepsilon)+m a_0\le t(e+3\varepsilon)=tD.
```
The first term bounds all cross pairs incident to the slot. The within-group pairs lie inside one part, so their probabilities are at least $b$ except on a null set. In particular every subset of $\ell$ slots has internal cost at most $Dt\ell/2$ by summing incident costs.

We use inverse-probability weighting as in [Doležal, Hladký and Máthé, equation (58)](https://arxiv.org/pdf/1510.02335v3#page=25), with the label density above to control all overlaps. For each ordered injection $\sigma$ of the slots into $[n]$, let $Y_\sigma$ be its vector of labels and $\pi(Y_\sigma)$ the conditional probability of a clique. Define
```math
Z_\sigma=f(Y_\sigma)\,\mathbf 1_{\{\sigma\text{ gives a clique}\}}/\pi(Y_\sigma),
```
setting the weight to zero wherever $f=0$ or $\pi=0$. Then $\mathbb E Z_\sigma=1$. If two injections share $\ell\ge1$ indices, conditional independence of distinct edge trials cancels the two denominators except for the reciprocal of the clique probability on the shared vertices, bounded by $\exp(Dt\ell/2)$ where both densities contribute. Integrating out the unshared labels leaves the integral of two $\ell$-slot marginal densities against one another, with the appropriate coordinate permutation. One integrates to one and the other is at most $2M^\ell$, where $M=\lceil \exp(\eta t)\rceil$. Thus
```math
\mathbb E Z_\sigma Z_\tau\le 2M^\ell\exp(Dt\ell/2).
```
Disjoint injections are independent. For a given first injection, the fraction of second injections sharing exactly $\ell$ vertices is at most $(t^2/(n-t))^\ell$, by specifying slots and images. The average $Z$ over all injections therefore has
```math
\mathop{\mathrm{Var}}Z\le 2\sum_{\ell=1}^t\left(\frac{t^2 M \exp(Dt/2)}{n-t}\right)^\ell=O(n^{-\delta'})
```
for some $\delta'>0$. Chebyshev gives the same upper bound on the chance of no $t$-clique.

The error probabilities in the two bounds are summable on $n=2^j$. By monotonicity of $K_n$ and the consecutive ratio of these logarithms tending to one, the a.s. conclusions hold for all $n$. Taking countably many $u$ gives $K_n/\log n\to 2/e(P)$ almost surely, also for $e(P)=0$. Applying this to both colors on an admissible partition finishes Theorem 1.

## The sharp bound and equality examples

The function $(1-p)^2/p$ decreases strictly from infinity to $1/2$ on $(0,1/2]$. The solution in Theorem 2 satisfies $p\le 1-p\le q$. Put $a_p=\log(1/p)$, $a_q=\log(1/q)$ and $h=\log(1/(1-p))=(a_p+a_q)/2$. With no admissible partition the result follows from Theorem 1. Switching colors if necessary, assume that $`\mathop{\mathrm{ess\,sup}} W=q`$.

Consider $`J=\mathbf 1_{\{W<p\}}`$. If $J$ has positive clique densities of arbitrarily large order, then $e(1-W)\le h$ immediately, since on such a tuple every blue cost is at most $h$. Otherwise the countable-partition lemma gives a countable partition with $W\ge p$ a.e. inside each part. This auxiliary partition need not be admissible.

Given $\varepsilon>0$, a positive-measure set of pairs has $W>q e^{-\varepsilon}$. Some pair of parts, possibly the same part, has a positive-measure intersection with this relation in their product. For every even $k$ we can take $k/2$ labels from each part, with every cross probability above $q e^{-\varepsilon}$, on a set of tuples of positive measure. Indeed, localize a pair for this indicator to make the bad fraction less than $1/k^2$, and apply the union bound. Inside either group the costs are at most $a_p$ a.e. Consequently
```math
 \binom k2 e_k(W)\le 2\binom{k/2}2a_p+(k/2)^2(a_q+\varepsilon).
```
Pass to the limit through even $k$ and then let $\varepsilon$ decrease to zero. This gives $e(W)\le h$ and proves the bound.

In the two-part example, all blue costs are at least $h$. In a red tuple of size $t$ with split $r+s=t$, the total cost is
```math
a_p\left(\binom r2+\binom s2\right)+a_qrs
\ \ge\ (a_p+a_q)t^2/4-a_pt/2.
```
Divide by $\binom t2$ and take the limit to get $e(W),e(1-W)\ge h$. This verifies equality including $q=1$, where the red join is deterministic. Since $p<1/2$ for $q>1/2$, the uniqueness assertion follows.

## What this implies for restrictions

Suppose a deterministic sequence of colorings $G_j$ with orders $N_j\to\infty$ converges to $W$ in the sense of induced densities. Write $H(S)$ for the largest monochromatic clique in a uniform random induced subgraph of order $m$ drawn without replacement from $G_j$. For any $a<L(W)$,
```math
\lim_{m\to\infty}\lim_{j\to\infty}\Pr(H(S)\ge a\log m)=1.
```
The inner limit is the sampling law from $W$ for fixed $m$. More explicitly, there exists a sequence $M_j\to\infty$ such that for **every** $m_j\to\infty$ with $m_j\le M_j$ the sampled homogeneous number divided by $\log m_j$ converges in probability to $L(W)$. Indeed the finitely many labeled sample probabilities for any fixed order converge, so choose increasing cutoffs beyond which all laws through order $r$ have total variation error below $1/r$, and use $M_j=r$ from the $`r`$th cutoff up to the next one. Every sequence has a graphon-convergent subsequence by dense graph compactness, see [Lovász and Szegedy, Theorem 2.2](https://arxiv.org/pdf/math/0408173#page=8).

Consequently a strategy that propagates an exponential rate **strictly above** $\sqrt2$ by typical uniform random restrictions from one converging sequence to all slowly growing orders cannot work. Such a rate would require a coefficient strictly less than $2/\log 2$ at those orders. Even the fair-coin rate requires the constant $1/2$ limit if typical restrictions are to preserve it at all such orders. The proof gives no uniform growth rate for $M_j$, no assertion about carefully chosen exceptional restrictions, and no obstruction to repeated transfers between comparable scales. The growth constant for arbitrary extremal colorings in https://www.erdosproblems.com/77 and the zero-density instance of https://www.erdosproblems.com/563 are unresolved here.
