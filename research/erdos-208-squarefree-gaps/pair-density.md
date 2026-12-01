# Joint density of two runs without squarefree integers

**Status:** Unconditional partial results for Erdős #208. The maximum-gap conjecture remains open. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204).

Let $\rho_H(k)$ be the natural density of starts $n$ such that both $[n+1,n+H]$ and $[n+k+1,n+k+H]$ contain no squarefree integer. Write $\Delta_H$ for the one-run density and $\alpha=6/\pi^2$. These densities can be evaluated in the independent prime-residue model by truncating the primes, as in [Jiang, §2](https://arxiv.org/html/2609.09221v4#S2). In the following results, $H$ tends to infinity.

For $K$ with $(\log K)/H\to\infty$, all but a proportion $O(H^{-1/4})$ of the shifts $H<k\le K$ satisfy

```math
\log\rho_H(k)=2\log\Delta_H-2\alpha H\log 2+o(H).
```

For each $\epsilon>0$, outside a proportion $\exp(-c_\epsilon H)$ of those shifts, the upper bound holds with $2\alpha\log 2$ replaced by $2\alpha\log 2-\epsilon$, with $c_\epsilon>0$. For fixed $H$ the mean of $\rho_H(k)$ over all shifts tends to $\Delta_H^2$. Thus an exponentially small proportion of shifts in natural density carries asymptotically all the mean as $H$ grows.

Put $G_H=\alpha H(\log H+\log\log H+\log(2\alpha/\pi))$. For any fixed $\delta>0$, if $\log K\ge G_H+\delta H$, then

```math
\sum_{H\lt k\le K}\rho_H(k)\ge (1-o(1))K\Delta_H^2.
```

If also $\log X\ge 3G_H+\delta H$, the count of actual pairs $(n,k)$ with $1\le n\le X$ and $H<k\le K$ satisfies the same lower bound multiplied by $X$. In the notation $H\sim c\log X/\log\log X$ and $K=X^\beta$, the latter lower bound applies when $d=\alpha c<1/3$ and $\beta>d$.

The average of the natural joint densities has a matching upper bound when $\log K\ge 2G_H-2\alpha H+\delta H$. In this range it is $(1+o(1))\Delta_H^2$ over the shifts $H<k\le K$.

## Generic shifts

Use the [least-witness decomposition](finite-range-density.md#the-small-prime-phase-and-the-least-witnesses) with $W=H^{3/4}$ and $Q=\prod_{p\le W}p^2$. In every phase of $n$ modulo $Q$, each window has $\alpha H+o(H/\log H)$ surviving offsets, uniformly in the two phases. The sharpened estimate follows by the small prime sieve up to $(\log H)/8$ and a union bound for primes between there and $W$.

Let $R(k)$ be the number of primes $p>W$ for which $p^2$ divides any integer in $[k-H+1,k+H-1]$. At $k>H$ the interval consists of positive integers. Any prime outside this set can cover at most one offset across both windows, since distinct offsets in different windows would have difference in that interval. A prime in the set covers at most two offsets, one in each window.

Let $m$ be the total number of surviving offsets. Set $`F_j=j!e_j(\{p^{-2}:p>W\})`$, where $e_j$ is the elementary symmetric function. [Jiang's saddle-point estimates](https://arxiv.org/html/2609.09221v4#S3) give, for $j\asymp H$,

```math
\log F_j=-j\log j-2j\log\log j+(1+2\log(\pi/2))j+o(H).
```

The estimate also holds after removing at most $H^{1/2}$ primes. At the corresponding saddle $y\asymp H\log H$, removal changes the logarithm of the Euler product by $O(H^{1/2}\log H)=o(H)$ and its cardinality mean by at most $H^{1/2}$. The new saddle still satisfies $y=(2/\pi+o(1))j\log j$, by the prime number theorem, and Jiang's coefficient lower bound applies at that saddle.

In a successful two-window event at least $m-2R(k)$ surviving offsets are covered by primes that are outside the set defining $R(k)$. A union bound over the choice of those offsets and the injections of witnessing primes gives the upper bound $\binom m{2R(k)}F_{m-2R(k)}$ in each phase whenever $2R(k)\le m$. For the lower bound when $R(k)\le H^{1/2}$, delete the resonant primes and cover all $m$ offsets using distinct remaining primes. Each least-assignment weight is its witness congruence weight times an exclusion product at least $\exp(-O(H^{1/4}))$, since each prime forbids at most $2H$ residues and $2H/p^2=o(1)$ for $p>W$. The assignments are disjoint and exhaust the covers using those primes. Summing over phases gives an upper and lower logarithmic estimate equal to the displayed formula for $F_m$ with error $o(H)$. Since $m=2\alpha H+o(H/\log H)$, subtracting twice the one-window estimate gives the term $-2\alpha H\log2$.

On $H<k\le K$, summing $R(k)$ over shifts and counting divisibilities gives an average of $O(H/W+H/\sqrt K)$. This bounds the proportion where $R(k)>H^{1/2}$ by $O(H^{-1/4})$ under the hypothesis on $K$. For the exponential bound, fix a small constant $u>0$. At $R(k)\le uH/\log H$, the same upper bound gives

```math
\log\rho_H(k)\le 2\log\Delta_H-(2\alpha\log2-2u)H+o(H).
```

To bound the exceptional shifts let $Z=\exp(uH/2)$. A prime above $Z$ at such a shift costs $O(H(K/Z+\sqrt{K+H}))$ shifts in total. Otherwise the product of the $R(k)$ primes exceeds $Z$, since every prime exceeds $W$. Greedy multiplication extracts a squarefree product $t\in(Z,Z^2]$, with at most $(2H)^{\omega(t)}$ classes of shifts modulo $t^2$. For fixed $0<\eta<1$, the Euler product bound for $\sum_t(2H)^{\omega(t)}t^{-1-\eta}$ over these primes is $\exp(O(H W^{-\eta}))=\exp(o(H))$. The extracted products therefore cost at most $\exp(o(H))(K Z^{-1+\eta}+Z^{2+2\eta})$. This proves the exponential exception bound. For each fixed $H$, truncate to finitely many primes. In that model averaging the joint density over one period in $k$ gives the squared single density. Removing the cutoff changes the joint density uniformly in $k$ by at most $2H\sum_{p\text{ above cutoff}}p^{-2}$. This proves the assertion about the mean.

## Size of the shared modulus under independent sampling

Sample two runs independently in the prime-residue model, conditional on their success. Conditional on their two small-prime phases, let $A_j$ be the set of primes in the least assignment for window $j$. The probability weights for the prime sets are comparable to independent product weights $\prod_{p\in A_j}p^{-2}$ on sets of size $m_j=\alpha H+o(H/\log H)$, with a ratio bounded above by $\exp(O(H^{1/4}))$. This follows from the same uniform bound on the exclusion product. Under the unrestricted product weights, sample independent Bernoulli variables $Z_{p,j}$ with means $b_{p,j}=(1+(p/y_j)^2)^{-1}$ for $p>W$ and condition on $\sum_p Z_{p,j}=m_j$, where $y_j$ makes this the mean. The combined conditioning has probability $\gg H^{-1}$ by Jiang's Lemma 2.4. Before conditioning, the indicators $Z_{p,1}Z_{p,2}$ for the shared primes are independent across $p$.

Their logarithmic product has mean

```math
\sum_{p>W} b_{p,1}b_{p,2}\log p=(\pi/4)y_1+o(H)=\tfrac12 m_1\log y_1+o(H).
```

Here are the second-order estimates used in this equality. For $f(t)=(1+t^2)^{-1}$, summing $f(p/y)$ by the prime number theorem to two orders gives $(\pi/2)y/\log y+o(y/\log^2y)$. In the integral against $du/\log u$, put $u=yt$ and expand the denominator. The term with $`\int_0^\infty f(t)\log t\,dt`$ vanishes. The error is controlled by the integrable weight $f(t)(1+|\log t|^2)$ on $y^{-1/2}\le t\le y^{1/2}$, with the outer tails negligible. Removing $p\le W$ costs $o(H/\log H)$. It follows from $m_2-m_1=o(H/\log H)$ and the derivative of $y/\log y$ that $y_2-y_1=o(H)$. Replacing $y_2$ by $y_1$ in the displayed mean costs $o(H)$, using the bound $2f(p/y)$ on the derivative of $f(p/y)$ with respect to $\log y$. The weighted prime count $`\sum_p\log p\,f(p/y)^2`$ equals $`y\int_0^\infty f(t)^2\,dt+o(y/\log y)=(\pi/4)y+o(y/\log y)`$ by partial summation against the Chebyshev function. Removing $p\le W$ from this weighted count costs $O(W\log y)=o(H)$.

The shared log product has exponential concentration at distance $\epsilon H$ from its mean for each fixed $\epsilon>0$, with bound $\exp(-c_\epsilon H/\log^2 H)$. To see this, expand the Bernoulli moment generating function as in the [single-set boundary estimate](finite-range-density.md#second-order-boundary-for-the-unconditional-lower-bound), using $\sum_p b_{p,1}b_{p,2}(\log p)^2 e^{|s|\log p}=O(H\log^2 H)$ for $|s|\le1/\log H$. The latter bound follows by scaling $p/y_1$ in the prime sum. Taking $s$ of order $\epsilon/\log^2 H$ gives the claim. The conditioning and least-assignment reweighting have negligible effect on this concentration. In particular, with relative probability $1-o(1)$,

```math
\log M_\cap=G_H+o(H),\qquad \log M_\cup=3G_H+o(H),
```

where $M_\cap=Q\prod_{p\in A_1\cap A_2}p^2$ and $M_\cup=Q\prod_{p\in A_1\cup A_2}p^2$. This uses $m_1\log y_1=G_H+o(H)$ and the analogous concentration of the individual log products. The shared prime count also concentrates at $(\alpha/2+o(1))H$, by the Bernoulli count with integral $`\int_0^\infty f(t)^2\,dt=\pi/4`$. Hence, under averaging over all shifts at fixed $H$, all but a vanishing fraction of the joint mass as $H$ grows is on shifts with at least $(\alpha/2-o(1))H$ resonant primes. Shift zero and the overlapping shifts are an asymptotically zero proportion of the Cesàro average at each fixed $H$.

## Averaging the compatible least assignments

Retain pairs of assignments with $M_\cap\le K\exp(-\delta H/2)$ and all witnesses at most $Y=\exp(H^{1/3})$. The preceding concentration and the single-window large-prime weight bound retain a fraction $1-o(1)$ of the independent joint weight. For each pair, the required phases and shared witnesses impose one CRT class on $k$ modulo $M_\cap$. For compatible $k$, the phase and the two sets of witnesses fix one class of $n$ modulo $M_\cup$. Their joint base weight in the model is $M_\cup^{-1}$.

The remaining exclusions for leastness contribute a factor $\prod_p(1-E_p(k))$, with $E_p(k)$ the conditional probability of exclusion at $p$. At a prime assigned in one window only, the fixed residue of $n$ or $n+k$ turns exclusion in the other window into an indicator in $k$. At an unassigned prime, $E_p(k)$ is the size of the union of the two forbidden residue sets for $n$, divided by $p^2$. Each depends only on $k$ modulo $p^2$, with $p\nmid M_\cap$ and $p\le Y$. Its uniform average $\bar E_p$ is at most $2H/p^2$. The independent joint weight of the pair is exactly $(M_\cup M_\cap)^{-1}\prod_p(1-\bar E_p)$: uniform independent residues for $n$ and $k$ are equivalent to uniform independent residues for $n$ and $n+k$.

Expand the exclusions into even and odd Bonferroni sums up to orders $J$ and $J+1$, with $J$ even and within two of $H^{1/3}$. Each product term for a set $D$ of additional primes is nonnegative. Averaging the term over $H<k\le K$, subject to the shared class, therefore differs from its full-period mean $M_\cap^{-1}\prod_{p\in D}\bar E_p$ by a uniform relative error $O(H/K+M_\cap Y^{2(J+1)}/K)$. This follows by CRT counting each class with its nonnegative weight. The error has an exponential saving in $H$. As in the single-window proof, the absolute densities sum to at most the base density times $\exp(O(H^{1/4}))$, while the gap between Bonferroni bounds is at most the base density times $(O(H^{1/4}))^{J+1}/(J+1)!$. The pair's independent exclusion product is at least $\exp(-O(H^{1/4}))$. Thus the joint density restricted to this pair, averaged over the finite interval of shifts, is its independent joint weight with uniform relative $o(1)$ error. Summing disjoint retained pairs gives the lower bound.

For the finite count of actual starts $n$, additionally require $M_\cup\le X\exp(-\delta H/2)$. This still retains a fraction $1-o(1)$ of the independent weight. In each nonnegative Bonferroni term, for fixed compatible $k$ the extra congruences for $n$ use a modulus at most $M_\cup Y^{2(J+1)}$. Counting the $n$ residues in $[1,X]$ now has uniform relative error exponentially small in $H$. The same averaging and summation prove the stated joint lower bound for actual pairs.

## A matching upper bound from the shared modulus moment

For the independent assignments, the first moment of $M_\cap$ is much larger than its typical size. Uniformly in the phases it satisfies

```math
\log\mathbb E[M_\cap]=2G_H-2\alpha H+o(H).
```

To see this, start with independent unrestricted product weights on sets of the same size $m$. The expectation without the factor $Q$ is exactly

```math
\mathbb E\left[\prod_{p\in A_1\cap A_2}p^2\right]
=\frac{1}{e_m^2}\sum_{j=0}^m\frac{(m+j)!}{(m-j)!(j!)^2}\,e_{m+j}.
```

Indeed, multiplying the two set weights by the product of the shared prime squares leaves the weight of the union. For a union of size $m+j$, the two single-window parts have size $j$ each and the shared part has size $m-j$. The $j=0$ term gives $1/e_m$. At the saddle $y$ for cardinality $m$, Jiang's coefficient estimate gives $e_{m+j}\le O(\sqrt m)e_m y^{-2j}$. Since $(m+j)!/(m-j)!\le (2m)^{2j}$ and $m/y=O(1/\log H)$, the whole expectation is $O(\sqrt m)/e_m$.

For unequal phase sizes $m_1,m_2$, the kernel $\prod_{p\in A_1\cap A_2}p^2$ expands as $\sum_{C\subseteq A_1\cap A_2}\prod_{p\in C}(p^2-1)$. Cauchy–Schwarz bounds its mixed expectation by the geometric mean of the equal-size expectations. For a lower bound assume $m_1\le m_2$ and count just the pairs with $A_1\subseteq A_2$. Their contribution is $\binom{m_2}{m_1}/e_{m_1}$. For either size the saddle estimate gives $\log e_m=2m-2m\log y+o(H)$ and $m\log y=G_H+o(H)$. The factor $Q$ and the least-assignment reweighting change the logarithm by $o(H)$. This proves the formula for the moment.

For the upper bound retain the same pairs as in the lower proof. For any discarded pair, its averaged joint density is at most its independent weight times

```math
\exp(O(H^{1/4}))\left(1+\frac{M_\cap}{K}\right).
```

This ignores the exclusions and counts $k$ in its shared CRT class. Ignoring the independent exclusions costs at most $\exp(O(H^{1/4}))$. The independent weight of discarded pairs decays faster than this factor grows, by concentration for the shared modulus and by the large-prime tail for the assigned primes. The remaining sum with $M_\cap/K$ is bounded by $\Delta_H^2\exp(O(H^{1/4}))\mathbb E[M_\cap]/K=o(\Delta_H^2)$ in the stated range. Thus the retained pair estimate gives the matching upper bound.

The first moment loses an exponential factor of order $\exp(G_H)$ relative to the typical shared modulus. Extending the upper estimate to the lower-bound scale requires a bound on which oversized CRT classes actually have representatives in the interval of shifts. The pair calculation concerns natural joint densities and gives no maximum-gap bound.

Run [the exact diagnostic](check_pair_density.py) with Python 3 to check the shared-class formula over complete periods and the finite two-variable counts.
