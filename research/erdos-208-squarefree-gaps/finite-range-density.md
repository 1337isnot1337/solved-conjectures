# Relative finite-range density of long squarefree gaps

**Status:** Unconditional partial result for Erdős #208. The maximum-gap conjecture remains open. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204).

Let $B(X,H)$ count starts $1\le n\le X$ with no squarefree integer among $n+1,\ldots,n+H$. Let $\Delta_H$ be the natural density of this event for fixed $H$, and put $\alpha=6/\pi^2$ and $`a_*=(25+4\sqrt{10})/93`$. If $H\sim c\log X/\log\log X$ with fixed $c>0$, then

```math
B(X,H)=(1+o(1))X\Delta_H\qquad\text{if }\alpha c\lt a_*.
```

The lower bound $B(X,H)\ge(1-o(1))X\Delta_H$ holds for $\alpha c\lt1/2$. The two-sided estimate also holds uniformly for the count in every interval $I\subseteq[1,X]$ of length at least $X^\beta$, with $X$ on the right replaced by $|I|$, if $`d=\alpha c\lt a_*`$ and
```math
\beta>\max\{1-a_*+d,\,2(1+d)/3\}.
```

In particular, [Jiang's density expansion, Theorem 1.1](https://arxiv.org/html/2609.09221v4) now gives the following expansion for the simultaneous limit in the two-sided range:

```math
\log B(X,H)=\log X-\alpha H\log H-2\alpha H\log\log H
+\alpha\left(1+\log\frac{\pi^4}{24}\right)H+o(H).
```

Jiang's theorem computes $\Delta_H$ by first taking the natural density for each fixed $H$. The comparison here gives relative error for the actual finite count when $H$ grows with $X$. A disjoint decomposition by least witnessing primes allows the inclusion–exclusion to use only a small number of extra prime squares. The upper bound also uses the [finite-range determinant estimate](higher-degree-triple-determinant.md) to discard large witness products.

## The small-prime phase and the least witnesses

Put $W=H^{3/4}$, $Y=\exp(H^{1/3})$, and $Q=\prod_{p\le W}p^2$. For each residue $\rho$ modulo $Q$, let $S$ be the offsets in $[1,H]$ untouched by the squares of primes at most $W$, and write $m=|S|$. Uniformly in $\rho$,

```math
\log Q=o(\log X),\qquad m=(\alpha+o(1))H .
```

For the second assertion, the sieve by primes $p\le\sqrt H$ gives $(\alpha+o(1))H$ survivors uniformly by [the small-prime estimate in the finite-range count](../erdos-open-problem-screening/208-finite-range-count.md). Each prime between $\sqrt H$ and $W$ can remove at most one more offset. The first assertion follows from the prime number theorem.

A successful start of phase $\rho$ has a unique injection $`\sigma:S\longrightarrow\{p>W\}`$ which assigns to each offset its least witnessing prime above $W$. Primes above $W$ are distinct between offsets because their squares exceed $H$. For a fixed injection, put $M_\sigma=Q\prod_{i\in S}\sigma(i)^2$. The CRT constraints specifying the phase and the witnesses give one class modulo $M_\sigma$. To make this the *least* assignment, each unassigned prime $p$ must avoid $k_{\sigma,p}$ residues, where $`k_{\sigma,p}=|\{i\in S:p<\sigma(i)\}|`$. An assigned prime cannot hit a second offset. Only primes at most $\max\sigma$ appear in the exclusions.

The natural density of the class with exactly this least assignment is consequently

```math
D_\sigma=\frac{1}{M_\sigma}
\prod_{\substack{p>W\\p\notin\sigma(S)}}\left(1-\frac{k_{\sigma,p}}{p^2}\right).
```

The densities sum over phases and least assignments to $\Delta_H$. One justification is the independent prime-residue model in [Jiang, §2](https://arxiv.org/html/2609.09221v4#S2). The model gives the same density as the integers by approximating with finitely many primes and bounding the discarded tail. In this model the least assignments are disjoint. Write $\mu=m\sum_{p>W}p^{-2}=O(H^{1/4})$. Since $m/p^2=o(1)$ uniformly for $p>W$, each product in the displayed formula is between $\exp(-O(H^{1/4}))$ and $1$.

## Truncation in the model

Fix $a$ with $\alpha c<a<1/2$. Retain only assignments with all $\sigma(i)\le Y$ and $\prod_i\sigma(i)\le X^a$. The retained densities sum to $(1-o(1))\Delta_H$. The following estimates compare discarded weights with the full weight separately in every phase.

Write $e_m$ for the elementary symmetric function of the weights $p^{-2}$ for $p>W$. The unrestricted assignment weight in one phase is $m!e_m$. There are at least $2m$ primes between $W$ and $C H\log H$ for a suitable absolute $C$. Every $(m-1)$-prime set leaves at least $m$ of them unused. The identity for $m e_m$ obtained by adding one prime to a set of size $m-1$ therefore gives $e_{m-1}/e_m\ll H^2\log^2 H$. The fraction of the assignment weight involving any prime above $Y$ is bounded by

```math
\frac{e_{m-1}}{e_m}\sum_{p>Y}p^{-2}
\ll H^2\log^2 H/Y .
```

For the product cutoff choose fixed $0<\eta<1/2$. The fraction of weight with product above $X^a$ is at most $`X^{-a\eta}e_m(\{p^{-2+\eta}:p>W\})/e_m`$. The denominator is at least $(C H\log H)^{-2m}$ by taking one set of $m$ primes. Using the coefficient bound on $\prod_p(1+t p^{-2+\eta})$ at $t=H^{2-\eta}$ gives the numerator at most $\exp(O(H))H^{-(2-\eta)m}$. For the product bound, the terms $p\le H$ have total logarithm $O(H)$ by comparison with all integers and Stirling's formula. The tails $p>H$ contribute $O(H)$ by the integral bound. Thus the fraction is at most $X^{-\eta(a-\alpha c)+o(1)}$. Multiplying either fraction by $\exp(O(H^{1/4}))$ still gives $o(1)$. This accounts for the lower bound on the product in $D_\sigma$ and proves the assertion uniformly over the small-prime phases.

## Counting retained assignments in the integers

For a retained $\sigma$, use the even and odd Bonferroni sums truncated at $K$ and $K+1$ for the exclusions of the unassigned primes, with $K$ an even integer within two of $H^{1/3}$. Every intersection in either sum is a collection of CRT classes with the same modulus. Its logarithm is bounded by

```math
\log M_\sigma+2(K+1)\log Y\le 2a\log X+o(\log X).
```

Thus counting each class in $[1,X]$ has relative error $O(X^{-\epsilon})$ compared to its length times density, for some fixed $\epsilon>0$. Uniformly in $\sigma$, the sum of the absolute densities of all inclusion–exclusion terms is at most $M_\sigma^{-1}\exp(\mu)$, and the density of terms using exactly $K+1$ additional primes has total at most $M_\sigma^{-1}\mu^{K+1}/(K+1)!$. These bounds follow by expanding products of $1+k_{\sigma,p}/p^2$ or by the elementary symmetric function inequality. Both the rounding errors and the width of the Bonferroni bracket are $o(XD_\sigma)$: the rounding has the factor $X^{-\epsilon}$, and $K$ dominates $\mu=O(H^{1/4})$ by a fixed power. Consequently each retained least assignment is counted $(1+o(1))XD_\sigma$, with a uniform relative error. Summing the disjoint retained classes and using the model truncation proves the claimed one-sided lower bound.

## Discarding large products in the integers

Suppose now $`d=\alpha c\lt a_*`$. Choose $`d<a<\min(a_*,(1+d)/3)`$. The number of successful starts which admit any injection of witnesses above $W$ with product exceeding $X^a$ is at most $X^{1-a+o(1)}$.

Here is the extraction argument, to make explicit where the product assumption replaces the factorial lower bound in the earlier counts. Set $b=1-a$. A prime above $X^a$ costs at most $H\sum_{X^a<p\le\sqrt{X+H}}(X/p^2+1)=X^{b+o(1)}$. A subproduct $t$ in $[X^a,X^b]$ costs at most $X^{b+o(1)}$ by the [weighted CRT count](../erdos-open-problem-screening/208-finite-range-count.md), with at most $H^{\omega(t)}$ classes modulo $t^2$. If $a\le1/3$, greedy multiplication always finds such a subproduct among primes at most $X^a$.

For $a>1/3$, in a residual certificate use base-$`X`$ logarithms and call a prime large if its logarithm exceeds $u=b-a$. The product exceeding $X^a$ ensures a large prime, since otherwise greedy multiplication reaches $[a,b]$. Starting with that prime and adding small ones shows that the small-prime logarithms sum to less than $a-u=3a-1$. Distinctness and Stirling bound the number of small primes by $(3a-1+o(1))\log X/\log\log X$. Since the certificate has $(d+o(1))\log X/\log\log X$ primes, a positive proportion of the offsets carry large primes.

When $a\le2/5$, any two large logarithms have sum greater than $2u\ge a$, hence greater than $b$. A pair occurs at bounded separation by averaging adjacent spacings among the large-witness offsets. When $a>2/5$, at most two large logarithms lie in $[a/3,b/3]$ and at most one in $[a/2,b/2]$, since otherwise three or two would make a forbidden subproduct. Also $u\ge a/3$. Thus a positive proportion of the offsets have witnesses either above $X^{b/2}$ or in $(X^{b/3},X^{a/2})$. The former band again supplies a bounded-shift pair with product exceeding $X^b$. The latter gives a bounded-shift triple by placing the offsets into intervals of a suitable fixed length.

For pairs one can use the [Reuss estimate as in the fixed-shift argument](../erdos-open-problem-screening/208-fixed-shift-count.md). Choose a fixed $\theta>2a$ sufficiently close to $2a$. The inequalities $a<(1+d)/3$ and $a<3/7$ give $\max(\theta-d,2\theta/3)<b$. Thus starts below $X^\theta$ cost $O(X^{b+o(1)})$ by the previous $2/3$ counting bound with scaled $c$. For the others the pair product is above $X^b$ and each prime is at most $X^a$. The lower bound on the start ensures positive-power cofactors. The hypotheses of the Reuss estimate used there hold and the exponent is at most $169/288<b$. The triples cost at most $X^{b+o(1)}$ by the [determinant bound](higher-degree-triple-determinant.md#choice-of-degrees-and-exponent) for $`2/5<a<a_*`$. The first offset and the bounded choices of shifts cost only $X^{o(1)}$. This proves the extraction bound.

The discarded starts whose least assignment has product exceeding $X^a$ therefore cost $o(X\Delta_H)$ by Jiang's leading density exponent $X^{-d+o(1)}$. For the remaining discarded starts, whose least assignment contains a prime above $Y$, use a union bound over the corresponding witness classes with product at most $X^a$. Their moduli are $X^{2a+o(1)}$ at most, so the finite count is bounded by $(1+o(1))X$ times the sum of the assignment weights divided by $Q$. The large-prime weight bound from the model truncation compares this with $o(X\Delta_H)$. Adding back the retained count proves the relative asymptotic.

For a subinterval $I$, the same CRT estimates work with $|I|$ in place of $X$ in the main terms, since $\beta>2a$. The number of exceptional starts in $I$ is at most the bound over all of $[1,X]$, which is $o(|I|\Delta_H)$ when $\beta>1-a+d$. Choose $a$ sufficiently close to $`\min(a_*,(1+d)/3)`$ from below to meet both inequalities. This gives the stated uniform interval range.

The arithmetic argument reaches the density expansion for the number of starts in the stated range. At the conjectured maximum-gap threshold $d=1$, its modulus and large-product estimates give no exclusion of such starts.

Run [the exact checks](check_finite_range_density.py) with Python 3. They check the least-assignment decomposition in the model and the Bonferroni counts in finite intervals.

## Exact maximal gaps

The two-sided relative comparison also holds for starts whose two endpoints $n$ and $n+H+1$ are squarefree, over the same whole interval and uniform subinterval ranges. Its density is Jiang's $\alpha_2(H+1)$. This counts actual maximal gaps of size $H+1$.

In the small-prime phase, retain only classes in which neither endpoint is divisible by a square of a prime at most $W$. An assigned prime above $W$ cannot hit an endpoint because $p^2>H+1$. For an unassigned prime above $W$, add the two endpoint residues to the forbidden residues. In the model this still gives a probability of at least $M_\sigma^{-1}\exp(-O(H^{1/4}))$ per certificate, since now at most $m+2$ residues are forbidden. Thus the model weight bounds discard a relative $o(1)$ of the actual gap density. For the finite inclusion–exclusion use only the primes up to $Y$. In the model the higher endpoint exclusions multiply this truncated probability by $\prod_{p>Y}(1-2/p^2)=1+O(1/Y)$, and the same Bonferroni estimates apply.

It remains to remove the starts with an endpoint divisible by $p^2$ for some $p>Y$. If the product of $p$ with the assigned primes exceeds $X^a$, apply the large-product extraction with the additional witness at offset $0$ or $H+1$. Its proof uses only the product and the number of distinct witnesses, and the enlarged window has length $H+2$. The initial-start cutoff still uses the successful interior window. If the augmented product is at most $X^a$, each augmented CRT class still has modulus at most $X^{2a+o(1)}$. Summing its density over the endpoints and primes above $Y$ costs at most $2\sum_{p>Y}p^{-2}$ times the unrestricted assignment weight after division by $Q$. This is a relative $o(1)$ by the same model lower bound. Jiang's leading exponent for $\alpha_2(H+1)$ absorbs the $X^{1-a+o(1)}$ exceptional starts, including in the stated subinterval range. These comparisons prove the assertion for exact gaps.

## Shorter subintervals

Both relative comparisons also hold uniformly in every subinterval of length at least $X^\beta$ if

```math
\beta>\max\{3d,\,\vartheta+d\},\qquad \vartheta=1057/4785.
```

For instance, at $d=1/10$ this covers every fixed $\beta>0.3209$. The improvement comes from bounding the large-product exceptions in the subinterval itself.

For an interval $I=(U,U+L]\subseteq[0,X+H+1]$ and $Z\ge2$, count pairs $n\in I$, $q>Z$ with $q^2\mid n$, allowing all positive integers $q$. The asymmetric divisor estimate used here is [Graham and Kolesnik's bound](https://doi.org/10.4064/aa-49-5-435-447). See [(2) in Tóth's paper](https://arxiv.org/pdf/1711.04257#page=1) for the summatory form:

```math
\sum_{q^2m\le t}1=\zeta(2)t+\zeta(1/2)\sqrt t+O_\epsilon(t^{\vartheta+\epsilon}+1).
```

Take the difference at the endpoints and subtract the terms with $q\le Z$, whose count is $L\sum_{q\le Z}q^{-2}+O(Z)$. The term involving $\zeta(1/2)$ is nonpositive. The remaining count is therefore

```math
\ll_\epsilon L/Z+Z+X^{\vartheta+\epsilon}.
```

Choose $a>d$ with $2a+d<\beta$, and set $Z=X^a$. For a large-product certificate, a prime above $Z$ at any of the $H+2$ offsets costs at most $X^{o(1)}(L/Z+Z+X^{\vartheta+\epsilon})$ starts by this bound. Otherwise greedy multiplication of the distinct witnesses extracts a squarefree product $t\in(Z,Z^2]$. All the primes of $t$ exceed $W$. In any interval of length $L$ the corresponding witness classes contain at most $(H+2)^{\omega(t)}(L/t^2+1)$ starts. For any fixed $\eta>0$ the sum of $(H+2)^{\omega(t)}t^{-1-\eta}$ over all such squarefree $t$ is $X^{o(1)}$ by the convergent Euler product. Thus the extracted products cost at most

```math
X^{o(1)}\bigl(L Z^{-1+\eta}+Z^{2+2\eta}\bigr).
```

Take $\epsilon,\eta>0$ small enough that both bounds are $O(LX^{-d-\delta})$ for some fixed $\delta>0$. The same estimates apply to the products augmented by a prime at an endpoint. Since $\beta>2a$, the relative CRT and Bonferroni count of the retained classes and the small-product large-prime bound work on $I$. This proves both comparisons in the asserted range.

There is also an almost-everywhere form on a shorter scale. For $`d<a_*`$ and $2d<\beta<1$, let $L=\lfloor X^\beta\rfloor$ and slide intervals of length $L$ through $[1,X]$ at integer starting positions. Both density comparisons hold outside a proportion $O(X^{-\delta})$ of the intervals for some $\delta>0$ depending on $c,\beta$. Indeed, choose $`d<a<\min(a_*,(1+d)/3,\beta/2)`$. The retained classes have a uniform relative asymptotic in all the intervals, and the small-product classes with large primes have uniform relative $o(1)$ there. The global large-product count, including augmented endpoint certificates, is $X^{1-a+o(1)}$. Each exceptional start belongs to at most $L$ sliding intervals. The mean exceptional count per interval is consequently at most $LX^{-a+o(1)}$. Markov's inequality at threshold $LX^{-(a+d)/2}$ yields an exceptional proportion of at most $X^{-(a-d)/2+o(1)}$. The threshold is relatively negligible for either main density.

## Conditional extension from the abc conjecture

Assuming abc, both relative laws hold for $d<1/2$ on $[1,X]$ and uniformly in all subintervals of length at least $X^\beta$ when $`\beta>\max\{2d,\vartheta+d\}`$. This uses the fixed-polynomial radical consequence of abc. See [Luca and Pomerance, (8)](https://math.dartmouth.edu/~carlp/LucaPomeranceNYJM.pdf#page=5).

For any fixed $u>0$, the number of offsets in $[0,H+1]$ carrying a witness prime above $X^u$ is $o(H)$ uniformly in the start up to $X$. To prove this, take an integer $k>2/u$ and divide the offset window into blocks of a fixed length $J$. If one block contains $k$ such offsets, their shifts within the block give a polynomial $F(x)=\prod_{i=1}^k(x+h_i)$ from a finite family, evaluated at its positive starting integer $x\le X+H+1$. The witnessing primes are distinct for large $X$ since they exceed $J$. Their product divides $F(x)/\mathop{\mathrm{rad}} F(x)$, which is $O_J(x^{3/2})$ by abc with a fixed exponent slack of $1/2$. Their product exceeds $X^{ku}$, a contradiction. The bound $k(H/J+2)$ for the number of such offsets yields the assertion by taking $J$ arbitrarily large after fixing $k,u$.

Given $`\beta>\max\{2d,\vartheta+d\}`$, choose constants $d<a<b<\beta-d$ with $2a<\beta$. Choose $\lambda=b-a+d-\epsilon>d$ for sufficiently small $\epsilon>0$ and $0<u<b-a$. A witness prime above $X^\lambda$ at any offset contributes $O(LX^{-d-\delta})$ starts for some $\delta>0$ by the local square-divisor bound. In a remaining certificate with product exceeding $X^a$, write $S$ for the sum of the base-$`X`$ logarithms of witnesses at most $X^u$. These are $(d+o(1))\log X/\log\log X$ distinct primes by the previous paragraph, so their product is at least the factorial of their number. It follows that $S\ge d-o(1)$.

If $S\ge a$, adding those small logarithms until first reaching $a$ gives a subproduct with logarithm in $[a,b]$. If $S<a$, begin with the other logarithms and stop when their sum first reaches $a-S$. The sum is at most $a-S+\lambda\le b-\epsilon+o(1)$. If it is below $a$, add just enough small logarithms to reach $a$, overshooting by at most $u$. Again the subproduct has logarithm in $[a,b]$. The weighted CRT count of all such subproducts is $X^{o(1)}(LX^{-a+a\eta}+X^{b+b\eta})$ for any fixed $\eta>0$, which has a power saving relative to the main density for small enough $\eta$. This argument also covers an augmented endpoint certificate. We can therefore use the retained least assignments with cutoff $X^a$ and run the same relative count, proving the conditional extension. The sharp maximum-gap bound concerns the larger threshold $d=1$ and remains open.

## Second-order boundary for the unconditional lower bound

Let $\ell=\log\log X$ and suppose that $H$ is an integer with

```math
H=\frac{1}{2\alpha}\frac{\log X}{\ell}
\left(1+\frac{\tau}{\ell}+o(\ell^{-1})\right)
```

for a fixed real $\tau$. If $\tau<\log\pi$, then every interval of length $X$ in the positive integers contains at least $(1-o(1))X\Delta_H$ starts of runs of length $H$ without squarefree integers. If $\tau>\log\pi$, the fraction of the model density carried by least assignments with modulus at most $X$ tends to zero. Both statements use the location of the typical modulus to second order.

First sharpen the phase estimate to $m=\alpha H+o(H/\log H)$ uniformly. Sieving by primes up to $z=(\log H)/8$ has period $H^{1/4+o(1)}$. The other primes up to $W$ remove at most $H\sum_{p>z}p^{-2}+W=O(H/(\log H\log\log H)+W)$ positions, and the omitted Euler product tail costs at most the same order. This gives the stated error in $m$.

For a fixed phase, the unrestricted weight of a witness set $A$ of size $m$ is proportional to $\prod_{p\in A}p^{-2}$. It is the law of independent Bernoulli variables $Z_p$ for $p>W$, with means $b_p=(1+(p/y)^2)^{-1}$, conditioned on $\sum_p Z_p=m$. Here $y$ is the unique positive parameter making $\sum_p b_p=m$. [Jiang's Lemma 2.4](https://arxiv.org/html/2609.09221v4#S2) gives conditioning probability at least a constant times $m^{-1/2}$. The prime number theorem gives $y=(2/\pi+o(1))m\log m$ and, with $g_p=\log(p/y)$,

```math
\sum_{p>W}b_p g_p=o(m),\qquad
\sum_{p>W}b_p g_p^2 e^{|g_p|/4}=O(m).
```

For these estimates, scale the prime sums by $y/\log y$ and use the integrals over $t=p/y$. The count integral is $`\int_0^\infty(1+t^2)^{-1}\,dt=\pi/2`$, and the integral with numerator $\log t$ is zero by $t\mapsto1/t$. The integrands for the count and both moments are integrable. Dyadic intervals and the prime counting upper bound control both tails, using $\log p\ge(\log y)/2$ for $p\ge\sqrt y$. The remaining range $p<\sqrt y$ contributes $O(y^{5/8}\log^2 y)=o(y/\log y)$ even for the second-moment weight. Removing primes at most $W$ changes the count by $o(m)$ and the first moment by $O(W\log y)=o(m)$.

For $|t|\le1/4$, the logarithm of the moment generating function of $\sum_p Z_p g_p$ is at most $t\sum_p b_p g_p+O(t^2m)$, by $\log(1+u)\le u$ and Taylor's bound for $e^{tg_p}$. For each fixed $\epsilon>0$, a sufficiently small fixed $|t|>0$ of either sign gives an exponential bound $\exp(-c_\epsilon m)$ for deviations larger than $\epsilon m$ in absolute value. The conditioning costs only $O(\sqrt m)$, and passing to the exact least-assignment weights costs at most $\exp(O(H^{1/4}))$ in each phase. Consequently, for every fixed $\epsilon>0$, all but an exponentially small fraction of the model density has $|\log\prod_{p\in A}p-m\log y|\le\epsilon m$.

Now $\log y=\ell-\log\pi+o(1)$ and $2m\ell=\log X+2m\tau+o(m)$, uniformly over phases. The small-prime modulus contributes $o(m)$ to the logarithm. For any fixed tolerance, the model density thus concentrates exponentially around

```math
\log M_\sigma=\log X+2m(\tau-\log\pi)+o(m)
```

in the sense that a deviation larger than that tolerance times $m$ has exponentially small relative weight. For $\tau>\log\pi$ this gives the assertion about oversized moduli. For $\tau<\log\pi$, retain only assignments with $M_\sigma\le X\exp(-\delta H)$ for a suitable fixed $\delta>0$. The earlier large-prime weight bound also allows us to keep all assigned primes at most $Y=\exp(H^{1/3})$ while losing a relative $o(1)$. The Bonferroni expansion adds $O(H^{2/3})=o(H)$ to the log modulus, so the rounding error still has an exponential saving in $H$ and the rest of the count is unchanged. This gives the unconditional lower bound for interior runs. Exact maximal gaps at this boundary would require an additional estimate for the endpoint conditions.
