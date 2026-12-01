# A logarithmic saving for the full counting function

For every fixed $\epsilon>0$ the number of primary pseudoperfect integers up to $X$ satisfies

```math
 A(X)\ll_\epsilon \frac{\sqrt X}{(\log X)^{1/2-\epsilon}}.
```

This quantitative version of the little-oh estimate uses the same modular hyperbola. The additional saving comes from measuring how many moduli actually have their largest prime close to the varying prime. Those moduli require a shorter sieve. [Underlying full-support argument](little-oh-count.md)

## Smooth factors and close pairs

Work on $[X,2X]$ and write $W=\log X$, $L=\log W$ and $\sigma=\sqrt{\log L}/L$. Discard the solutions whose dyadic prime occupancy exceeds $L$ and the solutions with largest prime $p>X^{3/8}$. Their total is $O_B(\sqrt X/W^B)$ for each fixed $B$ by the cluster tail and the earlier power saving. Use $K=1+4\lceil L\rceil$. The balanced factorization $n=ape$ has $d=ap,e\in[\sqrt X/K,K\sqrt{2X}]$, and $a\ge X^{1/8}/K$. Each candidate $d$ belongs to at most $1+K^2$ solutions. [Cluster tail](square-root-count.md) · [Large prime tail](large-final-prime.md)

We may require $a$ to have a prime factor at least $y=X^\sigma$ with an error $O_B(\sqrt X/W^B)$ for every fixed $B$. Otherwise the product $d_y$ of all primes at most $y$ dividing $d$ is at least $a\ge X^{1/9}$. For $Y=K\sqrt{2X}$ and $\lambda=t/\log y$, expansion over squarefree divisors gives

```math
 \frac1Y\sum_{d\le Y}d_y^\lambda
 \le \prod_{\ell\le y}\left(1+\frac{\ell^\lambda-1}{\ell}\right)
 \le \exp(Ct e^t).
```

Products here run over primes. For the last bound use $\ell^\lambda-1\le\lambda e^t\log\ell$ and $\sum_{\ell\le y}\log\ell/\ell\ll\log y$. With $t=\tfrac12\log(1/\sigma)$, Markov bounds the exceptional fraction by $\exp(-t/(9\sigma)+Ct e^t)$. The negative exponent has magnitude asymptotic to $L\sqrt{\log L}/18$ and the positive term is lower order. This absorbs $K^3 W^B$ for any fixed $B$.

Write $q=P^+(a)\ge y$ and $P=2K\sqrt X/a\ge p>q$. Set $g=1-\log q/\log P$ and $G_0=W^{-1/2}$. If $g<G_0$, then $p^{1-G_0}<q<p$. The sum over such pairs of $1/(pq)$ is $O((1+\log(1/\sigma))(G_0+1/(\sigma W)))$. Indeed the reciprocal-prime Mertens estimate with error $O(1/\log u)$ gives the inner sum over $q$ as $O(G_0+1/\log p)$, and $p\ge y$. Counting multiples $d$ and applying spacing costs $O(K^3\sqrt X)$ times this fraction. The resulting contribution is $\sqrt X W^{-1/2+o(1)}$.

## A uniform sieve as the size separation varies

Split the remaining moduli into ranges $G\le g<2G$ for dyadic multiples $G$ of $G_0$ up to $1/4$. Pool the remaining $g$ in a last range with lower endpoint between $1/8$ and $1/4$. Each range has $G_0\le G\le1/4$ and all its prime factors of $a$ are at most $P^{1-G}$. Throughout, $P\ge X^\sigma$. Fix an arbitrarily small constant $0<\delta<1/8$. We can take sieve level

```math
                        z=\exp(G W^{1-\delta}).
```

Here are the parameter checks for the short inverse-sum and box estimates. Group $a/q$ into blocks bounded by $P^{1-G}$. The number $r$ of differences is at most $C/\sigma$, so $4^r=\exp(O(L/\sqrt{\log L}))=W^{o(1)}$, uniformly in the range. For $h\le z^2$ the input length after fixing a pair of classes modulo $h^2$ satisfies $N=P/h^2+O(1)\ge P\exp(-5GW^{1-\delta})$. Take $H=\lfloor\exp(G\sigma W/8)\rfloor$. Then $Hb_i\le N$ and $H<q$. The fraction of tuples with collisions at $q$ is $O(4^r(H^{-1}+q^{-1}))$. For good tuples the terminal normalized sum is $O(2^r(q^{-1}+q\log(2q)/N))$, by the root count in the short-sum lemma. Both bounds are $O(\exp(-cG\sigma W))$ uniformly, since $q\le P^{1-G}$ and $q\ge X^\sigma$.

The absolute constant in one differencing inequality gives a factor at most $C_1^{2^r}$ after raising to the final power: this follows by induction from the squared inequality and convexity, absorbing the factor two in the sum of the diagonal and the correlations at each stage. Taking the $2^r$-th root therefore bounds the original normalized sum by $C_2\exp(-cG\sigma W/2^r)$. Here $\sigma/2^r=W^{-o(1)}$. The bound is uniform for every frequency coprime to $q$. [Block differencing and the terminal estimate](short-inverse-sums.md)

Take the discrepancy cutoff $J=\lfloor\exp(GW^{1-\delta/2})\rfloor<q$. The discrepancy error per pair of classes is $O(P\exp(-cGW^{1-\delta/2}))$. Indeed the low-frequency sums above are smaller even after multiplication by $\log J$, and the reciprocal cutoff contributes $O(P/J)$. There are $O(K^2)$ full periods of the output interval and at most one incomplete period. The elementary unit-count error $O(K^2 2^{\omega(a)})$ is also admissible: $\omega(a)\ll W/L$ by the factorial bound and $P\ge\exp(\sigma W)$. Rounding lengths costs $O(K^2+P/a^2)$ and $a\ge X^{1/8}/K$. Thus for the aggregate rejected classes the error bound has an additional factor at most $h^4$. Summing the Selberg errors through $h\le z^2$ costs at most $O(z^{14})$ times the per-class bound, which still gives $O(P/W^{10})$ uniformly even at $G_0$. All sieving primes are smaller than $p$.

The unchanged sieve denominator bound $G_{\rm sieve}\gg(\log z)^2(\varphi(a)/a)^2$ now gives, per $a$ in this range, at most

```math
 O\!\left(\frac{K^2 L^2 P}{G^2 W^{2-2\delta}}+\frac{P}{W^{10}}\right)
```

solutions. The unrestricted modulus sum alone would lose a power of $1/G$ too many. [Box calculation](little-oh-count.md) · [Elementary Selberg weights](quarter-power-prime.md)

## How much harmonic mass has a short sieve?

Put $U=2K\sqrt X$, so $P=U/a$. For a range with $G\le1/4$ and $g<2G$ one has $P^{1-2G}\le q\le P$. Writing $a=qv$ forces

```math
             U/q^{1+1/(1-2G)}\le v\le U/q^2 .
```

For each fixed $q$ the sum of $1/v$ on this interval is at most $1+O(G\log q)$, including when the lower endpoint is below one. Thus

```math
 \sum_{a\ {
m in\ range}}\frac1a
 \ll \sum_{y\le q\le X}\frac{1+G\log q}{q}
 \ll 1+\log(1/\sigma)+GW\ll GW .
```

In the pooled final range, $G\ge1/8$, the unrestricted harmonic sum $O(W)$ already suffices. The total from a range is consequently $O(\sqrt X W^{-1+2\delta+o(1)}/G)$ plus its negligible sieve error. The geometric sum of $1/G$ is $O(1/G_0)$. Combine this with the close-pair count and take $2\delta<\epsilon$ to obtain the claimed dyadic bound. Summing dyadically proves the result up to $X$, for instance treating numbers below $\sqrt X$ with the unrestricted square-root bound. The argument supplies an upper count and leaves the infinitude assertion open. [Full problem](https://www.erdosproblems.com/313)
