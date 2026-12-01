# The reciprocals of the least orbit representatives are summable

Each component of the divisor-sum graph has a least integer at least 2. Let $\mathcal R$ consist of these representatives, and let $V_2(x)$ count the distinct values $\sigma^2(n)\le x$. We prove, for every $\epsilon>0$,
```math
V_2(x)\ll_\epsilon \frac{x}{(\log x)^{2-\epsilon}},\qquad
|\mathcal R\cap[2,x]|\ll_\epsilon\frac{x}{(\log x)^{2-\epsilon}}.
```
In particular $\sum_{r\in\mathcal R}1/r$ converges. This conclusion also holds for **any** collection of starts in pairwise disjoint components. The question whether $\mathcal R$ contains any element beyond 2 is the full conjecture.

Luca and Pomerance proved a range bound of this scale for the second **Euler totient** iterate. Divisibility of the totient of a divisor is helpful there. In the divisor-sum argument below, exact occurrences of primes are obtained by discarding repeated large factors in the input and the intermediate value. [Luca and Pomerance, *On the range of the iterated Euler function*, Theorem 1](https://math.dartmouth.edu/~carlp/PDF/phiphiINTEGERSfinal.pdf)

## A sieve bound for shifted primes

Write $L=\log\log x$. Fix $0<\delta<1/4$, put $z=\exp((\log x)^\delta)$ and $b=\delta/8$. Let $S$ consist of the primes $q>z$ for which $\omega(q+1)\ge bL$, where $\omega$ counts distinct prime factors. We use
```math
\sum_{\substack{q\le x\\q\notin S}}\frac1q\le\delta L+O(1).
```
Indeed the primes through $z$ give $\delta L+O(1)$. For $z\le T\le x$, Ford's shifted-prime bound, Corollary 1 with shift 1, summed with weight $2^{-k}$ for $k=\omega((q+1)/2)$ at odd primes $q$, gives
```math
\sum_{2\lt q\le T}2^{-\omega((q+1)/2)}
 \ll T/(\log T)^{3/2}.
```
Here the exponential series in the corollary gives a factor $O((\log T)^{1/2})$ on top of $T/(\log T)^2$. The condition $\omega(q+1)<bL$ therefore allows at most $O(2^{bL}T/(\log T)^{3/2})$ primes up to $T$. Since $2^{bL}\le(\log T)^{1/8}$, partial summation bounds the reciprocal contribution above $z$ by $O(1)$. [Ford, *A Hardy–Ramanujan type inequality for shifted primes and sifted sets*, Corollaries 1 and 3](https://arxiv.org/pdf/2101.03440#page=2)

Write $\omega_S(v)$ for the number of distinct prime divisors of $v$ in $S$. For fixed $R\ge0$, we next claim that, uniformly in $3\le T\le x$,
```math
\#\{p\le T:\omega_S(p+1)\le R\}
 \ll_R 1+\frac{T}{(\log T)^2}(\log x)^\delta L^R .
```
Form a random allowed set $E$ by including all primes outside $S$, and including each prime in $S$ up to $x$ independently with probability $1/L$. Every odd prime counted on the left has probability at least $L^{-R}$ that all factors of $(p+1)/2$ are allowed. For each $E$, Ford's Corollary 3 summed over all $k\ge1$ bounds the number of odd primes with all these factors allowed by a constant times
```math
\frac{T}{(\log T)^2}\exp\left(\sum_{\substack{q\le T\\q\in E}}1/q\right).
```
The expectation of the exponential is $O((\log x)^\delta)$. The mandatory primes contribute this much by the reciprocal bound, and the other factor is at most
```math
\prod_{\substack{q\le T\\q\in S}}\left(1+\frac{e^{1/q}-1}{L}\right)\ll 1
```
by Mertens' reciprocal-prime estimate. This proves the claim, including the prime 2 separately.

## Counting the second-iterate range

Take a represented endpoint $y=\sigma(t)\le x$ with $t=\sigma(n)$, so $n\le t\le x$. Let $\Omega$ count factors with multiplicity. There are $O(x/(\log x)^4)$ endpoints with $\Omega(y)>16L$. Indeed $\sum_{v\le x}(3/2)^{\Omega(v)}\ll x(\log x)^{3/2}$ by bounding the sum by $x$ times the reciprocal Euler product. Markov's inequality gives the assertion.

Put $w=(\log x)^5$. Discard paths having a prime square $q^2$ with $q>w$ dividing $n$ or $t$. The total cost in **distinct endpoints** is $O(x/w)$, since there are $O(x\sum_{d>w}d^{-2})$ bad integers at either level and each determines its endpoint. We may count the remaining paths with $\Omega(y)\le16L$.

Each prime $q\in S$ dividing $t$ occurs exactly once, since $z>w$ for large $x$. Thus $\sigma(t)$ has all the factors $q+1$ simultaneously, with multiplicity as a product. Each contributes at least $bL$ prime factors. There are at most $R=\lceil16/b\rceil$ such $q$. Each prime $p>w$ dividing $n$ also occurs exactly once, hence $p+1$ divides $t$. Distinct such $p$ have **disjoint** sets of divisors in $S$ of their $p+1$, since a shared $q$ would give $q^2\mid t$. Two restrictions follow.

- Every prime $p>w$ dividing $n$ has $\omega_S(p+1)\le R$.
- At most $R$ primes $p>w$ dividing $n$ have $\omega_S(p+1)\ge1$.

Let $\mathcal B$ consist of the primes $p\le w$ and the primes for which $\omega_S(p+1)=0$. Its reciprocal mass through $x$ is at most $2\delta L+O(1)$. Indeed the primes through $W=\exp((\log x)^{2\delta})$ contribute this much, and above $W$ the sieve claim with $R=0$ gives $O((\log x)^\delta/\log W+1)$ by partial summation. Therefore the cofactors $m\le x$ with at most $R$ distinct prime divisors outside $\mathcal B$ satisfy
```math
\sum_m \frac1m \ll_R
 \prod_{\substack{p\le x\\p\in\mathcal B}}(1-1/p)^{-1}
 \sum_{j=0}^R\frac1{j!}\left(\sum_{p\le x}\frac1{p-1}\right)^j
 \ll_R (\log x)^{2\delta}(1+L)^R .
```

Set $Z=x^{1/L^2}$. Integers $n\le x$ with no prime divisor above $Z$ number at most $x\exp(-L^2+O(L))$. To see this, use Rankin's bound $x^s\prod_{p\le Z}(1-p^{-s})^{-1}$ with $s=1-1/\log Z$. The product has logarithm $O(L)$ since $p^{1-s}\le e$ there and the terms from higher powers sum to $O(1)$.

For the remaining $n$, write $n=Pm$ with $P>Z$ its largest prime. Each admissible $m$ is included in the reciprocal sum above. For fixed $m$, the sieve claim at $T=x/m\ge Z$ shows there are at most
```math
\ll_R \frac{x}{m}(\log x)^{-2+\delta}(1+L)^{R+4}
```
choices for $P$, by the first restriction and $\log T\ge(\log x)/L^2$. Summing over $m$ bounds the remaining endpoints by $x(\log x)^{-2+3\delta+o(1)}$. Choosing $3\delta<\epsilon$ proves the range estimate.

## Passing from endpoints to whole components

Every $n\le X$ has $\sigma^2(n)\ll X(\log\log X)^2$ for large $X$. For completeness, $\sigma(t)/t\le\prod_{p\mid t}(1-1/p)^{-1}\ll\log\log t$. The primes through $\log t$ contribute this bound by Mertens' product estimate, and the reciprocals of larger prime factors of $t$ sum to $O(1)$ since $\omega(t)\le\log t/\log2$. Apply the bound twice.

Starts in pairwise disjoint components have distinct second iterates. The range bound at $x\asymp X(\log\log X)^2$, with a smaller $\epsilon$, gives the representative count. Partial summation now gives
```math
\sum_{\substack{r\in\mathcal R\\r>X}}1/r
   \ll_\epsilon (\log X)^{-1+\epsilon}
   \qquad(0<\epsilon<1).
```
This permits infinitely many components with a summable sequence of least members. It also permits one component. [Full problem and claim](README.md)
