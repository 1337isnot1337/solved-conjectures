# A uniform bound on the number of orbit components seen below a height

Let $R(X)$ be the number of components of the divisor-sum graph with a start in $[2,X]$. There is an absolute $c>0$ such that for all sufficiently large $X$, with $L_X=\log\log X$,
```math
R(X)\le X\exp\!\left(-c\,\frac{L_X^2}{\log L_X}\right).
```
This bounds any collection of pairwise disjoint orbits through that interval. The full conjecture asks whether $R(X)=1$ for every $X\ge2$.

The proof uses the largest-prime chains and uniform prime-tuples sieve of Luca and Pomerance for iterated Euler totients. For divisor sums, a prime factor propagates by the rule $p\mapsto p+1$ only when its exponent is 1. The forward increase of $\sigma$ allows us to remove every path with a repeated large prime anywhere before its endpoint, charging that intermediate integer once. [Luca and Pomerance, proof of Lemma 4 and uniform sieve in Lemma 5](https://math.dartmouth.edu/~carlp/PDF/phiphiINTEGERSfinal.pdf#page=6)

## Removing exceptional paths

Let $V_k(x)$ count the distinct integers $\sigma^k(n)\le x$. Write $L=\log\log x$ and take $1\le k\le\eta L/\log L$, for a sufficiently small absolute $\eta>0$. Set
```math
J=16(k+1)L,\qquad w=(\log x)^{2(k+2)}.
```
All intermediate values $t_i=\sigma^i(n)$ lie at most at $x$. Discard paths for which some $t_i$ has more than $J$ prime factors counted with multiplicity, or is divisible by $q^2$ for a prime $q>w$. As in the [second-iterate estimate](component-representatives.md), the cost in distinct endpoints is at most
```math
O\!\left((k+1)x\left((\log x)^{3/2}(3/2)^{-J}+1/w\right)\right)
  \ll x(\log x)^{-k-1}.
```
Also discard starts $n<x/(\log x)^{k+1}$ for the same bound. Multiple representations of an endpoint can only reduce this cost.

## Bounding the available cofactors

Call a prime exceptional for this counting step if $q\le w$ or $\omega(q+1)<B$, where $B=\sqrt{J\log L}$. The sum of reciprocals of exceptional primes up to $x$ is $O(B+\log((k+2)L))=O(B)$ with absolute constants. For the primes at most $w$, this follows from Mertens' estimate. For the others split at $Z=\exp(\exp(8B))$. The primes through $\min(x,Z)$ contribute $O(B)$. For $Z\le T\le x$, the shifted-prime estimate in the [preceding proof](component-representatives.md) bounds the number with $\omega(q+1)<B$ by $O(2^B T/(\log T)^{3/2})$. Partial summation above $Z$ gives $O(1)$. The same bound is valid when $Z>x$, since there is then no tail. [Ford, Corollary 1](https://arxiv.org/pdf/2101.03440#page=2)

For each retained $t_i$ with $i<k$, all its nonexceptional prime factors occur exactly once. The product of their $q+1$ divides $t_{i+1}$, so their number is at most $J/B$. This bound applies also to every divisor of $t_i$. Let $\mathcal M$ consist of integers through $x$ with at most $J/B$ distinct nonexceptional prime factors. Allowing arbitrary exponents, splitting off the exceptional primes, and using $\sum_{q\le x}1/(q-1)\ll L$ gives
```math
\sum_{m\in\mathcal M}\frac1m
 \le \exp(O(B))\sum_{0\le j\le J/B}\frac{(O(L))^j}{j!}
 \le \exp\!\left(O\!\left(\sqrt{J\log L}\right)\right).
```
All constants in these bounds are absolute.

## Counting a sufficiently long prime chain

Take $p_0$ the largest prime factor of $n$, and write $n=m_0p_0$. It satisfies $p_0\ge x^{1/(2J)}$ since $n\ge\sqrt x$ and $\Omega(n)\le J$. For $0\le i<k-1$, take $p_{i+1}$ the largest prime factor of $p_i+1$ and put $m_{i+1}=(p_i+1)/p_{i+1}$. Inductively $p_i\mid t_i$ and
```math
\log p_i\ge \frac{\log x}{2J^{i+1}}.
```
Indeed the right side even for $i=k-1$ exceeds $\log w$ for large $x$. This holds since $k\log J\le 3\eta L$ and $\log w=2(k+2)L$. Thus $p_i$ occurs exactly once in $t_i$ and $p_i+1\mid t_{i+1}$, whose total number of prime factors is at most $J$. The largest factor of $p_i+1$ gives the next inequality. Every $m_i$ divides $t_i$ for $i<k$, so belongs to $\mathcal M$. For $i\ge1$ it is even since both chain primes are odd.

Fix these $k$ cofactors for a chain that occurs. With $t=p_{k-1}$ the other primes are affine forms in $t$ obtained from $p_i=m_{i+1}p_{i+1}-1$. Write the forms as $A_i t-B_i$ with the last one $t$ itself. Then $A_i=\prod_{j=i+1}^{k-1}m_j$, and $0\le B_i/A_i<1$, since the ratios are sums of reciprocals of successively longer suffix products, each new factor at least 2. At each backwards step the ratio increases by $1/A_i$. The $k$ ratios are distinct. Consequently no two forms are proportional.

Put $M=\prod_{j=0}^{k-1}m_j$ and $T=x/M+1$. The relation $n=m_0(A_0t-B_0)\le x$ implies $t\le T$. In particular $T\ge x^{1/(2J^k)}$, $M\le 2x$, and $T\ll x/M$. Every form is primitive, since a common divisor of its coefficients would divide its prime value, which exceeds $A_i$ at this $t$. A prime covering all residue classes by roots of the forms would have to be at most $k$, by primitivity. The exhibited chain has every value greater than $k$, excluding this possibility. Thus the forms are admissible.

Apply Luca and Pomerance's Lemma 5 to these $k$ forms. Its size condition $k\le\log T/(10\log\log T)^2$ holds uniformly because $\log T\ge(\log x)/(2J^k)\ge\tfrac12\exp((1-3\eta)L)$. The absolute value of the product of the leading coefficients and all pairwise determinants is at most $(4x)^{O(k^2)}$ and is nonzero. Its squarefree part $\Delta$ satisfies $\Delta/\varphi(\Delta)\ll L$, by the same Euler-product bound as for $\sigma(v)/v$. The sieve therefore bounds the number of choices of $t$ for these cofactors by
```math
\frac{x}{M(\log x)^k}\exp\!\left(O(k^2\log L)\right).
```
Indeed the denominator $(\log T)^k$ loses at most $(2J^k)^k$ on replacement by $(\log x)^k$, and the remaining sieve numerator costs $\exp(O(k\log L))$. Each $t$ gives at most one starting integer.

## The range estimate and the component count

Sum over the allowed cofactors, bounding the sum of $1/M$ by taking the reciprocal bound for $\mathcal M$ to the power $k$. Adding the discarded endpoints gives, uniformly in the indicated range,
```math
V_k(x)\ll \frac{x}{(\log x)^k}
 \exp\!\left(C k^{3/2}\sqrt{L\log L}+ C k^2\log L\right)
```
with an absolute $C$. For every fixed $k$ this gives $V_k(x)\ll_{k,\epsilon}x/(\log x)^{k-\epsilon}$. With $\eta$ sufficiently small, the uniform upper bound is at most $x\exp(-kL/2)$ for large $x$.

Finally choose $k=\lfloor\eta L_X/(2\log L_X)\rfloor$. Every trajectory starting at most at $X$ stays below $Y=X(C_1L_X)^k$ through these $k$ steps. This follows inductively from $\sigma(v)/v\ll\log\log v$ and $Y\le X^2$. Since $\log(Y/X)=O(k\log L_X)=o(kL_X)$, the range estimate at $Y$ is at most $X\exp(-cL_X^2/\log L_X)$. Two starts in different components have different values at step $k$. This proves the theorem.

In particular some $c'>0$ satisfies
```math
\sum_{\substack{r\in\mathcal R\\r\ge 100}}
 \frac{\exp(c'(\log\log r)^2/\log\log\log r)}r <\infty ,
```
where $\mathcal R$ contains the least representative of each component. For example, sum on $[2^j,2^{j+1})$ and take $c'<c/2$. For large $j$ the resulting bound is $O(j^{-2})$. This still leaves open whether 2 and 5 lie in the same component. [Full question](README.md)
