# All small denominators and the exceptional set

Let $F=\sum_{i=1}^s c_i x_i^r$ be the [fixed form with uniform local multiplicities](uniform-count.md), with $s=r+1$ and $r\ge3$. This note passes from one denominator mesh to all reduced denominators $q\le Q$, where $Q$ is a power of the variable length. It gives an unconditional singular-series estimate and a conditional bound for the number of exceptions to #1107.

### The singular series

Write $e_q(t)=\exp(2\pi i t/q)$ and

```math
S(q,b)=\sum_{x\bmod q} e_q(bx^r),
\qquad
A(q,n)=q^{-s}\sum_{a\bmod q}^{*}e_q(-an)\prod_i S(q,ac_i).
```

The star restricts to units. For every positive integer $n$, every $Q\ge1$, and fixed $0<\lambda<1/r$,

```math
\mathfrak S(n)=\sum_{q\ge1} A(q,n)\gg_r1,
\qquad
\sum_{q>Q}|A(q,n)|\ll_{r,\lambda,\epsilon} n^\epsilon Q^{-\lambda}
\quad (\epsilon>0).
```

To prove this, call a prime good if it divides neither $r$ nor any $c_i$. At a good prime, for unit $b$, lifting $x$ by multiples of $p^{h-1}$ cancels all contributions of unit $x$ when $h\ge2$. The remaining $x$ are multiples of $p$. Consequently $S(p^h,b)=p^{h-1}$ for $2\le h\le r$ and $S(p^h,b)=p^{r-1}S(p^{h-r},b)$ for $h>r$. Together with $|S(p,b)|\le(r-1)\sqrt p$, this gives $|p^{-h}S(p^h,b)|\le r p^{-h/r}$. Moreover $S(p^h,b)$ depends only on $b\bmod p$ among units. Thus $A(p^h,n)=0$ for $h\ge2$ unless $p^{h-1}\mid n$.

For a good $p\nmid n$ partition the unit frequencies modulo $p$ by cosets of the nonzero $`r`$th powers. Each factor $S(p,ac_i)$ is constant on a coset, and the sum of $e_p(-an)$ over a coset has modulus at most $(1+(d-1)\sqrt p)/d$ with $d=\gcd(r,p-1)$. It follows that $|A(p,n)|\ll_r p^{-(s-1)/2}$. Hence the good primes outside $n$ contribute a convergent product of bounds for the absolute series weighted by $q^\lambda$, since $r/2-\lambda>1$.

At a good $p\mid n$ use $|A(p^h,n)|\le r^s p^{-h/r}$ for every $h\ge1$. The weighted Euler factor is at most $1+O_{r,\lambda}(p^{-(1/r-\lambda)})$. The product over primes dividing $n$ is $O_{r,\lambda,\epsilon}(n^\epsilon)$: for sufficiently large $p$ each factor is at most $p^\epsilon$, and the finitely many others are bounded.

At each bad prime one still has $|p^{-h}S(p^h,ac_i)|\ll_{r,c_i,p} p^{-h/r}$ for unit $a$. To see this, fix $v_p(x)=j$, remove the fixed powers of $p$ from the phase, and put $k=h-rj-v_p(c_i)$. The unit sum vanishes if $k\ge2v_p(r)+2$. Translation of the unit variable by $p^{k-v_p(r)-1}$ preserves each nonzero class modulo $p$. Within such a class it multiplies the phase by a fixed nontrivial $`p`$th root of unity, by binomial expansion. Only $j\ge(h-v_p(c_i)-2v_p(r)-1)/r$ can contribute, and the total proportion of these $x$, including zero, is $O_{r,c_i,p}(p^{-h/r})$. There are finitely many bad primes, so their weighted absolute Euler factors are bounded.

The Chinese remainder theorem makes $A(q,n)$ multiplicative in $q$. This proves the weighted absolute bound, hence the tail estimate. Orthogonality at a prime power, separating frequencies by their reduced denominators, gives

```math
1+\sum_{j=1}^h A(p^j,n)=p^{-h(s-1)}R_{p^h}(n).
```

Products of such factors over arbitrary finite prime sets are bounded below by the [uniform count](uniform-count.md). Absolute convergence therefore gives the claimed positive lower bound for the full series.

### A fixed set of major arcs for a dyadic range

Fix $P=X^{1/r}$ and $0<\theta<1/2$. Let $Q=P^\theta$. Use arcs $|\alpha-a/q|\le Q/X$ around every reduced $a/q$ with $q\le Q$, interpreted on the circle. They are disjoint for large $X$. Use the smooth positive-coordinate sums of the [mesh argument](major-arcs.md), widening the fixed supports so that the density convolution $J(v)$ is positive for every $1\le v\le2$. This is possible by taking each density positive on a neighborhood of $[1/s,2/s]$. By continuity the minimum of $J$ on $[1,2]$ is positive.

In the progression Poisson estimate the ratio $q(1+|\beta|X)/P$ is now $O(P^{2\theta-1})$ on these arcs, where $\beta=\alpha-a/q$. Smoothness therefore gives negligible error even after summing polynomially many arcs. The resulting integral is $P$ times the product of the truncated real integral at $v=n/X$ and $\sum_{q\le Q}A(q,n)$, up to negligible error. The real-integral tail is $O_D(Q^{-D})$ uniformly on $[1,2]$. Taking $\epsilon$ sufficiently small in the singular-series bound gives an error $O_{r,\theta}(P^{1-\delta})$ from replacing both truncated factors, for some $\delta>0$. In particular the signed contribution is $\gg_r P$ at **every integer** $X\le n\le2X$ on this single set of major arcs.

### Conditional exceptional-set transfer

Let $E_r(X)$ count integers in $[X,2X]$ failing the full Erdős–Ivić representation. Suppose the number of solutions in $[1,Y]^{2r}$ of

```math
x_1^r+\cdots+x_r^r=y_1^r+\cdots+y_r^r
```

is $O_{r,\epsilon}(Y^{r+\Delta+\epsilon})$ for every $\epsilon>0$. Then, writing $\kappa=2^{1-r}$, for each fixed $0<\theta<1/2$,

```math
E_r(X)\ll_{r,\theta,\epsilon}
 P^{r+\Delta-2\theta\kappa+\epsilon}.
```

Indeed let $\mathfrak m$ be the complementary arcs. For each fixed coefficient $c_i$, Dirichlet approximation of $c_i\alpha$ gives a reduced denominator $q\ll X/Q$ with $|q c_i\alpha-a|\ll Q/X$. With the Dirichlet cutoff rounded up the last bound can be taken at most $Q/X$. On $\mathfrak m$ we must have $q>Q/c_i$, or else $a/(q c_i)$ lies at a major-arc center after reduction and $\alpha$ is on its arc. Classical Weyl differencing and partial summation now give $|S_i(\alpha)|\ll_{r,\epsilon}P^{1-\theta\kappa+\epsilon}$ on $\mathfrak m$. [Vaughan and Wooley on Weyl's inequality](https://www.math.purdue.edu/~twooley/publ/1999%20huabin.pdf)

Use this supremum for one squared factor. For the remaining $r$ squared factors use Hölder with exponent $r$ and the assumed moment bound: integrating each $|S_i|^{2r}$ counts the displayed equal sums with bounded weights and variables up to $C_r P$, because the common integer coefficient cancels. Parseval bounds the sum over exceptional $n$ of the squared minor-arc Fourier coefficients by $O(P^{r+\Delta+2-2\theta\kappa+\epsilon})$. Each such coefficient has absolute value $\gg_r P$, since the complete representation count vanishes and the major contribution is positive. Division gives the assertion.

Thus a mean-value excess $\Delta<2^{1-r}$ would give a power saving in the exceptional set for that degree. The ideal mean value $\Delta=0$ still allows infinitely many exceptions in this argument. An all-integers result needs additional control of exceptional frequencies.
