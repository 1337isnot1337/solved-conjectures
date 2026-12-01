# Ruling out fixed-point-free prime-power symmetries at almost all orders

For a set of positive integers $n$ of natural density one, **every collineation of prime-power order of every projective plane of order $n$ fixes an odd number of points**. In particular even a single fixed-point-free element of prime-power order is impossible there. The point-transitive exclusion follows again, since a nontrivial finite transitive permutation group contains a fixed-point-free element of prime-power order. An affirmative answer to #665 therefore needs a positive lower density of orders with marked planes in which each individual prime-power symmetry fixes a point. [Fein, Kantor and Schacher](https://pages.uoregon.edu/kantor/PAPERS/BrauerGroups.pdf) · [connection to the original problem](README.md)

The extra arithmetic fact needed beyond the [linear divisor sieve](central-collineations.md) is that for almost all $n$, *every* prime $\ell$ dividing $V(n)=n^2+n+1$ has a quadratic nonresidue prime $p\bmod\ell$ dividing $n$ exactly once. In particular the exceptional prime factor may grow beyond $n$. We handle this range using $m=V(n)/\ell$.

## The local sieve bounds

Count $n\le X$, omitting any divisible by $p^2$ for $p>W$. This has upper density at most $\sum_{p>W}p^{-2}$, which tends to zero. Fix $W\ge7$ for now. For $Y$ large define
```math
H_Y(t)=\sum_{\substack{W\lt p\le Y,\ p\equiv1\bmod4\\(t/p)=-1}}\frac1p.
```
The symbol is the Legendre symbol. Let $\rho(m)$ count roots of $V$ modulo $m$. Write $g(m)=\prod_{p\mid m}(1-\rho(p)/p)^{-1}$. In particular $\rho(3)=1$, and for other primes $\rho(p)$ is two if $p\equiv1\bmod3$ and zero otherwise. We need the following two average bounds with an absolute $\eta>0$. If $R$ is large and $\log Y=\sqrt{D}$ with $1\ll D\le\log R$, then
```math
\sum_{\substack{R<\ell\le2R\\\ell\ {\rm prime}}} e^{-H_Y(\ell)}
 \ll_W \frac{R}{\log R}D^{-\eta},
\qquad
\sum_{R\lt m\le2R}\rho(m)g(m)e^{-H_Y(m)}
 \ll_W R D^{-\eta}.
```

For the first bound independently select each prime from the defining range and progression with probability $1-\exp(-1/p)$. For each $t$, the probability that none of the selected primes makes $t$ a nonsquare is $e^{-H_Y(t)}$. The product $d$ of the selected primes has expected logarithm $O(\log Y)$ by Mertens' estimate. Thus $d>R^{1/4}$ has probability $O(\log Y/\log R)\ll D^{-1/2}$. On that event use the ordinary prime upper bound. For $d\le R^{1/4}$ the fraction of reduced classes modulo $d$ passing the tests is $2^{-\omega(d)}$. Brun–Titchmarsh gives at most $O(2^{-\omega(d)}R/\log R)$ primes in them. The expectation of this fraction over the selection is
```math
\prod_{\substack{W\lt p\le Y\\p\equiv1\bmod4}}\left(1-\tfrac12(1-e^{-1/p})\right)
 \ll_W (\log Y)^{-1/4}.
```
This proves the first bound. We use Mertens' estimate in fixed progressions, Brun–Titchmarsh, and the standard upper sieve for an interval avoiding a bounded number of classes at each prime. [Montgomery and Vaughan](https://doi.org/10.1112/S0025579300004708) · [Tao and Teräväinen, Lemma 3.2](https://doi.org/10.1112/jlms.12663)

For the second bound first omit $g$. The weight $\rho(m)$ is at most the number of representations of $m$ by $Q(a,b)=a^2-ab+b^2$. Indeed each root $r$ gives the distinct index-$`m`$ ideal $(m,\omega-r)$ of the Euclidean Eisenstein ring $\mathbb Z[\omega]$, where $\omega^2+\omega+1=0$. The quotient is evaluation at $r$ modulo $m$. A generator has norm $m$, and distinct ideals give different generators. For $m\le2R$ all representing pairs lie in a box with side $O(\sqrt R)$. In particular $\sum_{m\le 2R}\rho(m)=O(R)$. [Eisenstein factorization and norm](https://www-users.cse.umn.edu/~garrett/m/mfms/notes_c/factorization_zetas.pdf)

For any prime selected above, at most $1/2+O(1/p)$ of the residue pairs $(a,b)$ make $Q(a,b)$ zero or a square. For a split prime the norm is a product of two independent linear coordinates and every nonzero value occurs $p-1$ times. For an inert prime it is the field norm from $\mathbb F_{p^2}$ and every nonzero value occurs $p+1$ times. For $d\le R^{1/4}$ each pair of classes modulo $d$ contributes $O(R/d^2)$ pairs to the box. The Chinese remainder theorem and the same random selection therefore bound the unweighted sum with $\rho$ by
```math
O_W\left(R\big((\log Y)^{-1/4}+\log Y/\log R\big)\right).
```
Indeed changing the local allowed fraction $1/2$ to $1/2+O(1/p)$ changes the logarithm of the expected product by $O(\sum_p 1/p^2)$. For larger $d$ use the full box bound.

Finally $\sum_{m\le 2R}\rho(m)g(m)^2\ll R$. To see this expand $g(m)^2\le\sum_{d\mid m,\ d\ {\rm squarefree}}C^{\omega(d)}/d$ for an absolute $C$. For squarefree $d$, $\rho(dj)\le2^{\omega(d)}\rho(j)$: roots at split primes lift uniquely, and at three there are no roots modulo nine. The convergent sum of $(2C)^{\omega(d)}/d^2$ finishes the estimate. Cauchy–Schwarz, using $0\le e^{-H}\le1$, proves the second average bound for instance with $\eta=1/16$.

## The prime and its complementary divisor

Any fixed prime $\ell$ fails to have a witness only on a density-zero set of $n$, using the divergent reciprocal sum in a fixed nonsquare progression modulo $\ell$. All primes dividing $V(n)$ are odd. For growing $\ell$ divide the primes into the following ranges.

*Small prime divisor.* For $T<R<\ell\le2R$ up to $\ell\le X/\sqrt{\log X}$ put $N=X/R$ and $D=\min(\log R,\log N)$. There are at most two classes $n\bmod\ell$ to check. In each class, if no witness exists, the parameter along the progression avoids one residue modulo each prime counted by $H_Y(\ell)$, with $\log Y=\sqrt D$. Such a $p$ dividing $n$ would divide it exactly once and reciprocity gives $(p/\ell)=(\ell/p)=-1$. The interval sieve bounds the count per class by $O(N e^{-H_Y(\ell)})$. The first average bound now gives $O_W(XD^{-\eta}/\log R)$ per dyadic interval. Up to $R=\sqrt X$ their sum is $O_W(X/(\log T)^\eta)$ by summing $(\log R)^{-1-\eta}$ on dyadic scales. For larger $R$ the denominator $\log R$ is comparable to $\log X$, and summing $(\log(X/R))^{-\eta}$ on these scales costs $O((\log X)^{1-\eta})$.

*Middle range.* For $X/\sqrt{\log X}<\ell\le X\sqrt{\log X}$ the elementary bound per prime is $2(X/\ell+1)$. There are $O(\log\log X)$ dyadic blocks each contributing $O(X/\log X)$ from $X/\ell$. The terms $1$ sum to $O(X/\sqrt{\log X})$ by the prime upper bound. This whole range is $o(X)$.

*Large prime divisor.* Here $m=V(n)/\ell\le2X/\sqrt{\log X}$. Group $m$ into dyadic intervals $(M,2M]$, put $N=X/M$, and take $D=\min(\log M,\log N)$. For each root $r\bmod m$ write $n=r+mt$. The complementary quotient is the integer polynomial
```math
\ell=mt^2+(2r+1)t+V(r)/m.
```
For primes $p\nmid m$, its zeros occupy $\rho(p)$ classes modulo $p$. Primality of $\ell>X\sqrt{\log X}$ excludes these classes for $p\le N$. If $p$ occurs in $H_Y(m)$ there is one additional forbidden class $r+mt=0\bmod p$. It is distinct from the previous classes as $V(0)=1$. Indeed $p\mid n$ would imply $\ell m\equiv1\bmod p$ and hence $(p/\ell)=(m/p)=-1$. Ignoring the primes dividing $m$, the interval sieve gives for this root at most
```math
O\left(\frac{N}{\log N}\,g(m)e^{-H_Y(m)}\right)
```
possibilities. Here $\prod_{p\le N}(1-\rho(p)/p)\ll1/\log N$ by the split-prime progression modulo three. Inserting one more forbidden class reduces that product by a factor at most $e^{-1/p}$. Intervals of length up to $N+1$ can be padded and the small bounded changes in cutoffs only change absolute constants.

Multiply by $\rho(m)$ and use the second average bound. The cost per dyadic interval is $O_W(X D^{-\eta}/\log N)$. Bounded $m$, including $m=1$, cost $O_W(X/\log X)$ for each fixed $m$ by the same quadratic primality sieve alone. For $M\le\sqrt X$, summing $(\log M)^{-\eta}$ and using $\log N\gg\log X$ gives $o(X)$. For $M>\sqrt X$, sum $(\log N)^{-1-\eta}$ on dyadic scales from $\log N\ge\frac12\log\log X-O(1)$ to obtain $O_W(X/(\log\log X)^\eta)$. Letting $X$, then $T$, then $W$ tend to infinity proves the arithmetic assertion.

## Prime-power permutations

Suppose a collineation $\sigma$ of a plane of order $n$ has order a power of an odd prime $\ell$, and some $p$ dividing $n$ exactly once is a nonsquare modulo $\ell$. Let $k$ be the number of nontrivial point cycles. The point-line incidence matrix $A$ is invertible over the rationals and intertwines the actions, since $A^TA=AA^T=nI+J$. All powers of $\sigma$ therefore have equal point and line fixed counts, so the multisets of cycle lengths agree.

With $\zeta$ a primitive $`\ell`$th root of unity, each nontrivial cycle gives one eigenvector of eigenvalue $\zeta$, having successive powers of $\zeta$ as entries on the cycle, in compatible orientation, and zero elsewhere. Fixed points give none. In these point and line bases the restriction of $A$ has a square matrix $B$ over $\mathbb Z[\zeta]$, since each output coefficient is read from a representative entry. The basis Gram matrices are diagonal with the cycle lengths as entries. The all-ones operator vanishes on these spaces. Taking determinants in $`B^*D_{\rm point}B=nD_{\rm line}`$ cancels the products of the cycle lengths and gives
```math
\overline{\det B}\det B=n^k.
```
The prime $p\ne\ell$ is unramified in the cyclotomic field. Each prime ideal above $p$ is stable under conjugation because some power of $p$ is $-1\bmod\ell$, so inversion on $\zeta$ is a power of Frobenius. Its valuation of the left side is even, forcing $k$ even. All nontrivial cycles have odd lengths, hence the number of fixed points is odd. This is the same norm obstruction underlying the prime-order criterion. [Lander](https://doi.org/10.1112/jlms/s2-24.2.193)

If a prime-power element has no fixed points, all cycle lengths are multiples of $\ell$, so $\ell\mid V(n)$. If its fixed count is positive and even, the fixed-line and quadrangle argument of the [linear sieve](central-collineations.md) still gives $\ell\mid n(n-1)$: all nonfixed orbits on an invariant line have size divisible by $\ell$. For density-one $n$ the quadratic and linear sieves now supply the needed witness in both cases. A power of two always has odd fixed count since the plane has an odd number of points. This proves the assertion.

In the [finite certificate check](check_residue_witnesses.py), among $3\le n\le20{,}000$ exactly 2,498 pass the stronger explicit requirement of an exact-valuation-one nonsquare witness for each odd prime dividing $n(n-1)V(n)$. For example at $n=35$ the divisor primes are $5,7,13,17,97$. Witnesses are respectively $7,5,5,5,5$. The density conclusion comes from the sieve estimates. Neither the fixed-point property nor the finite examples decide which orders support planes.
