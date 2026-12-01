# Point profiles of constant-deficit designs

Fix a deficit $C>0$. At most $X^{1/2+o(1)}$ integers $v\le X$ admit a design of minimum block size at least $\sqrt v-C$ in which **every point lies on the same number of blocks of each size**. This includes designs with transitive point automorphisms and designs in which all blocks have just one size. Prime-order affine planes on $p^2$ points show that the exponent is sharp. The statement concerns transitivity of the design before any embedding. The [plane-order result](transitive-density.md) concerns transitivity of a possible ambient plane and uses different hypotheses.

For a point, its profile records how many blocks of each size contain it. Partition the points by their profiles and write $g$ for the greatest common divisor of the nonempty class sizes. The following conclusions hold simultaneously for every design with deficit at most $C$ at each point count considered.

- For $0\le\theta\le1$ and fixed $c>0$, at most $X^{1-\theta/2+o(1)}$ point counts up to $X$ admit a witness with $g\ge c v^{\theta/2}$. In particular $g\ge c\sqrt v$ is already restricted to $X^{1/2+o(1)}$ counts.
- For every $\eta>0$, some bound $M(C,\eta)$ suffices for $g$ outside a set of point counts of upper density at most $\eta$.
- A set of point counts of **positive natural density** forces $g=1$. On these sizes every prime-order automorphism of every candidate design fixes a point. Indeed the orbits of a fixed-point-free prime-order element would all have size that prime and lie inside profile classes. More generally every semiregular automorphism group has order dividing $g$.

## A divisor from the line count

Put $n=\lfloor\sqrt v\rfloor$, write $m$ for the minimum block size and $b$ for the number of blocks. All block sizes lie in an interval $[n-A,n+A]$ for an integer $A$ depending only on $C$. Indeed a point outside any given block of size $k$ lies on at least $k$ distinct blocks. Each uses at least $m-1$ other points, so $k\le(v-1)/(m-1)\le n+O_C(1)$. The lower bound follows from the assumed minimum. Counting all ordered point pairs gives
```math
b\le \frac{v(v-1)}{m(m-1)}\le v+O_C(n).
```
By the de Bruijn–Erdős theorem $b\ge v$, with equality only for a near-pencil or a projective plane. The first has minimum two and fails for large $v$. The second has $v=q^2+q+1$ and gives only $O(\sqrt X)$ sizes up to $X$. Hence we may assume $1\le b-v\le K_C n$. [de Bruijn and Erdős, Theorem 1](https://www.renyi.hu/~p_erdos/1948-01.pdf)

Let $b_k$ be the number of size-$`k`$ blocks. Summing coordinate $k$ of the point profiles gives $g\mid k b_k$. Put $P_n=\prod_{i=-A}^A(n+i)$ for $n>A$, and $d=\gcd(g,P_n)$. For every actual $k$, $\gcd(g,k)$ divides $d$, so $g/d$ divides $b_k$. Therefore $g/d$ divides $b-v$ as well, since $g\mid v$. In particular there is a divisor $d\mid P_n$ with
```math
d\mid v,\qquad d\ge \frac{g}{K_C n}.
```
This divisibility uses only the original design and still applies if the profile classes have no group action.

## Using the ambient block count

The embedding theorem strengthens the divisor constraint. For every sufficiently large $n$ the order of an ambient plane is $q=n+d$ with $0\le d\le D$ for a fixed $D=D(C)$. The number $h$ of its lines meeting the design in at most one point is at most a fixed $H=H(C)$ by the [exceptional-line count](block-sizes.md#two-incidence-moments). Every other line traces one block, so $b=V(n+d)-h$ with $V(q)=q^2+q+1$. This step also applies when $b=v$. [Shrikhande and Singhi, Theorem 1.1](https://doi.org/10.1007/BF02579251)

Since $g\mid k b_k$ and $k\mid P_n$ for every occurring size, we have $g\mid b P_n$ on summing. Define the fixed monic integer polynomial
```math
W(z)=\prod_{i=-A}^A(z+i)
\prod_{d=0}^{D}\prod_{h=0}^{H}\big(V(z+d)-h\big).
```
Uniformly for all witnesses in the shell,
```math
g\mid \gcd(v,W(n)).
```
For large $n$ the positive integer $W(n)$ is of polynomial size, hence has $n^{o(1)}$ divisors by the ordinary divisor bound. Every candidate $g\ge c v^{\theta/2}$ is at least $c n^\theta$ and gives at most $O_c(1+n^{1-\theta})$ multiples per shell. Summing up to $\sqrt X$ proves the first count. Identical profiles give $g=v$, so the count applies at $\theta=1$. Affine planes on $p^2$ points, with $p+1$ lines of size $p$ through each point, supply order $\sqrt X/\log X$ distinct counts.

## The positive-density obstruction

Write $R(p)$ for the number of residues $a$ modulo a prime $p$ with $W(a)=0$. The set of point counts satisfying $\gcd(v,W(\lfloor\sqrt v\rfloor))=1$ has natural density
```math
\prod_{p}\left(1-\frac{R(p)}{p^2}\right)>0.
```
For any fixed modulus $m$, the residue pair $(\lfloor\sqrt v\rfloor,v)$ is uniformly distributed modulo $m$ as $v$ ranges through initial intervals. In a full shell, each residue class of $v$ has $(2n+1)/m+O(1)$ representatives. Summing the shell lengths in each residue of $n$ gives the claim, since the final incomplete shell costs $O(\sqrt X)$. Thus sieving a fixed finite set of primes yields its stated partial product by CRT.

To bound the omitted primes put $N=\lfloor\sqrt X\rfloor$. For primes $Y<p\le N$, at most $O_C(N/p+1)$ roots $n\le N$ have $p\mid W(n)$ since $W$ is monic of fixed degree. Each such shell has $O(N/p+1)$ multiples of $p$. Summing over these primes costs $O_C(N^2/Y+N\log N)$. For $p>N$ and each sufficiently large $n\le N$, at most $O_C(1)$ such primes divide $W(n)$ by its polynomial size, and each yields $O(1)$ point counts in the shell. Finitely many integer zeros of $W$ contribute only finitely many sizes. Let $X$ and then $Y$ increase to obtain the product. It is positive since $R(p)\le\min(p,\deg W)$, every factor is positive and $\sum_p R(p)/p^2<\infty$.

The same tail estimate shows that large prime divisors of the gcd affect arbitrarily small upper density. After restricting to a finite list of primes, high exponents also have small density since $p^a\mid v$ has density $p^{-a}$. This proves the asserted bound $M(C,\eta)$ and the positive-density conclusion for $g=1$.

This obstruction is attained in intervals where designs exist. For fixed $C\ge2$ and every sufficiently large prime $n$, there are $n^{1-o(1)}$ sizes between $n^2$ and $n^2+n$ admitting a constant-deficit witness yet admitting **no** such witness with a fixed-point-free element of prime order. Indeed for any of those sizes delete $V(n)-v\le n+1$ points from a conic in the field plane; all remaining blocks have size at least $n-1>\sqrt v-2$. To count the sizes with gcd one, inclusion-exclusion gives $(n+1)\varphi(W(n))/W(n)+O(2^{\omega(W(n))})$, where $\omega$ counts distinct prime factors. The error is $n^{o(1)}$ by the divisor bound, while the totient ratio is at least $2^{-\omega(W(n))}=n^{-o(1)}$. This distinguishes symmetry of the ambient plane from symmetry of witnesses even on the same sizes. Designs with unequal profiles and no semiregular action remain candidates for the full conjecture.
