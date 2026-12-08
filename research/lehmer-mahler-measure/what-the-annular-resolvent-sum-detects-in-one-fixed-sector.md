# What the annular resolvent sum detects in one fixed sector

Let $`D_x`$ be the transition matrix on $`\mathbb F_p`$ for $`z\mapsto xz+B-B'`$, with two independent fair bits. Let $`K_x`$ be its compression to the nonzero residues. Eigenvalues are counted with algebraic multiplicity. Fix a sufficiently small absolute $`r>0`$ and set
```math
 C_r=\{\lambda: |1-\lambda|\lt r,\quad
            1-\mathrm{Re}\,\lambda\lt\mathrm{Im}\,\lambda
                                    \lt2(1-\mathrm{Re}\,\lambda)\}.
```
There is a density-one set of primes on which the following assertion holds. Take $`L=\lfloor\sqrt{\ln p}\rfloor`$ and any sequence of multipliers $`x`$ of order above $`\sqrt p`$ whose first $`L`$ powers have at most $`e^{L/2}`$ binary subset sums. Choose any marked irreducible factor $`P`$ of a nonzero signed prefix collision after removing its initial monomial. Thus $`P(x)=0`$ modulo $`p`$. Suppose $`H=\ln M(P)\to0`$. For $`Q=\ln p`$ put
```math
 W_H(\lambda)=H\,\mathrm{Im}\!\left(\frac1{1-\lambda}
                            -\frac1{1+H-\lambda}\right),\qquad
 A_p(u)=\frac1Q\sum_{\substack{\lambda\in C_r\\ |1-\lambda|\le uH}}
                     W_H(\lambda).
```
Define $`v(u)=\min(2,\max(1,\sqrt{(u^2-1)_+}))`$ for $`u\ge0`$. The cumulative limit is uniform on the entire half-line:
```math
 \sup_{u\ge0}\left|A_p(u)-\frac1{2\pi}\int_1^{v(u)}
          \left(\frac{y}{1+y^2}-\frac{y}{4+y^2}\right)dy\right|
                   \longrightarrow0,\qquad
 A_p(\infty)\longrightarrow\frac{\ln(25/16)}{4\pi}.                 \tag{1}
```
In particular, use the physical annuli $`j/Q\le|1-\lambda|<(j+1)/Q`$ for every integer $`j\ge0`$. The largest normalized contribution of a single annulus to (1) tends to zero. Their sum tends to the positive constant in (1). The annulus boundaries depend only on the prime.

## Counting eigenvalues out to a fixed radius

We use the intersection of two prime sets. The first gives, for the above pairs, the vague limit of $`Q^{-1}\sum_\lambda\delta_{(1-\lambda)/H}`$ on the line $`1+i\mathbb R`$ with density $`1/(2\pi)`$. The second gives, for $`s_0=1/64`$, a time $`T\asymp Q/H`$ at which every nonzero Fourier mode of $`D_x^T`$ has multiplier of absolute value at most $`e^{-s_0T}`$. Both estimates are simultaneous over the indicated prefix and its hosts. The degree bound and Dobrowolski give $`1/H\ll(\ln(2Q))^3`$. [Scaled spectral limit](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#the-common-set-of-primes-and-the-limiting-count) · [Common Fourier contraction](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#one-common-prime-set-for-growing-prefixes)

On these primes, for $`H\le\delta\le r`$ the full disk has the finite bound
```math
      \#\{\lambda\in\mathrm{Spec}(K_x):|1-\lambda|\le\delta\}
                         \ll \delta Q/H.                                  \tag{2}
```
Write $`v_j=D_x^j(0,0)-1/p`$. Fourier expansion gives $`0\le v_j\le1`$ and $`v_{kT+j}\le e^{-ks_0T}`$ for $`0\le j<T`$. In $`|z|<e^{s_0}`$ the reciprocals of punctured eigenvalues are exactly the zeros of $`J(z)=p^{-1}+(1-z)\sum_{j\ge0}v_jz^j`$: the determinant factor on the nonconstant modes has no zeros there by the same operator norm bound. Every eigenvalue in (2) has its reciprocal within $`3\delta`$ of $`1-\delta`$ if $`r<1/2`$. Choose $`r`$ so that $`1+5r<e^{s_0/2}`$. On the concentric disk of radius $`6\delta`$ we have $`|z|\le1+5\delta`$. Summing in blocks of $`T`$ gives $`\ln\max|J|\ll\delta T+\ln(2T)`$. At the center $`J(1-\delta)=\delta\sum_{j\ge0}D_x^j(0,0)(1-\delta)^j\ge\delta`$. Jensen's formula on the two concentric disks bounds the count by $`O(\delta T+\ln(2T)+|\ln\delta|)`$. Here $`\delta T\gg Q`$, proving (2) uniformly. [Zero-entry cofactor](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#the-limiting-potential-and-individual-outliers)

## Summing the annuli

Write $`a=(1-\mathrm{Re}\,\lambda)/H`$ and $`y=\mathrm{Im}\,\lambda/H`$. In the sector the weight equals
```math
 \frac{y(2a+1)}{(a^2+y^2)((a+1)^2+y^2)}>0 .
```
For bounded $`|(1-\lambda)/H|`$ the scaled limit integrates this function at $`a=1`$ with $`1<y<2`$. Its apparent singularity at the origin causes no loss: the scaled non-Perron gap tends to one and the real Perron eigenvalue lies outside the sector. On each dyadic annulus $`SH\le|1-\lambda|<2SH`$ with $`S\ge1`$, the weight is $`O(S^{-2})`$. Applying (2) at $`\min(2SH,r)`$ bounds the normalized contribution by $`O(1/S)`$. Summing from $`S=R`$ to infinity costs $`O(1/R)`$, uniformly in the prime. This proves convergence of both the total mass and each cumulative value in (1). Monotonicity gives uniform convergence by partitioning the continuous limiting distribution into finitely many intervals of arbitrarily small mass. The scaled width of a physical mesh interval is $`1/(QH)\to0`$. Uniform continuity of the limiting cumulative function bounds even the largest mesh contribution, including any mass at the mesh boundaries.

## The regularized proper-time integral

For $`t>0`$ define $`G_p(t)=Q^{-1}\sum_{\lambda\in C_r}\mathrm{Im}\,\exp[-t(1-\lambda)/H]`$. For every $`\epsilon\ge0`$ we have the finite identity
```math
 \int_0^\infty e^{-\epsilon t}(1-e^{-t})G_p(t)\,dt
 =\frac H Q\sum_{\lambda\in C_r}\mathrm{Im}\!\left(
    \frac1{1-\lambda+\epsilon H}-\frac1{1-\lambda+(1+\epsilon)H}\right).
                                                                    \tag{3}
```
Each summand is the Laplace integral of one exponential difference since $`a>0`$. On compact scaled disks the line limit applies to the heat trace at fixed $`t>0`$. On the entire sector $`a\ge |1-\lambda|/(H\sqrt5)`$. By (2) the normalized number with $`|1-\lambda|/H\le S`$ is $`O(S)`$ for all $`S\ge1`$; this continues beyond $`S=r/H`$ by the bound on the total count. The non-Perron gap excludes $`S<1/2`$ for large indices. Summing the absolute heat trace in dyadic shells then bounds it by $`C/t`$ for $`0<t\le1`$ and by $`Ce^{-ct}`$ for $`t\ge1`$. The same bounds make the tail outside growing scaled disks negligible for each fixed $`t>0`$. Therefore
```math
 G_p(t)\longrightarrow \frac{e^{-t}}{2\pi}\int_1^2\sin(ty)\,dy
                 =\frac{e^{-t}(\cos t-\cos 2t)}{2\pi t}.
```
Multiplication by $`1-e^{-t}`$ gives an integrable majorant even for the sum of absolute values. In particular the absolute contribution from $`0<t<\eta\le1`$ is $`O(\eta)`$, uniformly in the prime and $`\epsilon\ge0`$. Dominated convergence in $`L^1(dt)`$ now gives convergence of (3) uniformly for all $`\epsilon\ge0`$. Integrating the limiting exponential at each $`y`$ gives
```math
 \frac1{4\pi}\ln\frac{((1+\epsilon)^2+4)((2+\epsilon)^2+1)}
                           {((1+\epsilon)^2+1)((2+\epsilon)^2+4)} .
```
Thus removing the Abel factor before or after taking the prime limit gives the constant in (1), as does any choice $`\epsilon=\epsilon_p\downarrow0`$.

The hypothesis $`H\to0`$ would follow along suitable reductions if Lehmer's conjecture fails. For each fixed unit of sufficiently small measure the support bound makes all sufficiently long prefixes pass, and a positive proportion of primes in each sufficiently large dyad have a reduction of order above $`\sqrt p`$. Choosing successively larger dyads gives the required sequence on the common good set, even after intersecting it with any prescribed density-one set of primes. Under Lehmer the passing multipliers instead have a uniform non-Perron gap on a density-one set, so a sufficiently small fixed sector contains no eigenvalues. Equation (1) gives a spectral consequence of the small-measure alternative; existence of such a sequence remains open. [Both implications for the prefix test](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#a-test-using-one-angular-sector)

At the doubling multiplier, an unconditional annular sum at distance close to one half from the sector vertex has limit $`\sqrt2/\pi`$ at every odd prime. Its heat trace and critical Abel sum can also be computed explicitly. [Annuli for the punctured doubling walk](a-nonzero-sum-over-shrinking-annuli-for-the-punctured-doubling-walk.md)
