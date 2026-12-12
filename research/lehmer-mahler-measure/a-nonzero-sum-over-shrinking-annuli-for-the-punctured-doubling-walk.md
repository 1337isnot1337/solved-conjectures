# A nonzero sum over shrinking annuli for the punctured doubling walk

At each odd prime $`p`$, let a particle on $`\mathbb F_p`$ take the step $`a\mapsto 2a+B-B'`$ with independent fair bits. Delete state zero from its transition matrix $`D`$ to form $`K`$. Write $`L=\lfloor\log_2p\rfloor`$ and count eigenvalues with algebraic multiplicity. The annuli below are centered at $`1`$. Their radii accumulate at $`1/2`$, the distance from $`1`$ to the limiting positive non-Perron edge.

Put $`d(\lambda)=|1-\lambda|-1/2`$. Along all odd primes, for every $`t=t(p)\to0`$ with $`L\sqrt t\to\infty`$,
```math
 \#\{\lambda\in\mathrm{Spec}(K):t\lt d(\lambda)\le4t\}
     =\left(\frac{\sqrt2}{\pi}+o(1)\right)L\sqrt t.                    \tag{1}
```
Take $`t_j=4^{-j}`$ and integer endpoints $`j_0\le j_1`$ with $`j_0\to\infty`$, $`L2^{-j_1}\to\infty`$ and $`J=j_1-j_0+1\to\infty`$, for instance the middle third of $`[0,\log_2L]`$. Then
```math
 \sum_{j=j_0}^{j_1}
   \sum_{\substack{\lambda\in\mathrm{Spec}(K)\\t_j\lt d(\lambda)\le4t_j}}
                       \frac{1}{J L\sqrt{t_j}}
             \ \longrightarrow\ \frac{\sqrt2}{\pi}.                   \tag{2}
```
Every individual summand tends to zero uniformly. Even the largest contribution from a single annulus tends to zero. The number of disjoint annuli grows with $`p`$.

## The equation for the eigenvalues near one half

Let $`u_n=D^n(0,0)`$ and $`v_n=u_n-1/p`$. Each original binary endpoint is uniform on the integers from $`0`$ to $`2^n-1`$ before reduction. Counting equal residue pairs, with $`r_n`$ the residue of $`2^n`$ in $`[0,p)`$, gives
```math
 v_n=\frac{r_n(p-r_n)}{p4^n},\qquad v_n=2^{-n}-1/p\quad(0\le n\lt L),
 \qquad 0\le v_n\le p4^{-n}/4.
```
For $`V(z)=\sum_{n\ge0}v_nz^n`$, the cofactor identity is $`\det(I-zK)=\det(I-zD_0)[p^{-1}+(1-z)V(z)]`$, where $`D_0`$ is the full walk on mean-zero functions. Indeed the diagonal resolvent entry is $`\sum_n u_nz^n`$, and the stationary eigenvalue contributes the factor $`1-z`$. On every nonzero Fourier orbit the product of the doubling weights $`\cos^2(\pi a/p)`$ equals $`4^{-q}`$ by sine duplication, where $`q`$ is the orbit length. All eigenvalues of $`D_0`$ have modulus $`1/4`$. Thus in $`|z|<4`$ zeros of the bracket give precisely the reciprocal punctured eigenvalues there.

Every non-Perron eigenvalue satisfies $`|\lambda|\le1/2+O(1/L)`$. In fact on $`|z|=2e^{-A/L}`$ for a large fixed $`A`$, the prefix discrepancy and the geometric tail above give $`V(z)=\sum_{n\lt L}(z/2)^n+O(e^{-A})`$. Consequently $`(1-z/2)V(z)=1+O(e^{-A})`$. On this circle the cofactor bracket differs from $`(1-z)/(1-z/2)`$ by a relative error less than one for large $`p`$. Rouché's theorem leaves one zero inside. The bracket changes sign between $`1`$ and $`1+2/p`$ since $`V(1+2/p)\ge1-1/p`$. This accounts for the simple Perron eigenvalue, with $`|1-\lambda|=O(1/p)`$. [Earlier radial bound and fixed-index expansion](how-many-nonreal-eigenvalues-a-slow-punctured-affine-walk-forces.md#the-first-non-perron-eigenvalues-for-doubling)

For $`y=z/2`$ near $`1`$ the exact equation is
```math
 V(2y)-\frac{1}{p(2y-1)}
  =\frac{y^L-1}{y-1}+y^L G_p(y),\qquad
 G_p(y)=-\frac{2^L}{p(2y-1)}+\sum_{s\ge0}2^{L+s}v_{L+s}y^s.           \tag{3}
```
The series coefficients are bounded by $`2^{-s}`$ since $`p<2^{L+1}`$. On a fixed neighborhood of $`1`$ the functions $`G_p`$ and their first two derivatives are uniformly bounded. Set $`g_p=G_p(1)\in\mathbb R`$. For $`\xi=\log y`$ on the branch centered at $`1`$, let $`b_p(\xi)=\log[1+(e^\xi-1)G_p(e^\xi)]`$ be the branch vanishing at zero. On a fixed disk its derivative is bounded, and $`b_p(\xi)=g_p\xi+O(|\xi|^2)`$.

Multiplying (3) by $`(y-1)y^{-L}`$ gives $`L\xi+b_p(\xi)=2\pi i k`$ with $`k\in\mathbb Z`$. The solution $`\xi=0`$ for $`k=0`$ is extraneous because the left side of (3) at $`y=1`$ is $`L+g_p>0`$. For a sufficiently small absolute $`c>0`$ and each $`0<|k|\le cL`$, the map $`\xi\mapsto(2\pi i k-b_p(\xi))/L`$ takes a fixed closed disk about zero into itself and is a contraction. Its unique fixed point is a simple root since $`|b'_p|<L`$. Conversely every root in a sufficiently small fixed neighborhood of $`\lambda=1/2`$ gives one of these indices by the same logarithmic equation. Writing $`\lambda_{p,k}=e^{-\xi}/2`$ yields
```math
 \xi=\frac{2\pi i k}{L+g_p}+O(k^2/L^3),\qquad
 d(\lambda_{p,k})=\frac{2\pi^2k^2}{(L+g_p)^2}
                          +O(k^2/L^3+k^4/L^4).                         \tag{4}
```
Here $`|1-e^{-i\theta}/2|^2=1/4+1-\cos\theta`$. Opposite indices give conjugate eigenvalues.

The radial bound and $`|\lambda-1/2|^2=(|\lambda|^2+|1-\lambda|^2)/2-1/4`$ put every non-Perron root with $`d(\lambda)`$ below a sufficiently small fixed positive constant in the neighborhood covered by (4). There $`d(\lambda_{p,k})\asymp k^2/L^2`$ after choosing the neighborhood small. In particular every non-Perron energy $`L^2 d(\lambda)`$ is positive for large $`p`$. For each fixed $`k\ne0`$ these energies tend to $`2\pi^2 k^2`$, and bounded energies require bounded indices. At the scale of (1), the lower and upper cutoffs on $`|k|`$ are asymptotic to $`L\sqrt t/(\sqrt2\,\pi)`$ and twice this number, respectively, by squeezing (4). Counting both signs proves (1). The relative errors are uniform over the shells in (2), proving that limit as well.

## Heat regularization and its logarithmic residue

Remove the Perron eigenvalue and set $`E_{p,\lambda}=L^2 d(\lambda)`$. For each fixed $`t>0`$,
```math
 \lim_{p\to\infty}\sum_{\lambda\ne\lambda_{\mathrm{PF}}}e^{-tE_{p,\lambda}}
       =K(t):=2\sum_{k\ge1}e^{-2\pi^2 k^2t},\qquad
 \lim_{t\downarrow0}\sqrt t\,K(t)=\frac{1}{\sqrt{2\pi}}.               \tag{5}
```
The local terms are dominated by $`e^{-ctk^2}`$. All remaining terms together contribute at most $`p e^{-ctL^2}`$. The final limit is the Gaussian Riemann sum. The Mellin integral and logarithmically normalized Abel sum are
```math
 \frac1{\Gamma(s)}\int_0^\infty t^{s-1}K(t)\,dt
       =2(2\pi^2)^{-s}\zeta(2s)\quad(\mathrm{Re}\,s>1/2),
```
```math
 \lim_{\varepsilon\downarrow0}\lim_{p\to\infty}
   \frac{\displaystyle\sum_{\lambda\ne\lambda_{\mathrm{PF}}}
                E_{p,\lambda}^{-1/2}e^{-\varepsilon E_{p,\lambda}}}
        {\ln(1/\varepsilon)}
        =\frac1{\sqrt2\,\pi}.                                        \tag{6}
```
Termwise integration is absolutely convergent in the stated half-plane. The last constant is also the residue of the Mellin expression at $`s=1/2`$. Indeed $`\sum_{k\ge1}k^{-1}e^{-2\pi^2\varepsilon k^2}=\tfrac12\ln(1/\varepsilon)+O(1)`$ by integral comparison. Each individual normalized term vanishes. The finite heat cutoff matters because the other $`p-O(L)`$ eigenvalues have positive energy at most $`3L^2/2`$.

The heat and Abel limits also hold jointly for $`t\to0`$ with $`tL\to\infty`$, or $`\varepsilon\to0`$ with $`\varepsilon L\to\infty`$, respectively. With cutoff $`a=t`$ or $`a=\varepsilon`$, the terms outside the local neighborhood are exponentially small since $`\ln p\asymp L`$. For $`|k|\le a^{-1/2}\ln(1/a)=o(L)`$, (4) gives $`E_{p,\lambda_{p,k}}=2\pi^2 k^2(1+o(1))`$ uniformly. Squeezing between Gaussian sums with these two nearby coefficients gives (5) with its $`\sqrt t`$ normalization. Squeezing the inverse-square-root weights as well gives (6). The omitted local terms have a Gaussian tail since $`E_{p,\lambda_{p,k}}\gg k^2`$.

As a finite check, at $`p=31`$ and $`127`$ the characteristic polynomial computed directly from the integer matrix $`4K`$ agrees exactly with the cofactor and the full Fourier determinant. At $`p=2^{127}-1`$ and $`p=2^{521}-1`$ periodicity $`r_{n+q}=r_n`$ turns the tail in (3) into a finite sum divided by $`1-(y/2)^q`$. Solving it numerically for $`k=1`$ gives $`L^2d(\lambda_{p,1})`$ approximately $`19.865309`$ and $`19.775460`$, respectively, approaching $`2\pi^2\approx19.739209`$.
