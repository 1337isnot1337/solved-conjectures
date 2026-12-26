# The outer resonances at growing roots of doubling

Let $`p`$ be an odd prime, $`Q=\ln p`$ and $`N=\log_2 p`$. Suppose $`x^k=2`$ or $`x^k=-2`$ modulo $`p`$, where $`k`$ is a positive integer. All conclusions also apply to $`x^{-1}`$. Let $`\mu_j`$ be the law of the original binary endpoint $`\sum_{i<j}B_i x^i`$ for independent fair bits. Write $`D`$ for the difference walk with independent steps $`v\mapsto xv+B-B'`$, and set $`u_j=D^j(0,0)=\sum_y\mu_j(y)^2`$ and $`v_j=u_j-1/p`$.

## Pointwise mixing of the original binary words at every prime

There is an absolute $`C`$ such that for all $`j,k,p`$ and every $`y\in\mathbb F_p`$,
```math
 (1-b_j)_+^k\le p\mu_j(y)\le(1+b_j)^k,\qquad
 b_j=C\sqrt{\ln(2k)}\,2^{-(j-N)/k}.                                    \tag{1}
```
For relative pointwise error at most $`0<\delta<1`$ it suffices that
```math
 j\ge N+k\log_2 k+\tfrac12 k\log_2\ln(2k)+k\log_2(C'/\delta).
```
Before $`N-s`$ steps the support occupies at most the fraction $`2^{-s}`$ of the field and the largest atom is at least $`2^s/p`$. Thus when $`k\ln(2k)=o(Q)`$ the original forward endpoint mixes pointwise at $`(1+o(1))N`$ at every reducing root. The difference walk has the same cutoff. Its relative pointwise error is largest at the zero difference, and $`pv_j\ge p2^{-j}-1`$.

Group the original sites by their index $`i`$ modulo $`k`$. The $`i`$th lane with $`m_i`$ sites gives a uniform integer in an interval of length $`2^{m_i}`$, translated if $`x^k=-2`$ by flipping alternating bits. Give coordinate $`i`$ weight $`l_i=2^{i/k}`$. The weighted interval lengths all lie in $`[2^{j/k},2^{1+j/k})`$. The lattice of weighted integer vectors with $`\sum c_i x^i=0`$ modulo $`p`$ has sup-norm covering radius at most $`R=C_0p^{1/k}\sqrt{\ln(2k)}`$. Thus every residue admits a representative of at most this weighted norm. This is the dual stability estimate for the irreducible companion $`T^k\mp2`$. The same lattice estimate gives $`\max_y\mu_j(y)\le C_1^k\max(2^{-j},1/p)`$. [Digit-box covering and counting](binary-growth-at-moving-roots-of-two-in-a-prime-cycle.md#counting-and-covering-the-digit-box)

Translate a largest fiber of the original box into each of the $`p`$ residue classes using representatives of weighted norm at most $`R`$. These translates are disjoint in the box enlarged by $`\lceil R/l_i\rceil`$ at each end. Conversely a largest fiber of the box with those margins removed translates into any specified residue class of the original box. If one of the shrunken intervals is empty, use zero as the lower bound. Counting the enlarged and shrunken integer boxes gives (1), absorbing rounding in $`C`$. Squaring the relative errors and averaging over the field gives
```math
  pv_j\le [(1+b_j)^k-1]^2
       \ll k^2\ln(2k)\,2^{-2(j-N)/k}
       \quad\text{if }kb_j\le1.                                         \tag{2}
```
In particular $`0\le v_j\le C_2\,2^{-j}`$ for every $`j`$ at every square root of $`\pm2`$. Through $`N+O(1)`$ this follows from digit-box counting with $`k=2`$, and after that (2) applies. By positive Fourier weights, $`|D^j(v,w)-1/p|\le v_j`$ uniformly in both vertices.

## What this implies for the actual resonances

At the physical vertex zero multiply each outgoing amplitude by $`\omega`$, with $`|\omega|\le1`$. Let $`D_\omega=(I-(1-\omega)P_0)D`$, where $`P_0`$ selects that vertex. At $`\omega=0`$, the nonzero eigenvalues of $`D_\omega`$ are exactly those of the punctured matrix $`K`$. A pole is written in the reciprocal coordinate $`z=1/\lambda`$. Multiplicities below are algebraic. Order the eigenvalues by decreasing modulus.

At **every prime**, uniformly along $`2\le k=o(Q)`$ and all such $`\omega`$, one has
```math
               \liminf k(-\ln|\lambda_2(D_\omega)|)\ge 2\ln2.            \tag{3}
```
For $`k=2`$ and $`|1-\omega|=p^{-o(1)}`$ the second modulus tends to $`1/2`$. Every open disk centered at the positive point $`z=2`$ contains $`\gg_{\mathrm{disk}}\ln p`$ poles for all sufficiently large primes along such sequences.

Put $`F_j(h)=\prod_{i<j}\cos^2(\pi h x^i/p)`$ and $`A_h=\prod_{i<k}|\sin(\pi h x^i/p)|^{-1}`$ for $`h\ne0`$. Fourier inversion gives $`v_j=p^{-1}\sum_{h\ne0}F_j(h)`$. Telescoping the doubling identity gives
```math
 F_j(h)=4^{-j}\frac{A_h^2}{A_{hx^j}^2}.
```
Consequently the closed nonconstant Fourier cycles of length $`q=\mathop{\mathrm{ord}}_p(x)`$ have eigenvalues of modulus exactly $`1/4`$. In $`|z|\lt4`$ the poles are the zeros of the holomorphic scalar
```math
 J_\omega(z)=\frac{1-\omega}{p}
       +(1-z)\big[\omega+(1-\omega)V(z)\big],\qquad
 V(z)=\sum_{j\ge0}v_j z^j.                                                \tag{4}
```
This follows by the determinant lemma at the physical coordinate and division by the closed nonconstant determinant. Reversal of a binary word scales its value by a nonzero factor, so the return coefficients for $`x^{-1}`$ agree with those for $`x`$. The nonconstant Fourier cycles also have the same products. [Physical scattering determinant](the-resonance-line-as-the-affine-opening-closes.md#the-scalar-scattering-determinant)

Fix $`0<\varepsilon<1`$ and take $`r=2^{(2-\varepsilon)/k}`$. Uniformly in $`|z|\le r`$ we claim $`V(z)=(1-z/2)^{-1}+o(1)`$. For each fixed $`j`$ the binary words are eventually distinct modulo $`p`$. A nonzero trimmed signed difference $`G`$ has only algebraic-unit roots, so $`\mathrm{Res}(G,T^k\mp2)`$ is a nonzero integer of log absolute value $`O_G(k+1)=o(Q)`$. Thus $`u_j=2^{-j}`$ eventually. For bounded $`k`$ the digit-box bound through $`N`$ and $`r\le 2^{1-\varepsilon/2}<2`$ justify summing these coefficients. For $`k\to\infty`$ first take $`j\le Ak`$ with $`A`$ a sufficiently large fixed constant. Here $`r^j\le4^A`$, and $`v_j\ll j^{-3/2}`$ for $`j\ge1`$ by the short-return bound for distinct powers, since $`q\ge\log_2(p-1)`$ from $`2^q=\pm1\bmod p`$. Dominated convergence applies to this growing range. For $`Ak<j\le N`$ use $`C_1^k 2^{-j}r^j`$, whose sum tends to zero. [Short return bound](what-the-leading-eigenvalue-remembers-after-deleting-one-affine-state.md#a-uniform-tail-for-the-return-probabilities)

Choose $`J=\lceil N+k\log_2(C'k\sqrt{\ln(2k)})\rceil`$ so (2) applies afterwards. From $`N`$ through $`J`$ the cost is at most $`(J+1)C_1^k r^J/p=o(1)`$, since $`r^J\le p^{(2-\varepsilon)/k}(C'k\sqrt{\ln(2k)})^2r`$. After $`J`$, (2) bounds the sum by $`C_\varepsilon k^3\ln(2k)\,p^{-1+2/k}2^{-\varepsilon J/k}=o(1)`$. This proves the claim. Thus $`\omega+(1-\omega)V(z)=(1-\omega z/2)/(1-z/2)+o(1)`$ stays bounded away from zero uniformly on this disk. On the boundary $`|1-z|\ge r-1\gg_\varepsilon 1/k`$. Rouché applied to (4) leaves just one zero inside. Let $`\varepsilon\downarrow0`$ to get (3).

For the matching square-root bound put $`P_p(z)=Q^{-1}\ln |J_\omega(z)|`$. These subharmonic functions are locally bounded above on $`|z|\lt4`$ since $`A_h\le p^2`$ for $`k=2`$. They tend in local $`L^1`$ to zero in $`|z|<2`$. Indeed along any subsequence take a limit of $`\omega`$ and use (4) and uniform convergence on compact disks. The limiting unscaled function is holomorphic with value one at zero. For fixed real $`2<z<4`$ and $`j=\lfloor(1-\delta)N\rfloor`$ with fixed $`0<\delta<1`$,
```math
       V(z)\ge z^j(2^{-j}-1/p)
         =p^{(1-\delta)\log_2(z/2)+o(1)} .
```
If $`|1-\omega|=p^{-o(1)}`$ its term in (4) dominates there. Were the normalized zero count in some disk about $`2`$ to tend to zero, a subsequential subharmonic limit would be harmonic throughout a smaller such disk. It would vanish there by continuation from $`|z|<2`$. Hartogs' upper bound at a real point to the right contradicts the last display. This gives the stated lower count and the other side of the second-modulus limit.

## A circle law on one common set of primes

There is a dyadic exceptional set of $`O(X/(\ln X)^2)`$ primes such that the following holds on its complement in $`X<p\le2X`$. Allow any indicated root with
```math
              k^2\ln(2+Q/k)+k\ln(2Q)=o(Q)
```
and any feedback with $`-\ln|1-\omega|/Q\to\gamma\in[0,\infty]`$, allowing perfect closure at $`\gamma=\infty`$. Then
```math
            |\lambda_2(D_\omega)|\longrightarrow
                        \max(2^{-1-\gamma},1/4).                         \tag{5}
```
On compact subsets of the pole plane $`|z|\lt4`$, the pole count divided by $`Q`$ converges vaguely, for $`\gamma<1`$, to
```math
          \frac{1}{2\pi\ln2}\int_0^{2\pi}
                             \delta_{\,2^{1+\gamma}e^{i\theta}}\,d\theta. \tag{6}
```
For $`\gamma\ge1`$ this local limit is zero. Thus when $`\gamma<1`$ every fixed angular arc of length $`L`$ contains $`(L/(2\pi\ln2)+o(1))Q`$ poles in any fixed annulus compactly inside $`|z|\lt4`$ straddling this circle. At $`k=1`$ (5)–(6) hold at every odd prime.

Write $`Q_X=\ln X`$, $`s_k=C_3[k\ln(2+Q_X/k)+\ln(2Q_X)]`$ and $`L_k=Xe^{-s_k}`$. On the stated prime complement no nonzero relation $`\sum_{i<k}c_i x^i=0`$ has $`\prod_i\max(1,|c_i|)\le L_k`$ in this regime. There one has $`\max_{h\ne0} A_h\le p^{1+o(1)}`$ and $`p^{-1}\sum_{h\ne0}A_h^\beta\le p^{o(1)}`$ for every fixed $`0<\beta<1`$. These bounds are simultaneous in both signs, all marked roots and the admissible $`k`$. Truncating at the maximum and then taking $`\beta\uparrow1`$ gives $`p^{-1}\sum A_h^2\le p^{1+o(1)}`$. For $`k=1`$ this last estimate follows at every prime from $`|\sin(\pi h/p)|\gg \min(h,p-h)/p`$ for $`1\le h<p`$. [Coefficient-product sieve and maximum phase product](the-positive-abel-trace-at-roots-of-doubling-of-growing-degree.md#testing-coefficient-products-instead-of-a-common-coefficient-bound)

The difference of two lane-sums has coefficient magnitude at most $`2^{m_i}-1`$ in lane $`i`$. Hence all binary words remain distinct whenever $`2^j\le L_k`$, as the coefficient product is at most $`2^j`$. For $`k=1`$ use $`2^j\le p`$. We have $`v_j=2^{-j}-1/p`$ through a width $`N-o(Q)`$. Beyond it monotonicity gives $`v_j\le p^{-1+o(1)}`$. The telescoping formula also gives $`v_j\le p^{1+o(1)}4^{-j}`$ for all $`j`$. These three bounds imply $`V(z)\to(1-z/2)^{-1}`$ uniformly on compact subsets of $`|z|<2`$, by splitting at the protected width and $`\lceil N\rceil`$. On each compact subset of $`|z|<4`$ the same split gives the locally uniform upper bound
```math
      Q^{-1}\ln |J_0(z)|\le(\log_2 |z|-1)_++o(1),
```
with right side taken as zero at $`z=0`$. At every real $`2<z<4`$ the square-root proof's lower bound attains the right side by taking $`\delta\downarrow0`$. Since $`J_0(0)=1`$, subharmonic compactness, Hartogs' lemma and the strong maximum principle on each side of $`|z|=2`$ yield local $`L^1`$ convergence to this bound.

Now $`J_\omega(z)=\omega(1-z)+(1-\omega)J_0(z)`$. Its normalized logarithm has locally uniform upper bound $`(\log_2 |z|-1-\gamma)_++o(1)`$, interpreted as $`o(1)`$ if $`\gamma=\infty`$. At zero $`J_\omega(0)=1`$. Inside the predicted circle the maximum principle forces every subsequential potential limit to vanish. Outside, on compact subsets of $`|z|<4`$, the hard-puncture limit in measure implies strict exponential domination by the second term. The distributional Laplacian of the limiting potential divided by $`2\pi`$ gives (6) and the zero limit in the remaining cases.

For $`\gamma>0`$, on each circle $`1<r<\min(2^{1+\gamma},4)`$ the hard term times $`|1-\omega|`$ is exponentially small. Rouché against $`\omega(1-z)`$ gives exactly one zero inside. For $`\gamma=0`$ use the uniform comparison $`V(z)\to(1-z/2)^{-1}`$ on every $`1<r<2`$ as in (3). When $`\gamma<1`$ the pole count (6) supplies the matching modulus bound. For $`\gamma\ge1`$ we have $`\omega\to1`$. The determinant gives $`|\lambda_2|\ge|\omega|^{1/(p-1)}/4`$ since $`|\lambda_1|\le1`$ and all $`p-1`$ nonconstant eigenvalues of the closed walk have modulus $`1/4`$. This proves (5) also when the outer circle reaches the closed spectrum.

## A finite bound for both sides of the closed spectral circle

For the hard puncture the total log-distance of all eigenvalue moduli to $`1/4`$ satisfies
```math
  \sum_{\lambda\in\mathrm{Spec}(K)}|\ln(4|\lambda|)|
     \le 2\ln\!\left(2+5q\,p^{-1}\sum_{h\ne0}A_h^2\right)-\ln p.       \tag{7}
```
This is $`O(k\ln p)`$ for all primes, regardless of order. On the common prime set and in the degree range of (5), it is at most $`(3+o(1))\ln p`$. The order $`\ln p`$ is attained from below since the sum of the signed logarithms is exactly $`\ln p`$.

Indeed $`4^jv_j`$ is periodic in $`j`$ of period $`q`$ by telescoping, and each coefficient is at most $`p^{-1}\sum A_h^2`$. Write $`R(w)=\sum_{j<q}4^j v_j w^j`$ and $`t=(p-1)/q`$. Removing the closed determinant from (4) gives
```math
 \det(I-4wK)=(1-w^q)^{t-1}
       \left[\frac{1-w^q}{p}+(1-4w)R(w)\right].
```
The bracket equals one at zero. Jensen on the unit circle bounds the sum of the positive logarithms by $`\ln(2+5q\,p^{-1}\sum A_h^2)`$. The unit-circle factors have zero logarithmic mean. Finally $`|\det K|=|\det D|\,|(D^{-1})_{00}|=4^{-(p-1)}p`$. In the physical coordinate at zero the inverse averages the reciprocal Fourier weights, giving $`p^{-1}\sum_{h=0}^{p-1}\sec^2(\pi h/p)=p`$. The sum follows by differentiating $`\sum_{h=0}^{p-1}\cot(t+\pi h/p)=p\cot(pt)`$ at $`t=\pi/2`$, using that $`p`$ is odd. This proves (7).
