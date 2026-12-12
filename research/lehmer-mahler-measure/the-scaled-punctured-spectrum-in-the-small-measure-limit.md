# The scaled punctured spectrum in the small-measure limit

On $`\mathbb F_p`$, let $`D_x`$ be the transition matrix for $`z\mapsto xz+B-B'`$, where $`B,B'`$ are independent fair bits, and let $`K_x`$ be the matrix obtained by deleting the row and column of zero. Write $`\rho_2(K_x)`$ for the largest eigenvalue modulus after removing one Perron eigenvalue. For a nontorsion algebraic unit $`\alpha`$, put $`H=\ln M(\alpha)>0`$. At reductions of varying units with $`H\to0`$, the gap has leading term $`H`$. The eigenvalues within distance $`O(H)`$ of one have a limiting distribution on a line.

## The common set of primes and the limiting count

Write $`Q=\ln X`$ and choose any positive integer bound $`D=D(X)=o(Q/\ln(2Q))`$, for example $`D=\lfloor\sqrt Q\rfloor`$. A host is a monic irreducible nontorsion factor $`P`$ of a nonzero polynomial of degree below $`D`$ with coefficients in $`\{-1,0,1\}`$ and nonzero constant term. Its roots are units. For each dyad $`X<p\le2X`$ there is a single exceptional set of $`o(X/\ln X)`$ rational primes. At the remaining primes consider any sequence of pairs $`(x,P)`$ with $`P(x)=0`$ in $`\mathbb F_p`$ and $`H=\ln M(P)\to0`$, as $`X\to\infty`$. Then
```math
                        \frac{1-\rho_2(K_x)}{H}\longrightarrow1 .         \tag{1}
```

For eigenvalues $`\lambda`$ near one, use $`w_\lambda=-\log(\lambda)/H`$ with the branch real on the positive axis. On bounded subsets of the $`w`$-plane, with eigenvalues counted with algebraic multiplicity, we have vague convergence
```math
 \frac1{\ln p}\sum_{\lambda}\delta_{w_\lambda}
       \ \longrightarrow\ \frac1{2\pi}\int_{\mathbb R}\delta_{1+iy}\,dy. \tag{2}
```
In particular, a rectangle $`a<\mathrm{Re}\,w<b`$, $`c<\mathrm{Im}\,w<d'`$ with $`a<1<b`$ contains $`(d'-c)\ln p/(2\pi)+o(\ln p)`$ eigenvalues. The coordinate $`(1-\lambda)/H`$ gives the same limit. Existence of nontorsion algebraic units with $`H\to0`$ is precisely the failure of Lehmer's conjecture.

This applies to the ordinary prefix test. Let $`S_L(x)`$ be the binary sums of $`1,x,\ldots,x^{L-1}`$. If $`L\le D`$, $`|S_L(x)|\le e^{L/2}`$ and the order of $`x`$ exceeds $`\sqrt p`$, a collision gives a signed polynomial after removing any initial power of the variable. Every marked irreducible factor represents the entire prefix partition for large $`X`$ and has $`0<H<\ln2`$. Indeed its nonzero resultants against the other signed tests have absolute value at most $`L^{3L/2}<p`$, a cyclotomic factor of degree at most $`L`$ has order at most $`2L^2`$, and the native collision exponent at $`H\ge\ln2`$ exceeds $`1/2`$. Thus (1)–(2) apply whenever these prefix hosts have $`H\to0`$. The earlier estimate gave $`1-\rho_2(K_x)\asymp H`$ on a common prime set. [Prefix lifting](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#one-common-prime-set-for-growing-prefixes) · [Previous gap bounds](the-centered-collision-probability-at-reductions-of-one-algebraic-unit.md#what-the-spectral-gap-measures-for-a-growing-prefix)

## Fourier contraction just after the native saturation time

Let $`d=\deg P`$, $`\alpha`$ a root of $`P`$, and $`\mathcal O=\mathbb Z[\alpha]`$. On the character torus of its additive group use Haar probability. For a character $`\chi`$ put
```math
 A_j(\chi)=\pi^2\sum_{i=0}^{j-1}\|\chi(\alpha^i)\|_{\mathbb R/\mathbb Z}^2,
 \qquad D_v=\sum_{k\in\mathbb Z}e^{-k^2/(2v^2)} .
```
For every integer $`r\ge1`$ and real $`t>0`$ the power-field and reflected Gaussian calculation gives
```math
 \int e^{-tA_j(\chi)}\,d\chi\le e^{-j\gamma},\qquad
 \gamma=\frac1r\ln\frac{D_\sigma}{D_{\sigma e^{-rH}}},\qquad
 \sigma^2=tr/2 .                                                         \tag{3}
```
This holds at each finite length, including incomplete strides. Let $`u_j(\alpha)`$ be the collision probability of two independent native binary sums and $`h=\lim_j-j^{-1}\ln u_j(\alpha)`$. Concatenating independent collisions gives $`u_j(\alpha)\le e^{-hj}`$. Orthogonality expresses $`u_j(\alpha)`$ as the integral of the product of the squared cosines, bounded by $`\int e^{-A_j}`$. Choose $`r`$ nearest $`1/(2H)`$ and $`t=1`$ in (3). The Poisson identity $`D_v=\sqrt{2\pi}\,v(1+2\sum_{k\ge1}e^{-2\pi^2v^2 k^2})`$ gives $`\gamma/H=1+O(e^{-c/H})`$ as $`H\to0`$. The native support at length $`j\ge1`$ is at most $`(Cj)^d e^{Hj}`$ with absolute $`C`$. Cover the conjugate endpoint intervals and disks by boxes of diameter below one. Two distinct integral endpoints in the same product box would have difference of absolute norm below one. Cauchy–Schwarz gives $`h\le H`$ on letting $`j\to\infty`$ at each source. In particular $`h/H\to1`$ uniformly in degree and signature. [Finite Gaussian integral, equation (3)](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#a-separated-family-of-prime-characters)

Define
```math
 b_X=\max\!\left((\ln(2Q))^{-1/4},\sqrt{\frac{D\ln(2Q)}Q}\right),
 \qquad m=\left\lfloor\frac{(1-b_X)Q}{H}\right\rfloor,\qquad
 T=\left\lceil\frac{(1+10(H^{1/4}+b_X))Q}{H}\right\rceil .
```
We establish the common prime set for $`0<H\le H_0`$ with $`H_0`$ a sufficiently small absolute constant. Put $`s=H^{3/4}`$ and $`\delta=H`$. For a reduction $`x`$ write
```math
                  F_j(l)=\prod_{i=0}^{j-1}\cos^2(\pi l x^i/p).
```
Outside $`O(Xe^{-c b_XQ})`$ primes, simultaneously for all the hosts in this range and all their roots,
```math
                   \max_{l\in\mathbb F_p^\times} F_T(l)\le e^{-sT}.       \tag{4}
```

To prove (4), take $`t=\sqrt H`$ and the same $`r`$ as before. Both Gaussian variances in (3) are now $`\asymp H^{-1/2}`$. Poisson summation gives $`\gamma/H=1+O(e^{-c/\sqrt H})`$. Thus $`\Gamma=\gamma-t(s+\pi^2\delta)\ge(1-2H^{1/4})H`$ after decreasing $`H_0`$. Consider the character $`\chi_{p,x,l}`$ given by evaluation at $`x`$, multiplied by $`l/p`$. In the real and complex trace coordinates use the box
```math
 |\tau y|\le \frac{\delta}{d}
   \exp\!\left(-\frac{(2Q-HT)_+}{d}\right)
   \min(1,|\tau\alpha|^{-(T-1)}).
```
On a translate of this box each of the first $`T`$ phases changes by at most $`\delta`$. The translates at distinct triples $`(p,x,l)`$ for this $`P`$ are disjoint in the character torus. An overlap represents the character difference by an element $`y`$ in twice the box. This element belongs to the field because both characters have rational values on a power basis and its trace pairing is nonsingular. Distinct triples give distinct values on $`1,\alpha`$ taken together, so $`y\ne0`$. Let $`J`$ be the intersection of the two evaluation ideals. Then $`[\mathcal O:J]\le pp'\le4X^2`$ and $`yJ\subseteq\mathcal O^\vee=P'(\alpha)^{-1}\mathcal O`$. Indeed both characters vanish on $`J`$, and $`J`$ is an ideal. The integral index of $`P'(\alpha)yJ`$ gives $`|N(y)|\ge 1/(4X^2|\mathop{\mathrm{disc}}P|)`$. Hadamard on the power basis gives $`|\mathop{\mathrm{disc}}P|\le d^d e^{(2d-2)H}`$. The proposed overlap would imply
```math
 1\le4X^2 |\mathop{\mathrm{disc}}P|\,|N(y)|
 \le4e^{2Q-\max(2Q,HT)+H}(2\delta e^{2H})^d\lt1 .
```
The same norm argument with $`J=\mathcal O`$ proves that the box injects modulo the trace dual. Its normalized volume is at least $`(\delta/d)^d e^{-\max(2Q,HT)}`$, since the trace dual has covolume $`2^{-r_2}/\sqrt{|\mathop{\mathrm{disc}}P|}`$ for $`r_2`$ complex pairs. On a translate belonging to a triple with $`A_T(\chi_{p,x,l})\le sT`$ we have $`A_T\le (s+\pi^2\delta)T`$ throughout. Integration in (3) bounds the number of such triples for this $`P`$ by
```math
                   (d/\delta)^d\exp[\max(2Q,HT)-\Gamma T].
```
For $`H_0`$ small and $`X`$ large, $`HT<2Q`$ and $`\Gamma T\ge (1+4b_X)Q`$. There are at most $`D3^D`$ hosts by counting signed tests and their factors. Dobrowolski's bound gives $`H^{-1}\ll(\ln(2+D))^3`$, so the logarithms of the count of hosts and of $`(d/\delta)^d`$ total $`O(D\ln(2Q))=o(b_XQ)`$. The exceptional set has the size stated in (4), and $`b_X Q\gg\ln Q`$. Each remaining triple has $`F_T(l)\le e^{-A_T(\chi_{p,x,l})}\le e^{-sT}`$. The norm calculation includes primes dividing the index of the power order. [Trace dual and degree bound with uniform constants](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#one-common-prime-set-for-growing-prefixes)

## Return probabilities on the two sides of saturation

Put $`v_j=D_x^j(0,0)-1/p=p^{-1}\sum_{l\ne0}F_j(l)`$, with $`F_0=1`$. At $`1\le j\le m`$ reduction preserves the full binary partition. A nonzero difference at $`\alpha`$ has absolute integral norm at most $`j^d e^{Hj}<X`$, since $`d\ln(Cm)=o(b_XQ)`$ uniformly. Consequently $`v_j=u_j(\alpha)-1/p`$ through $`m`$, also for $`j=0`$. The support bound and $`Hm\le(1-b_X)Q`$ give
```math
 u_m(\alpha)\ge (Cm)^{-d}e^{-Hm},\qquad
                 \ln v_m\ge -Hm-o(b_XQ).                                 \tag{5}
```
The subtraction of $`1/p`$ costs $`o(1)`$ in the logarithm because $`p\,u_m(\alpha)\ge\exp[(1-o(1))b_X Q]`$. For $`m<j<T`$ we have $`v_j\le e^{-hm}`$ by Fourier monotonicity. All later times satisfy $`v_{kT+j}\le e^{-ksT}v_j`$ for $`0\le j<T`$, by factoring the Fourier product and permuting the frequency. In particular, along any of the sequences in the theorem,
```math
              Hm/Q\to1,\qquad HT/Q\to1,\qquad h/H\to1,\qquad s/H\to\infty .
```

## The limiting potential and individual outliers

The zero-entry cofactor and its Fourier series are
```math
 J_p(z)=\frac1p+(1-z)V_p(z),\qquad V_p(z)=\sum_{j\ge0}v_jz^j,\qquad
 \det(I-zK_x)=J_p(z)\frac{\det(I-zD_x)}{1-z}.
```
On the nonconstant Fourier modes $`D_x^T`$ is a weighted permutation of norm at most $`e^{-sT}`$ by (4). Hence in $`|z|<e^s`$ the zeros of $`J_p`$ are precisely reciprocals of punctured eigenvalues with their multiplicities. [Cofactor identity](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#counting-zeros-of-the-punctured-cofactor)

In the logarithmic coordinate the subharmonic potentials satisfy
```math
 g_p(w)=Q^{-1}\ln|J_p(e^{Hw})|
          \longrightarrow (\mathrm{Re}\,w-1)_+
                \quad\text{in }L^1_{\mathrm{loc}}(\mathbb C).            \tag{6}
```
They are defined and subharmonic on every fixed disk for all sufficiently large indices. Put $`a=\mathrm{Re}\,w`$. Up to $`m`$ the terms $`v_j|e^{Hwj}|`$ are bounded by $`e^{(Ha-h)j}`$. From $`m`$ to $`T-1`$ they are bounded by $`e^{-hm+H\max(a,0)T}`$. The block ratio from then on is at most $`e^{-(s-Ha)T}`$. There are $`T`$ terms in the first block and $`\ln T=o(Q)`$. Thus, uniformly on each compact set, $`g_p(w)\le(a-1)_++o(1)`$.

At $`w=-1`$ the ordinary nonnegative return series gives $`J_p(e^{-H})=(1-e^{-H})\sum_{j\ge0}D_x^j(0,0)e^{-Hj}\ge1-e^{-H}`$. At $`w=2`$, positivity in $`V_p`$ and (5) yield
```math
              |J_p(e^{2H})|\ge(e^{2H}-1)e^{2Hm}v_m-p^{-1}
                           \ge \exp[(1-o(1))Q].
```
Here $`|\ln H|=o(Q)`$. The compactness theorem for locally upper-bounded subharmonic functions gives subsequential $`L^1_{\mathrm{loc}}`$ limits, since the estimate at $`-1`$ rules out convergence to $`-\infty`$ on compact sets. Any such limit $`g`$, in its upper semicontinuous representative, obeys $`g\le(a-1)_+`$ everywhere. Hartogs' lemma gives $`g(-1)\ge0`$ and $`g(2)\ge1`$ from the pointwise witnesses. The strong maximum principle applied to $`g`$ in the left half-plane and to $`g-(a-1)`$ in the right half-plane forces equality on both. This identifies the entire $`L^1`$ limit. Taking the distributional Laplacian divided by $`2\pi`$ proves (2), since $`\Delta(a-1)_+`$ is length measure on the line $`a=1`$ and $`\ln p=Q+O(1)`$. Exponentiation is injective on any fixed disk in the $`w`$-plane once $`H`$ is small. Also $`(1-e^{-Hw})/H=w+O(H)`$ uniformly on each such disk, which justifies the alternative eigenvalue coordinate.

For (1) we must also exclude individual eigenvalues of larger modulus. Fix $`0<\varepsilon<1`$ and take the entire circle $`|z|=e^{(1-\varepsilon)H}`$. Write $`U_\alpha(z)=\sum u_j(\alpha)z^j`$. For $`j\le m`$ the difference between the two coefficient sums for $`V_p`$ and $`U_\alpha`$ costs at most $`(m+1)e^{(1-\varepsilon)Hm}/p`$. For $`m<j<T`$ the modular contribution is at most $`T e^{-hm+(1-\varepsilon)HT}`$. The subsequent blocks cost at most $`T e^{(1-\varepsilon)HT}/(e^{(s-(1-\varepsilon)H)T}-1)`$. The native tail after $`m`$ is bounded by $`e^{-(h-(1-\varepsilon)H)m}/(1-e^{-(h-(1-\varepsilon)H)})`$. All four bounds are $`\le e^{-c_\varepsilon Q}`$ along the sequence for sufficiently large indices. The native first-return series has modulus less than one throughout this circle and its interior by the renewal identity on the positive radius $`e^{(1-\varepsilon)H}<e^h`$. Therefore $`|U_\alpha|\ge1/2`$ there. On the boundary $`|1-z|\ge(1-\varepsilon)H`$, and Rouché leaves exactly one zero of $`J_p`$ in the disk. This is the Perron zero: $`(z-1)V_p(z)`$ increases from zero to above $`1/p`$ on $`[1,1+2/p]`$ and $`K_x`$ is nonnegative. Thus $`\rho_2(K_x)\le e^{-(1-\varepsilon)H}`$. In the other direction (2) supplies nonreal eigenvalues with $`\mathrm{Re}\,w<1+\varepsilon`$ by using a rectangle crossing the line away from the real axis. This gives $`\rho_2(K_x)\ge e^{-(1+\varepsilon)H}`$, proving (1).

## A test using one angular sector

Take $`L(p)=\lfloor\sqrt{\ln p}\rfloor`$. In the preceding dyadic results one can use $`D=\lceil\sqrt{2Q}\rceil`$. Keep the multipliers of order above $`\sqrt p`$ with $`|S_{L(p)}(x)|\le e^{L(p)/2}`$. For $`r>0`$, let $`N_r(p,x)`$ count eigenvalues of $`K_x`$, with multiplicity, satisfying
```math
  |1-\lambda|\lt r,\qquad
     1-\mathrm{Re}\,\lambda\lt\mathrm{Im}\,\lambda\lt2(1-\mathrm{Re}\,\lambda).
```
Lehmer's conjecture is equivalent to the existence of $`r>0`$ and a density-one set of primes on which all these multipliers satisfy
```math
                           N_r(p,x)\le\frac{\ln p}{4\pi}.                 \tag{7}
```
Under Lehmer the uniform non-Perron gap for this prefix gives a small $`r`$ with empty sector. The real Perron eigenvalue never contributes. In the converse direction, suppose the conjecture fails and choose nontorsion units with $`H_i\to0`$. For each fixed unit every sufficiently long prefix passes by the native support bound. The minimal polynomial divides a nonzero signed difference at some fixed width, hence is eligible once $`D`$ exceeds this width. In every sufficiently large dyad, a positive proportion of the primes have a reduction of this unit of order above $`\sqrt p`$. For each successive unit choose a dyad large enough that its reductions meet both the good set in (4) and the proposed density-one set for (7). This gives a sequence to which (2) applies. In the coordinate $`u=(1-\lambda)/H_i`$ the bounded region
```math
 \tfrac12\lt\mathrm{Re}\,u\lt\tfrac32,\qquad
              \mathrm{Re}\,u\lt-\mathrm{Im}\,u\lt2\mathrm{Re}\,u
```
meets the limiting line in a segment of length one and its boundary has zero limiting measure. Its entire image lies within distance $`r`$ of one eventually. It contributes $`(1/(2\pi)+o(1))\ln p`$ eigenvalues to (7), a contradiction. The same argument works for any fixed finite slope interval with nonzero length. Only its length enters the limiting coefficient. [Uniform gap for the same prefix](the-centered-collision-probability-at-reductions-of-one-algebraic-unit.md#what-the-spectral-gap-measures-for-a-growing-prefix) · [Prime orders for each fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## Approximate eigenvectors occur on every ray

Consider $`K_x`$ on complex even functions on the nonzero residues. Their extension by zero gives the Dirichlet condition at the deleted state. Fix $`0<c<1`$ and put $`m=\lfloor c\ln p/\ln\ln p\rfloor`$. For every sufficiently large prime and every multiplier of order above $`\sqrt p`$, its numerical range on this space contains the disk centered at zero of radius
```math
              \cos^2(\pi/m)\cos(\pi/(m+1))=1-O(m^{-2}).
```
Moreover for every $`|\zeta|=1`$ there is a subspace of dimension at least $`p^{1-c+o(1)}`$ on which $`\|(K_x-\zeta)f\|_2\le C\|f\|_2/m`$ with an absolute $`C`$. This applies to the multipliers in (7) and also to those outside its subset-sum test.

Indeed pigeonhole the $`p`$ phase vectors $`(l x^j/p\bmod1)_{0\le j<m}`$ into $`m^m`$ equal boxes in the unit torus. Differences from one member of the largest box supply at least $`p/m^m-1`$ nonzero seeds $`h`$ with all $`\|hx^j/p\|\le1/m`$. Select greedily seeds for which the sets $`\{\pm h x^j:0\le j\le m\}`$ are pairwise disjoint. Each selection forbids at most $`2(2m+1)`$ possible seeds. Within each set the frequencies are distinct since the order modulo sign exceeds $`2m+1`$. This leaves $`k\ge p^{1-c+o(1)}`$ disjoint sets. [Sine packets for the symmetric affine walk](the-slow-modes-present-at-every-high-order-affine-graph.md#almost-invariant-vectors-at-every-high-order-multiplier)

Use the normalized even Fourier characters $`c_a=(e_p(az)+e_p(-az))/\sqrt2`$ in the inner product with uniform probability on $`\mathbb F_p`$, where $`e_p(v)=e^{2\pi i v/p}`$. The full difference walk sends $`c_a`$ to $`\cos^2(\pi a/p)c_{xa}`$. For each selected seed form the unit vector proportional to
```math
       f_h=\sum_{j=0}^{m-1}\bar\zeta^{\,j}
             \sin\!\left(\frac{(j+1)\pi}{m+1}\right)c_{hx^j}.
```
All these normalized vectors have the same value at zero. Their combinations with coefficients summing to zero form a $`(k-1)`$-dimensional space obeying the Dirichlet condition. On each packet the cosine weights differ from one by $`O(m^{-2})`$. The unweighted shift has residual norm $`\sqrt{2-2\cos(\pi/(m+1))}`$ at $`\zeta`$ for a normalized packet, by the path sine recurrence with zero endpoints. The residuals occupy disjoint enlarged frequency sets, so the same $`O(1/m)`$ bound holds on their whole span. Compression to the punctured space only decreases this residual norm.

For a normalized difference of two packets the Rayleigh quotient $`\langle f,K_x f\rangle`$ equals $`R\zeta`$ with the inner product conjugate-linear in its first argument. Its amplitude $`R`$ is independent of $`\zeta`$. It is at least $`\cos^2(\pi/m)\cos(\pi/(m+1))`$, since each consecutive sine product is positive and their normalized sum equals $`\cos(\pi/(m+1))`$. Varying $`\zeta`$ gives the whole circle, and convexity of the complex numerical range gives the disk. Thus a proof of (7) using just Rayleigh quotients would encounter points in its sector at every sufficiently large prime, even after imposing the symmetry and the hole used by the actual graph.
