# When a fixed algebraic unit forces logarithmically many punctured eigenvalues

On $`\mathbb F_p`$ let $`D_x`$ be the transition matrix for $`z\mapsto xz+B-B'`$ with independent fair bits, and let $`K_x`$ be its principal submatrix obtained by deleting zero. Let $`N_\eta(p,x)`$ count the nonreal eigenvalues of $`K_x`$ with $`|1-\lambda|<\eta`$, including algebraic multiplicity. For any fixed $`0<\eta<1`$, a bound $`N_\eta(p,x)=O_\eta(\ln p)`$ uniform over orders $`>\sqrt p`$ on a density-one set of primes would imply Lehmer's conjecture. At Lehmer's Salem number $`\tau=1.1762808\ldots`$ we prove unconditionally that $`N_{.16}(p,x)\asymp\ln p`$ at its reductions on a positive proportion of primes in each sufficiently large dyad. [Finite lower bound for the number of nonreal eigenvalues](how-many-nonreal-eigenvalues-a-slow-punctured-affine-walk-forces.md)

Fix a nontorsion algebraic unit $`\alpha`$ with $`d=\deg\alpha`$ and $`H=\ln M(\alpha)`$. Let $`h=\lim_j-j^{-1}\ln u_j(\alpha)`$ for the native binary collision probability $`u_j(\alpha)`$. Independent concatenation gives the limit. In an expanding embedding, a fixed stride has ratio of absolute values at least two, so its independent binary sums are distinct and give a positive lower bound on the collision exponent. Adjoining a fixed fundamental cell of $`\mathbb Z[\alpha]`$ to the conjugate box of side lengths $`\sum_{i<j}|\sigma\alpha|^i`$ bounds the native binary support by $`O_\alpha((1+j)^d e^{jH})`$, so $`h\le H`$.

Put $`D_v=\sum_{b\in\mathbb Z}e^{-b^2/(2v^2)}`$. Suppose for an integer $`r\ge1`$ and real $`t>0`$, $`s>h`$ one has

```math
 \sigma^2=tr/2,\qquad \gamma=\frac1r\ln\frac{D_\sigma}{D_{\sigma e^{-rH}}},
 \qquad \gamma-ts>H/2 .                                                \tag{1}
```

Outside $`O_{\alpha,r,t,s}(X^{1-c})`$ primes in $`X<p\le2X`$ for some $`c>0`$, the following holds simultaneously at every prime-field reduction $`x`$ of $`\alpha`$. For each fixed $`1-e^{-h}<\eta<1`$ and all sufficiently large $`X`$,

```math
 N_\eta(p,x)\gg_{\alpha,r,t,s,\eta}\ln p,\qquad
 N_\eta(p,x)\asymp_{\alpha,r,t,s,\eta}\ln p
                 \quad\text{if also }\eta<1-e^{-s}.                    \tag{2}
```

## A separated family of prime characters

Give the character torus of $`\mathcal O=\mathbb Z[\alpha]`$ Haar probability. At width $`T`$ use the distance from zero $`\max_{i<T}\|\chi(\alpha^i)\|_{\mathbb R/\mathbb Z}`$ and put $`A_T(\chi)=\pi^2\sum_{i<T}\|\chi(\alpha^i)\|^2`$. The native estimate is

```math
                  \int e^{-t A_T(\chi)}\,d\chi\le e^{-\gamma T}.          \tag{3}
```

Choose $`k=re`$ with $`e=[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$ by iterating $`k_0=r`$, $`k_{i+1}=r[\mathbb Q(\alpha):\mathbb Q(\alpha^{k_i})]`$. Each term divides the next and all are at most $`rd`$. Write $`\beta=\alpha^k`$, so $`\ln M(\beta)=rH`$. Partition the residue classes modulo $`k`$ into $`r`$ consecutive groups of $`e`$ classes. Apply Hölder across the groups; within each group the $`e`$ progression characters are independent Haar characters on copies of $`\mathbb Z[\beta]`$ by linear independence over $`\mathbb Q(\beta)`$. After Hölder each factor $`e^{-tr\pi^2\|y\|^2}`$ is at most the characteristic function of the centered discrete Gaussian of parameter $`\sigma`$, by pairing terms in its Poisson sum. On a progression of length $`l`$ the resulting integral is at most $`(D_{\sigma/M(\beta)}/D_\sigma)^l`$ by the reflected Gaussian bound on relations in $`\mathbb Z[\beta]`$. That estimate reflects the inside roots of its minimal polynomial, preserving the coefficient two-norm of every polynomial multiple and giving constant coefficient of modulus $`M(\beta)`$. Summing over the cofactor coordinates in reverse pivot order gives the bound, including for incomplete progressions. Multiply and take the $`r`$-th root to obtain (3). [Power-field and reflected Gaussian calculation, equation (3)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

Choose $`a>2/H`$ sufficiently close to $`2/H`$ and let $`T=\lceil a\ln X\rceil`$. For each reduction and $`l\in\mathbb F_p^\times`$ the character $`\chi_{p,x,l}`$ sends $`F(\alpha)`$ to $`lF(x)/p\bmod1`$. Distinct triples are separated by a fixed positive distance in the width-$`T`$ metric. Indeed let $`P`$ be the minimal polynomial of $`\alpha`$. If the distance is $`<1/(2\|P\|_1)`$, the centered differences satisfy the homogeneous $`P`$ recurrence, since all integer carries vanish. Their first $`d`$ rational entries determine a unique $`y\in\mathbb Q(\alpha)`$ by the trace pairing, and the recurrence gives $`\mathop{\mathrm{Tr}}(y\alpha^i)`$ equal to the centered difference throughout the window. The values on $`1,\alpha`$ identify the triple, hence $`y\ne0`$. Put $`I=(p,\alpha-x)`$ and define $`I'`$ for the other triple. Then $`yII'\subseteq\mathcal O^\vee`$, the trace dual, since both characters vanish on $`II'`$. Outside the finitely many index and ramified primes $`[\mathcal O:II']=pp'`$, also for coincident ideals. Covolumes give $`|N(y)|\gg_\alpha X^{-2}`$. Applying the fixed Vandermonde matrix at both ends of the window gives $`|\sigma' y|\ll_\alpha\min(1,|\sigma'\alpha|^{-(T-d)})`$ at each embedding. Their product is $`O_\alpha(e^{-TH})`$, a contradiction. [Trace-ideal separation for prime characters](a-positive-additive-gap-from-sparse-integer-carries-at-fixed-reductions.md)

Take disjoint balls of small fixed radius $`\delta`$ around the prime characters. Each has Haar measure $`\gg_{\alpha,\delta}e^{-HT}`$. Indeed in trace coordinates the box $`|\sigma' y|\le(\delta/d)\min(1,|\sigma'\alpha|^{-(T-1)})`$ lies in the ball and injects modulo the trace dual for small $`\delta`$. Use real intervals and conjugate pairs of complex disks. On a ball the variation of $`A_T/T`$ is at most $`\pi^2\delta`$. Markov's inequality and (3) therefore bound the number of triples of cost $`A_T/T\le s`$ by

```math
 O_{\alpha,\delta}\!\left(\exp[T(H-\gamma+t(s+\pi^2\delta))]\right)
                       =O(X^{1-c}).                                    \tag{4}
```

The strict margin in (1) permits the choices of $`a,\delta`$. Delete the primes of these triples. At every remaining mark and $`l\ne0`$, the multiplier for $`T`$ difference steps is $`F_T(l)=\prod_{i<T}\cos^2(\pi lx^i/p)\le e^{-sT}`$, since $`\cos^2(\pi y)\le e^{-\pi^2\|y\|^2}`$.

## Counting zeros of the punctured cofactor

Write $`v_j=D_x^j(0,0)-1/p=p^{-1}\sum_{l\ne0}F_j(l)`$. Consecutive blocks give $`0\le v_j\le e^{-sT\lfloor j/T\rfloor}`$. The nonconstant part of $`D_x^T`$ has operator norm at most $`e^{-sT}`$, since it is a weighted permutation in Fourier coordinates. The cofactor identity reads

```math
 J_p(z)=p^{-1}+(1-z)\sum_{j\ge0}v_jz^j,\qquad
 \det(I-zK_x)= J_p(z)\frac{\det(I-zD_x)}{1-z}.                         \tag{5}
```

The last factor has no zeros in $`|z|<e^s`$. For fixed $`1<R<e^s`$ the geometric block bound gives $`\ln\max_{|z|\le R}|J_p(z)|\le T\ln R+O_{R,s}(\ln(2T))`$. Since $`J_p(0)=1`$, Jensen's formula proves the upper in (2). The only positive zero in $`(1,e^s)`$ is simple, since $`(z-1)\sum v_jz^j`$ is strictly increasing there and exceeds $`1/p`$ at $`1+2/p`$. There is no positive zero at or below one. [The single-hole cofactor identity](isospectral-binary-affine-walks-with-different-logarithmic-growth.md#which-spectral-moment-detects-the-slow-generator)

Choose a real-centered disk $`B`$ with diameter $`[a_0,b_0]`$ strictly inside $`((1+\eta)^{-1},\min((1-\eta)^{-1},e^s))`$ with $`a_0<1<e^h<b_0`$. The whole disk lies in $`|1-1/z|<\eta`$. Suppose along a sequence the number of zeros in $`B`$ is $`o(T)`$. Divide $`J_p`$ by their finite Blaschke product $`L_p`$ in $`B`$, counting multiplicities. Then $`T^{-1}\ln|J_p/L_p|`$ is harmonic and uniformly bounded above in $`B`$ by the boundary estimate. On a fixed small disk in $`B\cap\{|z|<1\}`$ we have $`\ln|J_p|=O(1)`$ uniformly over *all* sources. In fact there $`J_p=(1-z)\sum_j D_x^j(0,0)z^j`$, and the ordinary renewal identity makes this sum $`1/(1-\sum_{j\ge1}f_jz^j)`$ for first-return probabilities $`f_j`$. Its modulus lies between $`1/2`$ and $`1/(1-|z|)`$. Each disk Green function has bounded integral on that compact disk, uniformly in its pole. Hence $`\int-\ln|L_p|=o(T)`$ there. The normalized harmonic functions tend to zero in $`L^1`$ on the small disk. Harnack compactness gives harmonic subsequential limits on $`B`$, all identically zero by uniqueness.

Fix $`e^h<z_+<b_0`$. For $`j=\lfloor c_0\ln p\rfloor`$ with $`c_0>0`$ sufficiently small, reduction preserves every native collision, so $`v_j\ge e^{-(h+o(1))j}-1/p`$. The $`j`$-th term forces $`\ln|J_p(z_+)|\gg\ln p`$ by positivity in (5), contrary to $`|L_p|\le1`$ and harmonic convergence. Thus there are $`\gg T`$ zeros in $`B`$. Removing at most the one real zero proves (2).

## A uniform coefficient when the measure is small

Take $`s_0=1/64`$, $`t=H/(4s_0)`$, and $`r`$ nearest to $`1/(2H)`$. As $`H\downarrow0`$ one has $`\sigma^2\to4`$, $`rH\to1/2`$, and

```math
 \frac\gamma H\longrightarrow
 2\ln\frac{D_2}{D_{2/\sqrt{\mathrm e}}}>.99 .
```

The last inequality follows from $`D_v=\sqrt{2\pi}\,v(1+2\sum_{k\ge1}e^{-2\pi^2v^2 k^2})`$. For all sufficiently small $`H`$, (4) applies with $`s=s_0`$, $`a=9/(4H)`$ and $`\pi^2\delta\le s_0/100`$. Its exponent in $`X`$ is then less than $`.7`$; the multiplicative constant may depend on the source.

Fix $`0<\eta<1`$ and use one disk $`B`$ and one $`z_+>1`$ as above with $`s=s_0`$, independent of the source. Restrict $`H`$ so that $`2H<\ln z_+`$. For $`j=\lfloor(\ln p)/(2H)\rfloor`$ the native support estimate gives $`v_j\ge c_\alpha(1+j)^{-d}e^{-jH}-p^{-1}`$. For each fixed source and all sufficiently large primes this implies $`T^{-1}\ln|J_p(z_+)|\ge c_\eta>0`$, because $`j/T\to2/9`$. The disk, the bound for $`T^{-1}\ln \max|J_p|`$ and the bounds on the interior subdisk in the harmonic argument are all independent of the source. That argument therefore gives a source-independent lower coefficient. Otherwise choose a sequence of sources and retained primes sufficiently large for this same lower bound at $`z_+`$, with $`T\to\infty`$ and $`N_\eta/T\to0`$, and apply the identical compactness contradiction. In particular for each sufficiently small fixed $`H`$, on the retained reductions,

```math
                     N_\eta(p,x)\gg_\eta \frac{\ln p}{H}.               \tag{6}
```

If Lehmer's conjecture fails, nontorsion units have arbitrarily small positive $`H`$. For each fixed source, reductions of order $`>\sqrt p`$ occur on a positive proportion of the primes in each sufficiently large dyad; deleting the exceptions in (4) preserves that proportion. Thus (6) contradicts any proposed uniform $`O_\eta(\ln p)`$ count on a density-one set, whatever its implied constant. The order of quantifiers allows the prime threshold and the proportion to depend on the chosen unit. [High-order reductions of fixed units](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

For the unconditional example use the real root above one of $`T^{10}+T^9-T^7-T^6-T^5-T^4-T^3+T+1`$. Its Salem property gives $`H=\ln\tau\in(.162,.163)`$. Take $`r=4`$, $`t=.3`$, $`s=.19`$. Here $`D_{\sqrt{.6}}>1.940`$ by the terms of indices zero, one and two and symmetry, while $`D_{\sqrt{.6}e^{-4H}}<1.097`$ by a geometric bound on the successive terms starting at index one. Hence $`\gamma>\tfrac14\ln(1.940/1.097)>.142`$ and $`\gamma-.3\cdot.19>H/2`$. One may take $`T=\lceil12.5\ln X\rceil`$ and $`s+\pi^2\delta\le.191`$ in (4); the exponent of $`X`$ is below $`.98`$. Thus $`\eta=.16`$ gives both estimates in (2). This fixed source has positive binary growth and nevertheless has logarithmically many nonreal punctured eigenvalues in that disk.

## A finite-field equivalence at a prescribed radius

Fix any $`0<\eta<1-e^{-1/64}`$ in advance. Let $`S_L(x)`$ be the ordinary binary subset sums of $`1,x,\ldots,x^{L-1}`$. Lehmer's conjecture is equivalent to the following assertion. There exists a finite $`M_\eta`$ such that **for every fixed positive integer** $`L`$, outside a density-zero set of primes which may depend on $`L`$, all $`x`$ of order $`>\sqrt p`$ satisfying $`|S_L(x)|\le e^{L/2}`$ obey

```math
                        N_\eta(p,x)\le M_\eta\ln p.                     \tag{7}
```

For fixed $`L`$ there are finitely many signed binary difference polynomials of degree below $`L`$. A mark passing the filter annihilates at least one nonzero such polynomial. Trim initial powers of $`T`$ and take the primitive rational gcd of all the remaining nonzero tests vanishing there. For all sufficiently large $`p`$ the gcd vanishes at $`x`$, since an integer Bézout combination gives a nonzero integer times the gcd and there are only finitely many subfamilies. Choose a marked irreducible factor $`P`$. The trimmed tests have unit endpoints, so $`P`$ is monic with unit constant term after a choice of sign. A cyclotomic factor from the finite list cannot have these orders at large primes. Every equality in the modular prefix holds at a root $`\alpha`$ of $`P`$, and every native equality reduces back to $`x`$. Hence $`h\le L^{-1}\ln|S_L(\alpha)|\le1/2`$. The case $`H\ge\ln2`$ is excluded by the native collision estimate with $`r=1`$, since it gives $`h\ge\ln(D_{1/\sqrt2}/D_{1/(2\sqrt2)})>1/2`$. This also follows directly from (3) with $`t=1`$ and $`\cos^2(\pi y)\le e^{-\pi^2\|y\|^2}`$.

For every $`0<H\le\ln2`$ take $`r=\lceil1/(2H)\rceil`$ and $`t=16H`$. Now $`1/2\le rH\le1/2+\ln2`$ and $`\sigma^2e^{-2rH}=8rH e^{-2rH}>.87`$. The Poisson bound above gives $`\gamma>.99H`$ throughout this range. Thus (4) with $`s=s_0`$ and $`T=\lceil9\ln X/(4H)\rceil`$ has exponent below $`.7`$ for sufficiently small fixed $`\delta`$. The Jensen upper from (5) requires no comparison between $`s`$ and $`h`$ and gives $`N_\eta\ll_\eta(\ln p)/H`$ with a source-independent constant once $`p`$ is sufficiently large for the source. Under Lehmer's conjecture all these units have $`H\ge H_0>0`$. Deleting the union of the exceptional sets of the finite list for each $`L`$ proves (7) with $`M_\eta`$ independent of $`L`$.

Conversely, if Lehmer's conjecture fails, choose a fixed unit of sufficiently small $`H`$ that (6) exceeds the proposed $`M_\eta\ln p`$. The native support box gives a fixed $`L`$ with $`|S_L(\alpha)|\le e^{L/2}`$, and every reduction passes this same filter. The positive-proportion dyadic family in (6) contradicts (7) for this $`L`$. The filter also includes reductions of both Lehmer’s Salem number and the golden ratio for every sufficiently large fixed $`L`$, since each has $`H<1/2`$ and the native support bound is at most a polynomial in $`L`$ times $`e^{LH}`$.

## One common prime set for growing prefixes

Put $`Q=\ln X`$, $`L_*=\lfloor Q/(100\ln(2Q))\rfloor`$ and $`F(L)=(\ln(10+L)/\ln\ln(10+L))^3`$. Fix $`0<\eta<1-e^{-1/64}`$. Outside $`O(X^{2/3})`$ primes in each sufficiently large dyad $`X<p\le2X`$, the following holds **simultaneously** for $`1\le L\le L_*`$ and all marks of order above $`\sqrt p`$ passing $`|S_L(x)|\le e^{L/2}`$:

```math
                 N_\eta(p,x)\ll_\eta F(L)\ln p.                         \tag{8}
```

Under Lehmer's conjecture one may replace $`F(L)`$ by an absolute constant. Conversely, take any single prescribed integer $`L(p)\to\infty`$ in this range, using dyads $`X=2^j`$. A bound $`N_\eta(p,x)\le M_\eta\ln p`$ for its passing marks on a density-one set of primes implies Lehmer's conjecture. The resulting equivalence includes the explicit choice $`L(p)=L_*`$.

To keep the constants uniform, a single colliding pair supplies a trimmed signed polynomial $`F_0`$ of degree below $`L`$. Select any monic irreducible factor $`P`$ which vanishes at $`x`$, and write $`d=\deg P`$. Its measure satisfies $`M(P)\le M(F_0)\le\sqrt L`$ by the mean-square bound on the circle. If $`G`$ is another signed difference of width $`L`$ with $`P\nmid G`$, then $`0<|\mathop{\mathrm{Res}}(P,G)|\le L^d M(P)^L\le L^{3L/2}<p`$. Hence the whole prefix partition agrees with that at a root $`\alpha`$ of $`P`$. A cyclotomic source of degree $`d`$ has order $`\le2d^2`$ by the elementary totient bound and is excluded here. As in (7), $`0<H=\ln M(P)<\ln2`$. Across all these lengths there are at most $`L_*3^{L_*}`$ possible factors, by padding each signed word to width $`L_*`$.

For each such $`P`$ use $`T=\lceil9Q/(4H)\rceil`$ and the parameters from the proof of (7). We bound the constants in the prime-character packing directly. Set $`\delta=1/(6400\pi^2)`$. In the archimedean trace coordinates take the symmetric box of real intervals and complex disks given by

```math
 |\sigma y|\le (\delta/d)\min(1,|\sigma\alpha|^{-(T-1)}).
```

Every point in this box changes each of the first $`T`$ phases by at most $`\delta`$. Its translates about distinct prime characters are disjoint modulo the trace dual. Indeed an overlap yields a nonzero representative $`y`$ of their difference in twice this box. For $`J`$ the intersection of the two evaluation ideals we have $`[\mathcal O:J]\le pp'\le4X^2`$ and $`yJ\subseteq\mathcal O^\vee=P'(\alpha)^{-1}\mathcal O`$ in the power order $`\mathcal O=\mathbb Z[\alpha]`$. Therefore $`|N(y)|\ge1/(4X^2|\mathop{\mathrm{disc}}P|)`$ by the integral index of $`P'(\alpha)yJ`$. Distinct triples give distinct characters on $`1,\alpha`$. Mahler's discriminant bound $`|\mathop{\mathrm{disc}}P|\le d^d e^{(2d-2)H}`$ follows from Hadamard on the embedding rows of the power basis. The box would give

```math
 1\le 4X^2 |\mathop{\mathrm{disc}}P|(2\delta/d)^d e^{-(T-1)H}
    \le 4X^2 (2\delta e^{2H})^d e^{-TH+H}<1
```

for all sufficiently large $`X`$. The same argument for a nonzero difference in $`\mathcal O^\vee`$ shows that the box injects. Since the trace dual has covolume $`2^{-r_2}/\sqrt{|\mathop{\mathrm{disc}}P|}`$ in real and complex coordinates, with $`r_2`$ complex pairs, the normalized box volume is at least $`(\delta/d)^d e^{-TH}`$. This avoids excluding any prime dividing the index of the power order. An earlier rectangular large sieve uses the same norm separation in the maximal order. [Rectangular large sieve with the discriminant visible](simultaneous-pointwise-mixing-at-prime-reductions-of-small-measure-units.md#a-rectangular-large-sieve-with-the-discriminant-visible)

Integrating (3) on these translates bounds the total number of bad triples for this $`P`$ by $`(d/\delta)^d\exp[T(H-\gamma+t(s_0+\pi^2\delta))]\le(d/\delta)^d X^{.60}`$ for sufficiently large $`X`$, where $`s_0=1/64`$. Indeed $`\gamma>.99H`$ and $`t(s_0+\pi^2\delta)\le.2525H`$. From the displayed choice of $`L_*`$, $`L_*3^{L_*}(L_*/\delta)^{L_*}=X^{.01+o(1)}`$. The union over every host thus costs $`O(X^{2/3})`$ rational primes, with absolute implied constant. The surviving marks satisfy $`F_T(l)\le e^{-s_0T}`$ for every nonzero frequency. The Jensen upper in (5) gives $`N_\eta\ll_\eta T\ll_\eta Q/H`$. Dobrowolski's inequality gives $`1/H\ll F(L)`$ because $`d\le L`$. Under Lehmer one has $`1/H=O(1)`$. In the converse direction of (7) a fixed unit of sufficiently small measure passes **every** sufficiently long prefix by its native support box, so its positive-density reductions contradict a common bound even for the single chosen $`L(p)`$. [Dobrowolski's degree and measure inequality](https://doi.org/10.4064/aa-34-4-391-401)
