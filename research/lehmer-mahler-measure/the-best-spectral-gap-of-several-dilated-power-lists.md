# The best spectral gap of several dilated power lists

Fix a nontorsion algebraic unit $`\alpha`$ with monic irreducible polynomial $`P`$ of degree $`d`$. Write $`M=\prod_\sigma\max(1,|\sigma\alpha|)`$, $`H=\ln M>0`$, and let $`u`$ count the conjugates on the unit circle, including both members of each complex pair. At a prime $`p`$ let $`x`$ be any root of $`P`$ modulo $`p`$. For a fixed integer $`k\ge1`$, take $`k`$ dilates of the list $`1,x,\ldots,x^{n-1}`$ by nonzero $`c_1,\ldots,c_k\in\mathbb F_p`$. The additive Cayley walk chooses uniformly among the $`2kn`$ signed labels, with multiplicities. Its normalized Laplacian gap is

```math
 \lambda(\mathbf c)=\min_{h\in\mathbb F_p^\times}
 \frac1{kn}\sum_{j=1}^k\sum_{i=0}^{n-1}
 \left(1-\cos\frac{2\pi h c_jx^i}{p}\right).
```

Let $`\lambda_*=\max_{\mathbf c}\lambda(\mathbf c)`$ and $`n=\lceil C\ln p\rceil`$, with $`C>0`$ fixed. Put

```math
 w_{\sigma,n}=\left(\sum_{i=0}^{n-1}|\sigma\alpha|^{2i}\right)^{1/2},
 \qquad V_n=\prod_\sigma w_{\sigma,n}\asymp_P n^{u/2}M^n .
```

The following estimates hold at every sufficiently large reducing prime, uniformly over its marked roots. In the first two estimates at least half the ordered tuples achieve the lower bound up to a constant depending only on $`P,k`$.

- If $`kCH<1`$, then
```math
     \lambda_*\asymp_{P,k}\frac1n
           \left(\frac{V_n^k}{p}\right)^{2/(kd)}.                     \tag{1}
```
- If $`kCH=1`$ and $`u=0`$, then $`\lambda_*\asymp_{P,k}1/n`$.
- If $`kCH=1`$ and $`u>0`$, then
```math
       n\lambda_*\longrightarrow\infty,\qquad
       n\lambda_*\ll_{P,k}1+\ln n .                                  \tag{2}
```
  For every fixed $`A>0`$, the fraction of tuples with $`n\lambda(\mathbf c)\le A`$ tends to zero. For $`k=1`$ the assertion holds at every nonzero dilation, since it simply permutes the frequencies. The consecutive dilations and a proportion tending to one of all tuples satisfy the stronger bound $`\exp(c_P\log^* n)\le n\lambda(\mathbf c)`$ in (6) below.

These statements concern the smallest nonzero Fourier energy, including frequencies that depend on the prime and the chosen tuple. They complement the finite criterion for a prescribed fixed gap. [How many dilations make the power Cayley graph expand?](how-many-dilations-make-the-power-cayley-graph-expand.md)

For Lehmer's Salem number $`\tau=1.176280818\ldots`$, $`d=10`$ and $`u=8`$. At $`n=\lceil\log_2p\rceil`$, four lists are subcritical since $`\tau^4<2`$. Their optimal gap at every sufficiently large reducing prime has order
```math
              p^{-(1-4\log_2\tau)/20}(\ln p)^{-1/5}.
```
The exponent of $`p^{-1}`$ is $`0.00315349\ldots`$. Five lists cross the threshold. At every sufficiently large reducing prime a fraction tending to one of five-tuples give both a fixed positive gap and full binary coverage of $`\mathbb F_p`$. [Five lists cover every residue for Lehmer's Salem number](a-six-regular-schreier-graph-for-the-binary-power-sums.md#five-lists-cover-every-residue-for-lehmers-salem-number)

## Trace coordinates for the phases

Let $`K=\mathbb Q(\alpha)`$, $`O=\mathbb Z[\alpha]`$ and $`I=\ker(O\to\mathbb F_p)`$ for evaluation at $`x`$. For a full lattice $`J\subset K`$ its trace dual is $`J^\vee=\{\gamma\in K:\mathop{\mathrm{Tr}}(\gamma J)\subseteq\mathbb Z\}`$. The trace pairing in the power basis identifies $`I^\vee/O^\vee`$ with the additive characters of $`O/I`$. Write $`[\gamma]=h`$ if $`\mathop{\mathrm{Tr}}(\gamma z)\equiv h z(x)/p\bmod1`$ for all $`z\in O`$, where $`z(x)`$ denotes the reduction of $`z`$.

Measure the length of $`\gamma`$ in real dimension $`d`$ by $`\|\gamma\|_n^2=\sum_\sigma w_{\sigma,n}^2|\sigma\gamma|^2`$. Complex conjugate embeddings count twice. For $`n\ge d`$,

```math
    \sum_{i=0}^{n-1}|\mathop{\mathrm{Tr}}(\gamma\alpha^i)|^2
           \asymp_P\|\gamma\|_n^2.                                  \tag{3}
```

Cauchy–Schwarz gives the upper bound. In a full block of $`d`$ consecutive positions starting at $`jd`$, the vector of traces is the image of $`((\sigma\gamma)(\sigma\alpha)^{jd})_\sigma`$ under the invertible Vandermonde matrix of the conjugates of $`\alpha`$. Its squared length bounds the input squared length from below by a fixed positive factor. Summing over all complete disjoint blocks gives (3), since the geometric sums at their starting positions control all the terms for each fixed conjugate, including the last incomplete block.

There is a fixed positive integer $`a`$ with $`aO^\vee\subseteq O`$. For nonzero $`\gamma\in I^\vee`$ the ideal property gives $`\gamma I\subseteq O^\vee`$, so $`a\gamma I\subseteq O`$. Comparing covolumes yields $`p|N(a\gamma)|=[O:a\gamma I]\ge1`$. Here $`N`$ is the norm from $`K`$ to $`\mathbb Q`$. Thus distinct elements of $`I^\vee`$ are separated in the weighted metric by $`\gg_P (V_n/p)^{1/d}`$ by the arithmetic-geometric mean inequality. Distinct elements of $`O^\vee`$ are separated by $`\gg_P V_n^{1/d}`$ by the same proof with $`I=O`$. These arguments apply also to nonmaximal orders.

## One upper bound for every tuple

Inside $`(I^\vee)^k`$ take the inverse image of the line $`\{(c_1h,\ldots,c_kh):h\in\mathbb F_p\}`$ under reduction modulo $`(O^\vee)^k`$. This lattice contains $`(O^\vee)^k`$ with index $`p`$. The embedding scaled by the weights in each factor gives it covolume $`\asymp_{P,k} V_n^k/p`$. Minkowski's theorem gives a nonzero vector in this lattice of weighted length $`O_{P,k}(B_n)`$, where

```math
                      B_n=(V_n^k/p)^{1/(kd)}.                        \tag{4}
```

The vector represents a nonzero frequency for large $`p`$, since $`B_n/V_n^{1/d}=p^{-1/(kd)}`$ and the zero class has minimum nonzero length $`\gg_P V_n^{1/d}`$. The traces in its $`j`$th component are lifts of the phases $`h c_j x^i/p`$. Thus (3) supplies a frequency with total squared distance to the nearest integers at most $`O_{P,k}(B_n^2)`$. For a phase $`v`$ write $`\|v\|`$ for that distance. The inequalities $`8\|v\|^2\le1-\cos(2\pi v)\le2\pi^2\|v\|^2`$ give the upper bound in (1), also when $`kCH=1`$ and $`u=0`$.

If $`kCH=1`$ and $`u>0`$, drop the last $`L=\lceil u\ln n/(2H)\rceil`$ positions of each list. The retained width satisfies $`V_{n-L}^k/p\ll_{P,k}1`$ by the formula for $`V_n`$ and the bounded rounding error in $`n`$. The preceding argument gives a nonzero mode with bounded total squared distance on the retained sites. The other $`kL`$ sites cost at most $`kL/4`$. This proves the upper bound in (2).

## Counting the low-energy modes

For width $`m`$ and $`h\in\mathbb F_p`$ define $`E_m(h)=\sum_{i=0}^{m-1}\|hx^i/p\|^2`$. Let $`t_i\in[-1/2,1/2]`$ be its centered phases. Writing $`P(T)=\sum_{l=0}^dP_lT^l`$, the carries $`b_i=\sum_{l=0}^dP_l t_{i+l}`$ are integers on every complete window, because $`P(x)=0`$ modulo $`p`$. If $`E_m(h)\le T^2`$ with $`T\|P\|_2<1`$, Cauchy–Schwarz forces every carry to vanish. On any interval where the complete windows have zero carry, the first $`d`$ rational phases give a unique $`\gamma\in K`$ by $`t_i=\mathop{\mathrm{Tr}}(\gamma\alpha^i)`$, indexing that interval from zero. The monic recurrence gives the equality on the whole interval. For an interval starting at the original site $`l`$, the power basis gives $`\gamma\in I^\vee`$ with $`[\gamma]=hx^l`$.

In particular the number of frequencies with $`E_m(h)\le T^2`$ and no nonzero carries is at most

```math
                 O_P\bigl((1+T(p/V_m)^{1/d})^d\bigr),\qquad m\ge d.  \tag{5}
```

Indeed their trace representatives lie in a weighted ball of radius $`O_P(T)`$ by (3), and distinct frequencies give distinct representatives. Packing disjoint balls using the norm separation proves (5). For a nonzero such mode one also has $`T\gg_P (V_m/p)^{1/d}`$.

Take $`T=\varepsilon B_n`$ for a sufficiently small constant $`\varepsilon>0`$. In the subcritical and hyperbolic critical cases $`T\|P\|_2<1`$ for large $`p`$. For $`k\ge2`$ choose the $`c_j`$ independently and uniformly in $`\mathbb F_p^\times`$. For a fixed $`h\ne0`$ the $`hc_j`$ are independent and uniform there. If their total energy is at most $`T^2`$, each individually qualifies for (5). A union bound over $`h`$ gives a probability at most

```math
 (p-1)\left(\frac{C_P(1+\varepsilon p^{(k-1)/(kd)})^d}{p-1}\right)^k .
```

For small enough fixed $`\varepsilon`$ this is below one half for all large $`p`$. The cosine comparison gives the required lower gap on the other tuples. For $`k=1`$ use the nonzero separation following (5) directly.

## Neutral conjugates exclude bounded critical energy

For an irreducible toral automorphism with both neutral and expanding eigenvalues, Lind and Schmidt proved that the only point whose orbit approaches zero in both time directions is zero. The companion matrix of $`P`$ gives such an automorphism. The following square-summable argument yields a finite-window consequence uniform over reductions. [Lind and Schmidt, Example 3.4](https://sites.math.washington.edu/~lind/Papers/HomoclinicPoints.pdf#page=6)

Suppose $`u>0`$. For any fixed $`A>0`$, there exists $`L=L(P,A)`$ such that every real centered sequence $`t_0,\ldots,t_{n-1}`$ of squared length at most $`A`$ with integer carries has zero carries on all complete windows of $`t_L,\ldots,t_{n-L-1}`$. To prove this, suppose there were a sequence of nonzero carries arbitrarily far from both endpoints. Translate each such carry to site zero. Diagonal compactness and Fatou's lemma give a bilateral centered real sequence $`v\in\ell^2(\mathbb Z)`$ with integer carries everywhere and a nonzero carry at zero, passing to a constant nonzero integer there first. With forward shift $`S`$, its carry sequence $`P(S)v`$ is an integer sequence in $`\ell^2`$ and therefore has finite support.

Choose the Fourier convention for which $`S`$ is multiplication by $`z`$ on the unit circle. The transform of the carry sequence is an integral Laurent polynomial $`m(z)`$ and $`\widehat v=m/P`$ almost everywhere. A pole at any unit-circle root of $`P`$ would preclude square integrability. Hence $`m`$ vanishes at such a root. Since $`P`$ is its monic irreducible polynomial and has nonzero constant term, $`P`$ divides $`m`$ in $`\mathbb Z[z,z^{-1}]`$. Consequently every coefficient of $`v`$ is an integer. Centering forces $`v=0`$, contradicting the nonzero carry.

At $`kCH=1`$, fix a total energy bound $`A`$. Its occurrence at a nonzero frequency forces all $`k`$ lists to have carry-free central windows of length $`m=n-2L(P,A)`$, each of energy at most $`A`$. Here $`V_m\asymp_{P,A} V_n`$. For $`k\ge2`$ apply (5) on the central windows and use the same first moment. Since $`p/V_m\to\infty`$, the probability of any such frequency is $`O_{P,k,A}(p/V_m^k)=O_{P,k,A}(n^{-ku/2})`$. For $`k=1`$, the lower separation on the central window grows as $`(V_m/p)^{1/d}\asymp_{P,A} n^{u/(2d)}`$, excluding the mode for large $`p`$. Letting $`A`$ be arbitrarily large and using the cosine comparison proves (2).

## Consecutive dilations

The particular tuple $`c_j=x^{(j-1)n}`$ produces exactly the single list of width $`kn`$. In the subcritical case its gap has order $`(kn)^{-1}(V_{kn}/p)^{2/d}`$ by the one-list proof. For $`k>1`$ its ratio to the optimum in (1) is $`\asymp_{P,k}p^{-2(k-1)(1/k-CH)/d}`$. At criticality the single width $`kn=(\ln p)/H+O(k)`$ has the same bounded rounding error used above. Thus consecutive dilations achieve order $`1/n`$ when $`u=0`$ and satisfy $`n\lambda(\mathbf c)\to\infty`$ when $`u>0`$ at every reducing prime.

## An effective lower bound at the neutral critical point

At $`kCH=1`$ and $`u>0`$ there is a computable $`c_P>0`$ such that, for each fixed $`k`$ and all sufficiently large reducing primes,

```math
                    n\lambda(\mathbf c)\ge\exp(c_P\log^* n).          \tag{6}
```

This holds for the consecutive tuple and, when $`k\ge2`$, for a proportion $`1-o(1)`$ of all nonzero dilation tuples. Here $`\log^* y`$ counts the natural logarithms required to reach $`1`$ or less. For a length-$`N`$ centered string of squared norm at most $`A`$ with integer carries, the boundary distance in the compactness proof satisfies

```math
                    \log^* L(P,A)\le C_P\ln(2+A).                     \tag{7}
```

Put $`W=\|P\|_1`$ and $`b_i=\sum_{j=0}^d P_jt_{i+j}`$ for $`0\le i<N-d`$. The nonzero carries have number and total absolute value at most $`W^2A`$ because $`\sum b_i^2\le W^2A`$ and they are integers. Write $`S`$ for forward shift. One estimate for homogeneous solutions will be useful. If $`P(S)v=0`$ on all complete windows of an interval and $`i`$ is at distance at least $`g\ge2d`$ from both ends, then

```math
                         |v_i|\le C_Pg^{-1/2}\|v\|_2.                 \tag{8}
```

Write the solution as $`v_{i+j}=\sum_z a_z z^j`$ over the distinct roots of $`P`$. The inverse Vandermonde matrix on each complete block of $`d`$ sites starting at offset $`j`$ bounds $`|a_z z^j|`$ by $`C_P`$ times the block norm. For $`|z|=1`$, square and sum over disjoint blocks within distance $`g`$ to obtain (8) for this summand. For $`|z|>1`$ use a rightmost block and for $`|z|<1`$ a leftmost block. Those estimates decay exponentially with $`g`$.

Take a nonempty cluster consisting of all the nonzero carries from $`a`$ to $`b`$, with $`D=b-a`$. It cannot have distance greater than

```math
        G(D)=\left\lceil(2+A)^{B_P}\exp(B_P(D+1))\right\rceil       \tag{9}
```

from both boundary markers $`-1,N-d`$ and every other carry, for a sufficiently large effective $`B_P`$. To see this, set $`g=\lfloor G(D)/3\rfloor`$ and let $`\chi`$ equal one on $`[a,b]`$, taper linearly to zero in $`g`$ integer steps on each side, and vanish elsewhere. Choose a unit-circle root $`\zeta`$ of $`P^*(T)=T^dP(T^{-1})`$. Pairing $`P(S)t`$ with $`\chi_i\zeta^i`$ gives

```math
   \left|F(\zeta)\right|\le C_P\sqrt{A/g},\qquad
   F(T)=\sum_{i=a}^b b_i T^{i-a}.
```

In the adjoint sum, the coefficient of $`t_j`$ is $`\sum_lP_l\chi_{j-l}\zeta^{j-l}`$. Cancellation of $`P(\zeta^{-1})`$ bounds each coefficient by $`dW/g`$, and at most $`2g+4d`$ are nonzero. All indices used lie in the given interval. If $`F(\zeta)\ne0`$, its absolute algebraic norm is at least one, and each other conjugate has modulus at most $`(1+W^2A)\max(1,|\sigma\zeta|)^D`$. Since $`M(P^*)=M(P)`$ this gives $`|F(\zeta)|\ge(1+W^2A)^{1-d}e^{-HD}`$, contradicting (9).

Thus $`P^*`$ divides $`F`$ integrally, since its leading coefficient is $`\pm1`$. The finite sequence $`Q`$ with generating Laurent polynomial $`T^{a+d}F(T)/P^*(T)`$ has exactly the specified cluster as its carry sequence. Its support lies in $`[a+d,b]`$. Integer long division gives $`\|Q\|_2\le (1+W^2 A)(D+1)(1+W)^{D+1}`$. On $`[a-g,b+g]`$ all complete carries of $`t-Q`$ vanish, and its norm there is at most $`\sqrt A+\|Q\|_2`$. Formula (8) at every site of $`Q`$ bounds $`|t_i-Q_i|`$ by less than $`1/2`$ upon increasing $`B_P`$. This contradicts $`|t_i|\le1/2`$ at any nonzero integer entry of $`Q`$. This proves (9).

For the bound on $`L`$, place the $`m\le W^2A`$ carry sites and both boundary markers on the integer line. Initially all are singleton clusters, with diameter bound $`D_0=0`$. Given the current clusters, merge every successive pair whose gap is at most $`G(D_j)`$ and take connected components. All new diameters are bounded by

```math
               D_{j+1}=(m+2)(D_j+G(D_j)+2).
```

Any new cluster without a boundary marker must contain at least two previous clusters. Otherwise the old cluster would have been isolated, in contradiction with (9). By induction each unanchored cluster at round $`j`$ contains at least $`2^j`$ carry sites. Thus $`L=D_{\lceil\log_2(m+1)\rceil}+d+2`$ works when $`m>0`$. When $`m=0`$, take $`L=d+2`$. The recurrence is monotone in $`m`$, so its integer upper bound $`\lceil W^2 A\rceil`$ may be used for all strings. For a sufficiently large effective $`K_P`$, put $`E_0=(2+A)^{K_P}`$ and $`E_{j+1}=\exp(\exp E_j)`$. Then $`D_j+d+2\le E_j`$ by induction. This proves (7), since the number of rounds is $`O_P(\log(2+A))`$.

Take $`A=\exp(c'_P\log^* n)`$ with $`c'_P>0`$ sufficiently small. Equation (7) gives $`\log^* L\le(\log^* n)/2`$ for large $`n`$, hence $`L=o(\ln n)`$ by iterating the exponential. A mode of total squared phase at most $`A`$ has a homogeneous middle of width $`m=N-2L`$ in each tested string. The separation following (5) gives squared energy at least $`c_P(V_m/p)^{2/d}`$ there for every nonzero mode. For the consecutive tuple, take $`N=kn`$. Here $`V_m/p\gg_P n^{u/2}e^{-2HL}`$, which grows as $`n^{u/2-o(1)}`$. This excludes such a mode at every reduction.

For independent uniform nonzero dilations take $`N=n`$. Bound each homogeneous middle by (5) with $`T=\sqrt A`$. Multiplication by $`x^L`$ preserves the uniform frequency at that middle. The probability of any nonzero mode of total squared phase at most $`A`$ is therefore bounded by

```math
           O_{P,k}\left(p^{1-k}+A^{kd/2}\frac{p}{V_{n-2L}^k}\right)
           \le O_{P,k}(p^{1-k})+n^{-ku/2+o(1)}.
```

The cosine comparison now gives $`n\lambda(\mathbf c)\ge8A/k`$. Taking $`c_P=c'_P/2`$ in (6) absorbs the fixed $`k`$ for sufficiently large $`p`$.
