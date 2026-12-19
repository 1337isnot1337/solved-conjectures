# The rank and volume of a progression capturing binary power sums

Let $`P`$ be the monic irreducible polynomial of a nontorsion algebraic unit $`\alpha`$, with degree $`d`$ and $`H=\ln M(P)`$. Take **any** prime $`p`$ and root $`x`$ of $`P`$ modulo $`p`$. Put $`Q=\ln p`$, and let $`W_n=\sum_{i<n}B_i x^i`$ have independent fair binary digits at sites $`0\le i<n`$. For $`1\le r\le d`$ and $`0<\delta\le1`$, write $`V_r(\delta)`$ for the least parameter volume $`\prod_{j=1}^r L_j`$ of any translated progression
```math
       z+\sum_{j=1}^r [0,L_j-1]_{\mathbb Z}g_j
```
containing $`W_n`$ with probability at least $`\delta`$. The directions can be selected after observing the law. Repeated values in this parametrization are allowed, and lengths one permit fewer than $`r`$ directions.

For a **fixed** $`P`$, let $`u`$ count its conjugates of absolute value one, counting both members of a complex pair. Fix $`C>0`$ and $`0<\delta_0<1`$, and take $`n=\lceil C Q\rceil`$. If $`CH<1`$, then at every sufficiently large prime admitting the indicated root, uniformly in $`\delta_0\le\delta\le1`$,
```math
 \begin{aligned}
 k&=1+\min\{n,\ln(1/(1-\delta))\},
 \\ V_r(\delta)&\asymp_{P,C,\delta_0}
       p^{1-r/d}\big[e^{nH}(nk)^{u/2}\big]^{r/d}.
 \end{aligned}                                                        \tag{1}
```
Use $`k=n+1`$ at $`\delta=1`$. In particular the exponent of $`p`$ is $`1-(r/d)(1-CH)`$. A neutral conjugate contributes a factor from a width of order $`\sqrt n`$ at any fixed $`\delta<1`$ and of order $`n`$ for the full support. If $`CH\ge1`$, the exponent equals one at each fixed positive mass. These assertions have no order or splitting-density restriction.

For a **varying** marked polynomial take $`d\le n`$ and $`d\le L\le n`$. Set $`m=\lfloor L/d\rfloor`$ and $`b_m=-\ln\int_0^1|\cos(\pi y)|^m\,dy=\tfrac12\ln m+O(1)`$. There is an absolute $`A`$ such that whenever $`Q>LH`$ a progression of volume $`V`$ and rank at most $`r`$ capturing mass $`\delta`$ satisfies
```math
  -\ln\delta\ge
   b_m\left[d-r-\frac{d\{\ln V+A d\ln(2dL)\}}{Q-LH}\right]_+.        \tag{2}
```
At the first $`d`$ sites the binary cube gives the sharper elementary estimate
```math
 \ln V \ge
 \left(1-\frac rd-\frac{\log_2(1/\delta)}d\right)Q
                -O\big(d\ln(2d)+dH\big).                              \tag{3}
```
Conversely, the **entire** law always fits in a rank-$`r`$ progression with
```math
 \ln V_r(1)\le
      (1-r/d)Q+(r/d)nH+O\big(d\ln(2nd)\big).                         \tag{4}
```
Thus if $`n\asymp Q`$, $`H\to0`$ and $`d\ln(2n)=o(Q)`$, then $`\ln V_r(\delta)/Q=1-r/d+o(1)`$ uniformly in $`1\le r\le d`$ and $`\ln(1/\delta)=o(d)`$. In particular containing a fixed positive mass in subpower volume requires $`r=(1-o(1))d`$, and rank $`d`$ suffices even for mass one. A sequence of nontorsion units with $`H\to0`$ would disprove Lehmer's conjecture. The inequalities themselves apply unconditionally to each mark.

## How much of the native dimension survives in the progression

Condition on the last $`n-L`$ digits so that at least $`\delta`$ of the prefix words land in one translate of the given progression. Let $`A_0`$ be their distinct native values in $`\mathcal O=\mathbb Z[\alpha]`$ and $`t`$ their affine dimension over $`\mathbb Q`$. Choose $`t`$ linearly independent differences from one anchor. Each difference $`v`$ satisfies $`|\sigma v|\le L\max(1,|\sigma\alpha|^{L-1})`$ at every embedding. For $`t\ge r`$ the sums of these differences with integer digits from zero to $`U`$ have $`(U+1)^t`$ distinct reductions as long as
```math
                      (t L U)^d e^{(L-1)H}\lt p .
```
Indeed a nonzero native difference of two sums has nonzero integral norm, divisible by $`p`$ if it vanishes upon reduction. Take $`U=\lfloor e^{(Q-LH)/d}/(2dL)\rfloor`$. All these sums belong to a centered rank-$`r`$ progression of volume at most $`(2tU+1)^r V`$. Hence
```math
          \ln V\ge (t-r)(Q-LH)/d-O(d\ln(2dL)).
```
If $`U=0`$, this estimate follows from $`\ln V\ge0`$. It also holds for $`t<r`$ whenever $`Q>LH`$.

The images of the selected endpoints are all equal in the free additive group $`\mathcal O/(\mathcal O\cap\mathop{\mathrm{span}}_{\mathbb Q}(A_0-A_0))`$ of rank $`d-t`$. Each disjoint block of $`d`$ consecutive powers is a basis before quotienting and supplies $`d-t`$ rationally independent columns afterward. Haar measure on the character torus sends their joint phases to uniform measure on the torus of dimension $`d-t`$: an integral square matrix of nonzero determinant induces a surjective torus map. In the Fourier bound for the largest atom discard the other factors with modulus at most one and apply Hölder over the $`m`$ blocks, each with exponent $`m`$. The resulting bound is $`e^{-b_m(d-t)}`$. Since this quotient has an atom of mass at least $`\delta`$, this gives (2). For $`L=d`$ the native word values form an affine copy of the ordinary binary cube. Its intersection with a rational affine $`t`$-plane has at most $`2^t`$ vertices, by injective coordinate projection onto $`t`$ sites. Thus $`t\ge d-\log_2(1/\delta)`$, giving (3), trivially also when $`Q\le dH`$. [Hölder on consecutive independent bases](the-finite-horizon-for-independent-binary-blocks-in-a-repeating-basis.md#a-collision-estimate-with-a-finite-number-of-independent-bases)

There is a stronger exponent at every prime when $`H\to0`$, $`n\asymp Q`$ and $`d\ln(2n)=o(nH)`$. For the very same progression,
```math
 -\ln\delta\ \ge\ nH\left[1-\frac rd-\frac{\ln V}{Q}-o(1)\right]_+ .    \tag{2a}
```
It suffices to take $`V\le p`$. Apply the dimension bound at $`L=n`$ to get $`t/d\le r/d+\ln V/Q+o(1)`$. Divide each embedding by $`\max(1,|\sigma\alpha|^{n-1})`$. The selected native endpoints belong to a ball of radius $`n\sqrt d`$ and to a real affine space of dimension at most $`t`$. Distinct points are at Euclidean distance at least $`e^{-nH/d}`$ by their nonzero integral norm. Packing in that affine space gives at most $`(1+2n\sqrt d\,e^{nH/d})^t`$ points. Each has probability at most $`\exp[-(1-o(1))nH]`$ by the finite native atom bound. Summing their probabilities proves (2a). When $`r=o(d)`$ and $`\ln V=o(Q)`$, a single most likely endpoint already gives the matching exponent: the entire native support has at most $`(Cn)^d e^{nH}`$ points by the unit-scale norm packing in embedding coordinates. Reduction can only increase its largest atom. [Finite native peak estimate](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md)


## Projecting an integral lattice to obtain the matching upper bound

Let $`\Gamma`$ be a Euclidean lattice of rank $`d`$ with a surjective homomorphism to $`\mathbb F_p`$. Suppose there are $`d`$ linearly independent lattice elements in the unit ball. Write $`B=1/\det\Gamma`$. All lattice elements in this ball have their images in a single rank-$`r`$ progression of volume at most
```math
                       (C\sqrt d)^{O(d)}p^{1-r/d} B^{r/d}.              \tag{5}
```
To see this, select $`d-r`$ independent vectors at the first successive minima of the index-$`p`$ kernel. By Minkowski's second theorem the product of their lengths is at most $`(C\sqrt d)^{d-r}(p/B)^{1-r/d}=:D`$. Here we used the geometric mean of the first minima and the volume of the Euclidean unit ball. In their span $`E`$ the saturated lattice $`\Gamma_E=\Gamma\cap E`$ has determinant at most $`D`$. Orthogonal projection gives a lattice $`\Gamma'`$ on $`E^\perp`$ with $`\det\Gamma_E\det\Gamma'=\det\Gamma`$. The projected short spanning family gives $`\det\Gamma'\le1`$, so $`\det\Gamma_E\ge1/B`$. If evaluation on $`\Gamma_E`$ is nonzero, its kernel has index $`p`$ there. The selected parallelepiped consequently has volume at least $`p/B`$. In this case (5) already pays for the whole field as one progression.

Otherwise evaluation factors through $`\Gamma'`$. Its dual has determinant $`B\det\Gamma_E\le BD`$ and determinant at least one. Choose $`r`$ independent dual rows $`f_j`$ with product of lengths at most $`(C\sqrt r)^r BD`$, again by Minkowski. Each row has length at least one since it has a nonzero integral value on some projected short vector. The index of the rows in the dual lattice is at most their product of lengths. If that index is divisible by $`p`$, (5) again suffices for the whole field. Otherwise evaluation modulo $`p`$ is a linear combination of these integer row coordinates: their coordinate matrix is invertible modulo $`p`$. The values of a row on the projected unit ball are integers of magnitude at most $`\|f_j\|`$. Their containing intervals have product of lengths at most $`3^r\prod_j\|f_j\|`$. This proves (5), including $`r=d`$ with the empty span.

To apply this bound, scale each real or complex embedding of $`\mathcal O`$ by dividing by $`n\sqrt d\max(1,|\sigma\alpha|^{n-1})`$. Use one complex coordinate plane per conjugate pair. All native endpoints and each of the first $`d`$ powers lie in the unit ball. The order has covolume $`2^{-u_2}\sqrt{|\mathop{\mathrm{disc}}P|}`$ before scaling, where $`u_2`$ counts all complex pairs. Consequently $`B\le(2n\sqrt d)^d e^{(n-1)H}`$, which proves (4). At fixed $`P`$ the smaller axis lengths $`1,n,|\sigma\alpha|^{n-1}`$ on contracting, neutral and expanding conjugates also contain all endpoints after a constant enlargement; these give the full-support upper in (1).

## The convex body visible at a given probability

In the rest of the proof fix $`P,C,\delta_0`$. Let $`K_k`$ be the centered product of intervals and disks with radii $`1,\sqrt{nk},|\sigma\alpha|^{n-1}`$ on contracting, neutral and expanding conjugates, respectively. Its volume is comparable to $`W_k=e^{nH}(nk)^{u/2}`$. The full word is contained in $`O_P(1)K_{n+1}`$. After centering at its expectation, the word is in $`O_{P,\delta_0}(1)K_k`$ with probability at least $`\delta`$: Hoeffding's inequality applies separately to each real component of each neutral conjugate, and the other coordinates are bounded deterministically. For $`k=n+1`$ use the full word bound. Center instead at any one endpoint in the selected region and double the radii, so the differences are integral. Formula (5) in this scaling gives the upper bound in (1). The first $`d`$ powers still have bounded scaled lengths.

Let $`A`$ be the native endpoints carried into a modular progression of mass at least $`\delta`$. We claim $`\mathop{\mathrm{conv}}(A-A)\supset c K_k`$ with $`c>0`$ depending only on the fixed parameters. First take $`k=1`$. Normalize a real functional to have Euclidean coefficient norm one in the scaled coordinates of $`K_1`$, removing the phase of $`(\sigma\alpha)^{n-1}`$ in the expanding coordinates. If its contracting component has norm bounded below, each of the first $`s`$ disjoint blocks of $`d`$ sites supplies a coefficient of magnitude bounded below by a constant depending on $`P,s`$. Indeed, evaluation on a fixed block of $`d`$ powers is injective on that space of functionals by Vandermonde. Expanding and neutral contributions on these fixed sites tend uniformly to zero. If the expanding part has norm bounded below, use the last $`s`$ blocks in reverse order with base $`\alpha^{-1}`$. Choose $`s`$ so that $`2^{-s}\binom{s}{\lfloor s/2\rfloor}<\delta_0`$. After reflecting signs, a sufficiently short interval imposes an antichain constraint on the selected coordinates. Sperner's bound shows that such a slab has probability less than $`\delta_0`$.

If the neutral component has norm bounded below, consider the middle half of the interval. Its neutral coefficients before the factor $`n^{-1/2}`$ have bounded supremum and squared sum $`\gg_P n`$ by summing geometric series on the distinct neutral conjugates. The other coefficients there are exponentially small. Thus $`\gg_P n`$ total coefficients have magnitude at least $`c_P/\sqrt n`$. An interval of width $`\eta`$ can meet at most $`1+C_P\eta\sqrt n`$ vertices on any increasing chain on those sites after reflecting their signs. A symmetric chain decomposition of the cube bounds its probability by $`O_P(\eta+n^{-1/2})`$. With $`\eta`$ sufficiently small this too is below $`\delta_0`$. Some component has norm bounded below in each direction. The width of $`A`$ in each normalized direction is therefore at least a fixed constant, which proves the claim at $`k=1`$ by the support-function description of a symmetric convex body.

For growing $`k`$, the preceding bound already handles a functional whose contracting and expanding contributions dominate its neutral contribution measured on $`K_k`$. Otherwise, normalize the neutral coefficient vector before the factor $`\sqrt{nk}`$ to norm one; the other scaled coefficients are then $`O_P(\sqrt{nk})`$. Again at $`\gg_P n`$ middle sites its scalar coefficients have magnitude at least $`c_P`$. Split those sites into $`\lfloor k/C_0\rfloor`$ groups of comparable sizes for a sufficiently large fixed $`C_0`$. With independent centered signs, each group sum has a fixed positive probability of exceeding a fixed fraction of its standard deviation, by its fourth moment, Paley–Zygmund, and symmetry. Require this in every group and a nonnegative sum from the remaining sites. Their total then exceeds $`c\sqrt{nk}`$ with probability at least $`\frac12 c_0^{\lfloor k/C_0\rfloor}>1-\delta`$ for all sufficiently large $`k`$, by choice of $`C_0`$. The same is true at the negative end. Both sets meet $`A`$, proving the required width. Bounded $`k`$ follows from $`k=1`$. This argument also covers $`\delta=1`$ and omits the neutral step if there are no neutral conjugates.

## Using a progression that captures only part of the word law

Fix an integer $`L_0\gg d/\delta_0^2`$. On each width-$`L_0`$ block some conditioning on the remaining bits leaves mass at least $`\delta_0`$ in the required translate. The surviving native differences on the unshifted block span the entire field over $`\mathbb Q`$. Otherwise a real hyperplane contains their translates. In each disjoint block of $`d`$ powers at least one coefficient of a normal functional is nonzero. After reflections, a single level on these coordinates is an antichain, of probability at most $`O(\sqrt{d/L_0})<\delta_0`$. As there are only finitely many families of length-$`L_0`$ words, there exist a fixed integer $`t\ge1`$ and a fixed cost $`C_0'`$ such that every $`t\alpha^i`$, $`0\le i<L_0`$, is a signed sum of at most $`C_0'`$ surviving differences for every such family. This follows by clearing the finitely many denominators of their spanning representations. Restoring the block's initial power and reducing puts every $`t x^i`$, $`0\le i<n`$, in $`C_0'(B_0-B_0)`$, where $`B_0`$ is the capturing progression. Here integer dilates of a set denote repeated sumsets.

In the norm with unit body $`K_k`$, the kernel ideal of evaluation has covering radius $`O_P(m_k)`$, where $`m_k=(p/W_k)^{1/d}`$. Indeed its scaled determinant is comparable to $`p/W_k`$ and every nonzero ideal element has norm in the number field divisible by $`p`$. The product of its scaled embedding moduli, with both complex multiplicities, is thus $`\gg_P p/W_k`$. All its successive minima are $`O_P(m_k)`$ by Minkowski's second theorem. Every residue has an integral representative $`y`$ in $`O_P(m_k)K_k`$.

The convex inclusion proved above puts $`y`$ in $`O_{P,\delta_0}(m_k)\mathop{\mathrm{conv}}(A-A)`$. By Carathéodory, rounding down the nonnegative coefficients of at most $`d+1`$ differences writes $`y`$ as a sum of $`O_{P,\delta_0}(m_k)`$ actual differences, plus an integral residual in $`O_P(1)K_{n+1}`$. This last containment uses only the deterministic bounds for each word separately. Every integral point of this enlarged full body is a signed word on the same $`n`$ sites of bounded digit height depending only on $`P`$ and the enlargement. Indeed the real word zonotope contains a constant multiple of the full body; represent the integral point also in the power basis, subtract the resulting polynomial from the real word and round the coefficients of the quotient by $`P`$. This costs at most $`\|P\|_1/2`$ in digit height. [Zonotope inclusion and integral digit rounding](which-reductions-admit-a-polynomially-weak-cut-on-a-prescribed-number-of-vertices.md#shapes-of-the-lifted-sets)

Multiply the representation of $`y`$ by the fixed integer $`t`$. The rounded differences cost $`O_{P,\delta_0}(m_k)`$ terms of $`B_0-B_0`$ and the remaining bounded-digit word costs $`O_{P,\delta_0}(n)`$ such terms by the block argument. At all large primes $`t`$ is invertible. Since $`y`$ ranges over every residue,
```math
              p\le \big[C_{P,\delta_0}(1+m_k+n)\big]^r V_r(\delta).
```
For $`CH<1`$, $`m_k\gg n`$ uniformly in $`k`$, giving (1). When $`CH\ge1`$, this inequality gives $`\ln V_r(\delta)\ge Q-O_{P,C,\delta_0}(\ln n)`$; the whole field gives the other bound.

At the original binary width $`C=1/\ln 2`$, a hypothetical sequence $`H\to0`$ of fixed units can be reduced one unit at a time at arbitrarily large primes of order above $`\sqrt p`$. Its rank-$`d`$ progressions really do cover all endpoints with logarithmic volume $`nH+o_P(n)`$. Bounded-rank inverse Littlewood–Offord estimates at polynomial concentration cannot exclude this: if $`E`$ is the negative logarithm of the largest atom, their parameter $`E/\ln n`$ can grow past $`d`$ by taking the prime sufficiently large for each source. The degree remains an arithmetic constraint in the fixed-exponent problem. [Fixed-source high-order reductions](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks) · [Nguyen and Vu, optimal inverse Littlewood–Offord theorems](https://arxiv.org/abs/1004.3967)
