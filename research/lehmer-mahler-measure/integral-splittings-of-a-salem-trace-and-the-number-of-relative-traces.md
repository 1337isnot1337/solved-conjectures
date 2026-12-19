# Integral splittings of a Salem trace and the number of relative traces

Let $`\lambda`$ be a Salem number of degree $`2n`$, put $`t=\lambda+\lambda^{-1}`$, $`F=\mathbb Q(t)`$ and $`s=4-t^2`$, and distinguish the embedding at which $`\lambda>1`$. For $`c>0`$ write $`[0,cs]_F`$ for the elements $`e\in\mathcal O_F`$ satisfying $`0\le\sigma(e/s)\le c`$ at **every** embedding. The distinguished embedding has $`s<0`$, so its inequality on $`e`$ runs from $`cs`$ to zero.

For bounded $`\log\lambda`$ and sufficiently large $`n`$, the critical interval has the exact description
```math
 [0,4s]_F=\{s(2+\zeta+\zeta^{-1}):
 \zeta\text{ a root of unity},\ \zeta+\zeta^{-1}\in F\}.
 \tag{A}
```
In fact, up to the growing threshold in (D), the sum of the archimedean excursions over **all** places is an integer multiple of the primitive Salem period. Every positive multiple below the threshold occurs at exactly two trace points. For the action containing the natural alternating group on the trace embeddings, (A) consists of the five integer multiples from zero to $`4s`$. The conclusions allow fractional $`e/s`$.

## The finite threshold at width three

The following finite test also applies to a number field $`F`$ of any signature and a nonzero $`s\in\mathcal O_F`$. Let $`N(s)=|\mathop{\mathrm{Norm}}_{F/\mathbb Q}s|`$, $`n=[F:\mathbb Q]`$, and require $`\sigma(e/s)\in[0,3]`$ as a real number even at complex embeddings. If $`N(s)\le2^{n/32}`$, all possible ratios are
```math
 0,\quad 1,\quad 2,\quad 3,\quad
 (3+\sqrt5)/2,\quad(3-\sqrt5)/2,
 \tag{B}
```
where the last two occur exactly when $`\sqrt5\in F`$. In particular $`[0,2s]_F`$ contains only $`0,s,2s`$. Thus $`s`$ admits no nontrivial integral decomposition into two summands in its own closed signature orthant.

Put $`w=e/s`$. If $`d=[\mathbb Q(w):\mathbb Q]`$ and $`a`$ is the positive leading coefficient of its primitive minimal polynomial $`f`$, then $`a^{n/d}\mid N(s)`$. Indeed $`\mathop{\mathrm{Norm}}_{F/\mathbb Q}(sX-e)`$ is an integer scalar times the primitive polynomial $`f^{n/d}`$, by Gauss's lemma. For $`d\ge2`$ use the nonzero integer discriminant of $`f`$. Its roots lie in an interval of width three, so the Vandermonde bound (6) below gives
```math
 1\le a^{2/d}\,3\delta_d
 \le \frac34\,2^{2/32}d^{1/(d-1)}2^{2/d}.
```
For $`d\ge32`$ the right side is at most $`(3/4)2^{1/8+5/31}<1`$ because both degree-dependent factors decrease. For $`d<32`$ we have $`a\le2^{d/32}<2`$. Thus $`w`$ is an algebraic integer. The inverse-pair roots of $`Y+Y^{-1}=2-w`$ are algebraic integers of modulus one at every embedding, hence roots of unity by Kronecker. For their order $`q`$, every primitive $`q`$th argument must have cosine at least $`-1/2`$. For odd $`q\ge5`$ the coprime residue $`(q-1)/2`$ violates this. For $`4\mid q`$, $`q\ge8`$, use $`q/2-1`$. For $`q\equiv2\bmod4`$, $`q\ge14`$, use $`q/2-2`$. The order $`2`$ also fails. The remaining orders $`1,3,4,6,10`$ give exactly (B), whose entries are all integral and have the required conjugates.

## The full excursion spectrum at critical width

For any nontorsion reciprocal algebraic unit $`\alpha`$ of degree $`2n`$ let $`H=\log M(\alpha)`$, $`t=\alpha+\alpha^{-1}`$, $`F=\mathbb Q(t)`$ and $`s=4-t^2`$. For $`u=e/s`$ with $`e\in\mathcal O_F`$, choose $`\beta`$ satisfying $`\beta+\beta^{-1}=u-2`$. For complex $`z`$, let $`g(z)`$ be the logarithm of the larger root modulus of $`Y^2-zY+1`$. Then $`g`$ vanishes on $`[-2,2]`$. If $`\alpha,\beta`$ are multiplicatively independent, they satisfy
```math
 H\left(\log N(s)+\sum_{\sigma:F\hookrightarrow\mathbb C}
                    g(\sigma u-2)\right)
 \ge\frac{4\cdot10^{-42}n}{(\log(12n))^{26}} .
 \tag{C}
```
Indeed their joint degree is at most $`4n`$. The degree-$`2n`$ polynomial $`\mathop{\mathrm{Norm}}_{F/\mathbb Q}(sY^2-(e-2s)Y+s)`$ has integer coefficients, leading coefficient of absolute value $`N(s)`$, and roots the inverse pairs above all embeddings of $`u`$. Its logarithmic Mahler measure is the parenthesis in (C). Its primitive irreducible factors have roots conjugate to $`\beta`$ or $`\beta^{-1}`$, each of the same absolute logarithmic Weil height. Thus $`2nh(\beta)`$ is at most that logarithmic measure, even if the quadratic splits over $`F`$. Use $`h(\alpha)=H/(2n)`$ and Pontreau's lower bound $`h(\alpha)h(\beta)\ge4\cdot10^{-42}/(D\log^{26}(3D))`$ with $`D\le4n`$. [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3). [The earlier two-height comparison for units](one-short-unit-line-over-a-fixed-totally-real-field.md#bounding-all-the-quadratic-norms-at-once).

When $`H\le B`$ is bounded, $`\log N(s)\ll_B\sqrt n\log(2n)`$. In fact $`N(s)=|P_\alpha(1)P_\alpha(-1)|`$, where $`P_\alpha`$ is the minimal polynomial. The confluent Vandermonde bound for the value at one of a separable degree-$`d`$ integer polynomial gives $`d^{-1}\log|P_\alpha(1)|\ll\sqrt{v\log(e/v)}`$ for $`v=(H+\log(2d))/d\le1/2`$. Apply it also after reversing the sign of the variable, with $`d=2n`$. Thus for bounded $`H`$, any independent $`\beta`$ must have $`\sum_\sigma g(\sigma u-2)\gg_B n/\log^{26}(12n)`$ for sufficiently large $`n`$. [Endpoint estimate and determinant proof](how-short-a-cycle-must-be-to-exceed-the-mahler-rate.md#the-value-at-one-of-a-powered-polynomial).

For any reciprocal signature (A) now follows for the segment defined at all embeddings. Its left side has $`\sum g=0`$, so $`\beta`$ is dependent with $`\alpha`$. A nonzero power of $`\beta`$ equals a power of $`\alpha`$, possibly the zeroth power. Every $`\beta`$ on this segment has all its conjugates on the circle. Comparing moduli at an expanding embedding of $`\alpha`$ forces that exponent of $`\alpha`$ to vanish. Hence $`\beta`$ is torsion. Each listed converse has $`e=s(2+\zeta+\zeta^{-1})`$ integral. The same endpoint estimate ensures the finite threshold in (B) in sufficiently large degrees.

For a Salem $`\lambda`$, define $`G(u)=\sum_\sigma g(\sigma u-2)`$ on the whole fractional ideal $`s^{-1}\mathcal O_F`$, with every embedding unconstrained. Put
```math
 T_n=\frac{4\cdot10^{-42}n}{H(\log(12n))^{26}}-\log N(s).
```
For bounded $`H`$ this threshold tends to infinity. For $`0<G(u)<T_n`$, equation (C) implies that $`\beta`$ is nontorsion and a nonzero power of it equals a nonzero power of $`\lambda`$. In particular it is a unit. Every nonzero power of $`\lambda`$ generates $`E=\mathbb Q(\lambda)`$. Otherwise a second embedding above its real expanding power would give a second conjugate of $`\lambda`$ of that same modulus. Inversion treats negative powers. It follows that $`E\subseteq F(\beta)`$ and both degrees over $`F`$ are at most two. Its involution sends $`\beta`$ to $`\beta^{-1}`$, the other root of its quadratic. The norm-one unit group has rank one by Dirichlet's theorem. The unit ranks of $`E`$ and $`F`$ are $`n`$ and $`n-1`$ respectively, and the norm image contains all squares of units of $`F`$. Its torsion is $`\{1,-1\}`$. Write $`\lambda_*>1`$ for the positive generator at the distinguished embedding.

The entire positive spectrum below the threshold and the elements realizing it are therefore
```math
 \begin{aligned}
 G(u)&=j\log\lambda_*,\qquad 0\lt j\log\lambda_*\lt T_n,\quad j\in\mathbb Z,
 \\ u&=2\pm(\lambda_*^j+\lambda_*^{-j}).
 \end{aligned}
 \tag{D}
```
Each listed $`u`$ is integral, belongs to $`F`$ and has exactly one contributing place, the distinguished embedding. The two signs give distinct values and $`\lambda_*^j+\lambda_*^{-j}`$ is strictly increasing for positive $`j`$. Thus each listed excursion has exactly two preimages in the whole fractional ideal. For fixed $`\Delta>0`$ the number of points with compact ratios in $`[0,4]`$ and distinguished ratio in $`(4,4+\Delta]`$ equals $`\lfloor\mathop{\mathrm{arcosh}}(1+\Delta/2)/\log\lambda_*\rfloor`$ in sufficiently large degrees.

If the trace Galois action contains the natural alternating group on $`n\ge5`$ letters, the point stabilizer is maximal and is not normal. Thus $`F`$ has no intermediate field and cannot itself be a real cyclotomic field, all of which are abelian Galois. The only real cyclotomic traces in $`F`$ are rational integers. Consequently (A) is exactly $`0,s,2s,3s,4s`$. Whenever $`\lambda+\lambda^{-1}\le3`$, the guaranteed field element $`(2+t)s`$ belongs to $`[0,5s]_F`$ and has nonrational ratio. The first positive integer dilation with such a point is exactly five for this action.

There is an obstruction to extracting an independent point by applying a fixed integer polynomial to $`t`$. If its compact values on a sequence of Salem inputs of bounded measure and unbounded degree lie in $`[0,4]`$, equidistribution on $`[-2,2]`$ forces the polynomial $`Q`$ to map the whole interval there. If $`Q`$ is nonconstant of degree $`j`$, its leading coefficient is an integer and $`\|Q-2\|_{[-2,2]}\le2`$. The monic Chebyshev polynomial $`C_j`$ defined by $`C_j(X+X^{-1})=X^j+X^{-j}`$ is the unique monic polynomial attaining the minimum norm two on this interval, by alternation at its $`j+1`$ extrema. Hence $`Q=2\pm C_j`$, exactly the powers already counted in (D). The same argument covers fixed $`Q(T)/(4-T^2)^k`$ with integer numerator and $`k\ge0`$. Boundedness on the dense interior and up to both endpoints forces full cancellation of the monic factors $`T-2,T+2`$ over the integers. A degree-uniform bound on the number of points in the enlarged strip would bound the primitive Salem period below. This counting bound remains open.

## Counting distinct levels for the full Lehmer problem

The positive-level classification extends to every reciprocal signature if $`\alpha`$ is reduced, meaning that distinct conjugates have nontorsion quotient. Keep the definitions of $`F,s,H,G,T_n`$ above, and put $`E=\mathbb Q(\alpha)`$. Then every nonzero power of $`\alpha`$ generates $`E`$, since powering leaves its distinct conjugates distinct. Let $`\iota`$ be the nonidentity automorphism of $`E/F`$, let $`U`$ be its group of relative norm-one units, and let $`\mu`$ be the torsion subgroup of $`U`$. In the free abelian group $`U/\mu`$, intersect the rational line through $`\alpha`$ with the integral lattice. Choose a lift $`\eta\in U`$ of a generator of that rank-one intersection. Put $`P=2nh(\eta)`$, where $`h`$ is the absolute logarithmic Weil height.

The distinct positive values below $`T_n`$ are exactly $`jP`$ for positive integers $`j`$ with $`jP<T_n`$. At each such level the full set of trace points in $`s^{-1}\mathcal O_F`$ is

```math
\left\{2+\zeta\eta^j+(\zeta\eta^j)^{-1}:\zeta\in\mu\right\}.
```

Indeed (C) forces dependence. For positive excursion, after killing torsion there are nonzero integers $`a,b`$ with $`\beta^a=\alpha^b`$. Thus $`E\subseteq F(\beta)`$, and both fields have degree at most two over $`F`$, with $`[E:F]=2`$. It follows that $`\beta`$ is a unit in $`E`$ and $`\iota\beta=\beta^{-1}`$. Up to inversion it is therefore $`\zeta\eta^j`$ as displayed. Conversely every listed unit gives an integral trace ratio and hence a point of the fractional ideal. The two embeddings of $`E`$ over each embedding of $`F`$ send the unit to a reciprocal pair. Summing the positive logarithms in each pair gives $`G(2+\beta+\beta^{-1})=2nh(\beta)=jP`$, including at complex places. Equal traces give equal or inverse units. Inversion reverses the nonzero exponent, so a positive level has exactly $`|\mu|`$ points. A nonzero power of $`\eta`$ is a nonzero power of $`\alpha`$ after killing torsion, and consequently $`\eta`$ generates $`E`$. In particular $`P=\log M(\eta)`$ and $`H`$ is a positive integer multiple of $`P`$.

Here is a fixed-window formulation covering **all** integral polynomials. Take the fixed ceiling $`1<M(\alpha)\le5/4`$ and range over reduced reciprocal integral units in all sufficiently large degrees. For each form its set of distinct values

```math
\mathcal L_\alpha=\{G(u):u\in s^{-1}\mathcal O_F,\quad 0\lt G(u)\le1\}.
```

Then $`|\mathcal L_\alpha|=\lfloor1/P\rfloor`$, since $`T_n>1`$ uniformly in sufficiently large degrees under that ceiling. An absolute upper bound for $`|\mathcal L_\alpha|`$ is equivalent to the uniform Mahler gap. A gap bounds $`P=\log M(\eta)`$ below. In the other direction, a count at most $`C`$ gives $`H\ge P>1/(C+1)`$.

There is an unconditional degree-dependent bound. Apply Voutier's inequality to the nontorsion unit $`\eta`$, whose degree is $`d=2n`$. Its logarithmic measure exceeds $`\tfrac14(\log\log d/\log d)^3`$, so the number of distinct levels in this window is strictly less than $`4(\log d/\log\log d)^3`$ for the degrees under consideration. [Voutier's explicit height bound](https://arxiv.org/abs/1211.3110).

To check the reduction in the other direction for arbitrary integral polynomials, a nonmonic leading coefficient of absolute value at least two already gives measure at least two. For a smaller measure above one, take a monic nontorsion irreducible factor after a possible sign change and removal of powers of the variable. A factor with measure at most $`5/4`$ is a unit and is reciprocal by Smyth's nonreciprocal bound. If two conjugates of such a unit have root-of-unity quotient, choose $`m`$ for which their powers coincide, put $`K=\mathbb Q(\alpha^m)`$ and $`d=[E:K]>1`$. Its relative norm $`\gamma`$ to $`K`$ is $`\alpha^d`$ times a root of unity, since all conjugates over $`K`$ have the same $`m`$th power. Thus $`M(\gamma)^{[K:\mathbb Q(\gamma)]}=M(\alpha)`$, and $`\gamma`$ is again a nontorsion unit of smaller degree. Iterating reaches a reduced reciprocal unit of no larger measure. The finitely many bounded-degree units under the fixed ceiling have a positive minimum logarithmic measure after torsion is removed. This proves the equivalence. The uniform bound on the number of levels remains open. [Smyth's nonreciprocal bound](https://www.maths.ed.ac.uk/~chris/papers/Smyth240707.pdf#page=7). [Norm descent for reduced units](mahler-gap-for-solvable-splitting-fields.md).

## Independent points from principal relations between split ideals

There is an intrinsic source of points independent of $`\lambda`$ that does not prescribe an archimedean trace. For each split prime $`\mathfrak p`$ of $`F`$ choose one prime $`\mathfrak P`$ above it in $`E`$, and write $`\bar{\mathfrak P}`$ for the other. Suppose a nonzero integer vector $`(v_{\mathfrak p})`$ of finite support gives a principal relation. Then
```math
 J=\prod_{\mathfrak p}(\mathfrak P/\bar{\mathfrak P})^{v_{\mathfrak p}}=(x),
 \qquad W=\sum_{\mathfrak p}|v_{\mathfrak p}|\log N_F\mathfrak p
 \quad\Longrightarrow\quad
 H(2W+H/2)\ge\frac{8\cdot10^{-42}n}{(\log(6n))^{26}} .
 \tag{E}
```
Here $`N_F\mathfrak p`$ denotes the cardinality of the residue field. The element $`x/\bar x`$ has norm one over $`F`$ and principal ideal $`J^2`$. Choose $`k\in\mathbb Z`$ nearest to $`-\log|x/\bar x|/H`$ at the distinguished real embedding, and set $`\gamma=(x/\bar x)\lambda^k`$. All compact absolute values are one. The opposing real logarithms have magnitude at most $`H/2`$. The finite denominator ideal of $`\gamma`$ has norm $`\exp(2W)`$, since the two primes over each split $`\mathfrak p`$ have the same norm. Thus $`2nh(\gamma)\le2W+H/2`$. The nonzero prime valuations make $`\gamma`$ multiplicatively independent of the unit $`\lambda`$. Apply Pontreau in the degree-$`2n`$ field $`E`$, giving (E). The analogous use of split prime ideals to detect distinct classes via heights of possible generators has a precedent in work on class-group torsion. [Ellenberg and Venkatesh, Section 2](https://math.stanford.edu/~akshay/research/sch.pdf).

For example, if $`m`$ is the class order of $`\mathfrak P/\bar{\mathfrak P}`$ then (E) applies with $`W=m\log N_F\mathfrak p`$. More generally put $`R=4\cdot10^{-42}n/(H\log^{26}(6n))-H/4`$. Distinct split-prime exponent vectors of weight less than $`R/2`$ give distinct classes in the kernel of the norm on ideal class groups, since a difference has weight less than $`R`$. In bounded-measure families, the vectors $`0\le v_{\mathfrak p}\le\mathop{\mathrm{ord}}_{\mathfrak p}(s)`$ on split primes dividing $`(s)`$ already give distinct classes for large $`n`$. Their pairwise difference weights are at most $`\log N(s)\ll_B\sqrt n\log(2n)`$. This forces either a large split-prime class order or a large prime norm whenever $`H`$ is small. Neither quantity has a uniform upper bound here.

## Large splittings at the distinguished embedding

Consider $`e\in\mathcal O_F`$ such that $`0\le\sigma e\le\sigma s`$ at every other embedding. Along any sequence with $`n\to\infty`$ and $`\log\lambda=o(n)`$, every $`e\ne0,s`$ satisfies
```math
 \liminf |e|^{1/n}\ \ge\ 1/t_{\mathbb Z}([0,1]).
 \tag{1}
```
Here $`|e|`$ is the absolute value at the distinguished embedding and $`t_{\mathbb Z}([0,1])`$ is the integer Chebyshev constant. Moreover, for every $`1<C<4`$ the number of such elements with $`|e|\le C^n`$, including the two endpoints when present, is bounded by a constant depending only on $`C`$ once $`n`$ is sufficiently large. Both estimates hold for arbitrary Salem trace fields. The second estimate also bounds the number of distinct product traces for two specified hyperbolic conjugacy classes in arithmetic hyperbolic surfaces.

The field $`F`$ has $`n-1`$ compact embeddings, where $`\sigma t=2\cos\theta_\sigma`$ and $`\sigma s=4\sin^2\theta_\sigma`$. At the distinguished embedding $`s=-4\sinh^2(\log\lambda)`$. Write $`N`$ for the absolute field norm in the sense $`N(a)=|\mathop{\mathrm{Norm}}_{F/\mathbb Q}(a)|`$. Then
```math
 \prod_{\sigma\ \mathrm{compact}}\sigma s\le\exp(o(n)),
 \qquad 1\le N(s)\le\exp(o(n)).
 \tag{2}
```
Indeed the Weil height of $`\lambda`$ is $`(\log\lambda)/(2n)\to0`$. The compact conjugate angles tend to Haar measure, since discarding the two real conjugates changes their normalized distribution by $`O(1/n)`$. Apply equidistribution first to the continuous truncations $`\max\{-T,\log(4\sin^2\theta)\}`$. Their Haar integrals decrease to zero by the logarithmic integral of $`|1-e^{2i\theta}|`$. The distinguished factor satisfies $`\log^+|s|=o(n)`$. [Bilu, Theorem 1.1](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf). [Endpoint norms for bounded total measure](relative-lvalue-damping.md#8-fixed-cyclotomic-resultants-remove-the-exponential-relative-discriminant-loss).

For $`e\ne0,s`$, the integer $`N(e(s-e))`$ is positive. The compact factors are bounded by $`(\sigma s)^2/4`$. In particular
```math
 |e(s-e)|\ge
 \frac{4^{n-1}}{(\prod_{\sigma\ \mathrm{compact}}\sigma s)^2}.
 \tag{3}
```
Consequently $`|e|\ge 2^{n-o(n)}`$, since $`|s|\le\exp(o(n))`$. To get (1), fix any nonzero integer polynomial $`P`$ of degree $`k\ge1`$ and let $`v=\|P\|_{[0,1]}`$. The ratio $`e/s`$ tends to infinity in absolute value by (3). Thus $`s^kP(e/s)`$ is a nonzero algebraic integer for large $`n`$. Its compact factors have magnitudes at most $`v(\sigma s)^k`$, and the distinguished factor is at most $`\|P\|_1\max(|s|,|e|)^k`$, where $`\|P\|_1`$ is the sum of its absolute coefficients. Its norm and (2) give $`\liminf |e|^{1/n}\ge v^{-1/k}`$. Take the supremum over fixed $`P`$. For example, the bound $`t_{\mathbb Z}([0,1])<0.4232`$ already gives a base greater than $`2.36`$. A previous application in this dossier treats integral projectors for a particular higher-dimensional family of geodesics. [Pritsker, *Small polynomials with integer coefficients*](https://arxiv.org/abs/math/0101166). [The projector estimate RV3](self-returns-as-reversible-closed-geodesics.md#a-larger-separation-for-the-whole-marked-family).

There is a version with complex trace places. Let $`\alpha`$ be any nontorsion reciprocal integral unit of degree $`2n`$, again $`t=\alpha+\alpha^{-1}`$, $`s=4-t^2`$. Write $`P_\alpha`$ for its minimal polynomial. If $`\log M(\alpha)=o(n)`$ then $`\log N(s)=o(n)`$. Indeed $`N(s)=|P_\alpha(1)P_\alpha(-1)|`$. Write a conjugate as $`z=r u`$, $`|u|=1`$. Radial projection of the Bilu measures preserves the Haar limit. For either sign,
```math
 \log|z\pm1|\le
 \log\max(|u\pm1|,e^{-T})+C_T|\log r|.
```
To see this, divide by $`\max(r,1)`$, use the triangle inequality and $`1-\min(r,r^{-1})\le|\log r|`$, and apply $`\log(1+x)\le x`$. The sum of the radial errors is $`2C_T\log M(\alpha)=o_T(n)`$. First take $`n\to\infty`$ and then $`T\to\infty`$.

Suppose $`u=e/s`$ with $`e\in\mathcal O_F\setminus\{0,s\}`$ and $`\sigma u\in[0,1]`$ on a set $`G`$ of $`\kappa n`$ embeddings, counting complex embeddings separately. Write $`H_{\mathrm{out}}=\sum_{\sigma\notin G}\log^+|\sigma u|`$. For every positive integer $`m`$ the norm of $`e^m(s-e)`$ gives the finite bound
```math
 H_{\mathrm{out}}\ge
 \frac{n\{\kappa\log(m+1)-(1-\kappa)\log2\}}{m+1}
 -\log N(s).
 \tag{4}
```
In fact $`x^m(1-x)\le1/(m+1)`$ on $`[0,1]`$ and $`|x^m(1-x)|\le2\max(1,|x|)^{m+1}`$ everywhere. For any fixed positive lower bound on $`\kappa`$ choose $`m`$ to make the numerator positive. This forces $`H_{\mathrm{out}}\gg_\kappa n`$ even if some of the remaining trace embeddings are nonreal. When $`|G|=n-o(n)`$, replacing this test by $`P`$ as above gives $`\liminf H_{\mathrm{out}}/n\ge-\log t_{\mathbb Z}([0,1])`$. Each fixed test eventually has $`P(u)\ne0`$ because (4) bounds $`H_{\mathrm{out}}`$ below linearly while a root of a fixed polynomial contributes at most $`O_P(n-|G|)`$.

## A finite bound for several distinct traces

For $`r\ge2`$ let $`q=\binom r2`$ and define
```math
 \delta_r=\max_{0\le x_1,\ldots,x_r\le1}
 \left|\prod_{i\lt j}(x_j-x_i)\right|^{1/q}.
```
If a totally real field of degree $`n`$ contains $`r`$ distinct algebraic integers, and at each embedding their images lie in an interval of width $`L_\sigma`$, then
```math
 \prod_\sigma L_\sigma\ \ge\ \delta_r^{-n}.
 \tag{5}
```
Their Vandermonde product has positive integer absolute norm. Each embedding contributes at most $`(\delta_r L_\sigma)^q`$. An explicit estimate sufficient below is
```math
 \delta_r\le\tfrac14\,r^{1/(r-1)}2^{2/r}.
 \tag{6}
```
Evaluate the Vandermonde determinant in the monic shifted Chebyshev basis. The column of degree $`j>0`$ has maximum at most $`2\,4^{-j}`$ on $`[0,1]`$, and the constant column has maximum one. Hadamard's inequality gives (6). In particular for $`C<4`$ fix $`r=r(C)`$ large enough that $`\delta_r^{-1}>C`$. If $`r`$ integral splittings belong to $`[-C^n,C^n]`$ at the distinguished site, then (2) and (5) give $`2C^n\exp(o(n))\ge\delta_r^{-n}`$, a contradiction for large $`n`$. The exact interval widths in (5) can also be used with several exceptional places.

## Product traces and arithmetic hyperbolic surfaces

Let a quaternion algebra over a totally real field $`F`$ of degree $`n\ge2`$ split at one real embedding and be definite at all others. Work in a fixed order. Let $`A,B`$ be hyperbolic norm-one elements at the split embedding with fixed reduced traces $`a,b`$. Put $`s_a=4-a^2`$, $`s_b=4-b^2`$, and set $`L_\sigma=\sqrt{|\sigma(s_a s_b)|}`$. At a compact embedding, identify the quaternions of norm one with $`\mathrm{SU}(2)`$. The scalar part of their product gives
```math
 \sigma\mathop{\mathrm{tr}}(AB)=
 \tfrac12\{\sigma(ab)-L_\sigma\cos\gamma_\sigma\},
```
where $`\gamma_\sigma`$ is the angle between the two imaginary directions. Thus the allowed interval has width $`L_\sigma`$. At the split site the same formula has signed factor $`\cos\gamma`$ for intersecting axes and $`\pm\cosh d`$ for disjoint axes at distance $`d`$. This follows by writing each determinant-one matrix as its scalar part plus a traceless part, and using the polar form of $`X\mapsto-\det X`$ on the traceless matrices. The normalized traceless parts are unit spacelike normals in the hyperboloid model of the plane. The same interval bound holds for coincident or asymptotic axes by the limiting factor $`\pm1`$.

If $`r`$ distinct values of $`\mathop{\mathrm{tr}}(AB)`$ occur with axis distance at most $`D`$ and fixed $`a,b`$, the common primary interval therefore has width $`L_1\cosh D`$. Equation (5) yields
```math
 \cosh D\ge
 \frac{\delta_r^{-n}}{\sqrt{N(s_a)N(s_b)}}.
 \tag{7}
```
Suppose the positive logarithms of the expanding eigenvalue moduli of both matrices are $`o(n)`$. The trace of each generates $`F`$ since exactly one embedding has absolute value greater than two. Its inverse-pair eigenvalues have degree $`2n`$ since the quadratic discriminant is negative at a compact place. After a possible sign change the expanding root is Salem. Equation (2) applies separately to both traces. Hence for each $`\varepsilon>0`$ the number of distinct relative product traces with $`D\le(\log4-\varepsilon)n`$ stays bounded solely in terms of $`\varepsilon`$ for sufficiently large $`n`$. Different pairs of axes can have the same product trace.

One also gets an individual bound from the algebraic integer $`v=2-\mathop{\mathrm{tr}}[A,B]`$. At a compact embedding, quaternion multiplication gives
```math
 \sigma v=\tfrac14\,\sigma(s_a s_b)\sin^2\gamma_\sigma .
```
For instance this follows by substituting the compact trace formula in $`v=4-a^2-b^2-\mathop{\mathrm{tr}}(AB)^2+ab\mathop{\mathrm{tr}}(AB)`$. A zero value implies commuting, since the norm-one quaternions commute when their imaginary directions are parallel and an embedding is injective. For a noncommuting pair, $`N(v)\ge1`$ gives at the split site
```math
 |v_1|\ge 4^{n-1}\bigg/\prod_{\sigma\ \mathrm{compact}}\sigma(s_as_b).
 \tag{8}
```
In the sublinear length regime the right hand side is $`4^{n-o(n)}`$. If the axes intersect, the split-site formula gives $`|v_1|\le|s_as_b|/4=\exp(o(n))`$, which excludes such intersections for large $`n`$. For disjoint axes it gives $`|v_1|=|s_as_b|\sinh^2 d/4`$, so the exact inequality is $`\sinh d\ge 2^n/\sqrt{N(s_a)N(s_b)}`$.

Every Salem input occurs in this setting through $`(t^2-4,-1)_F`$, which contains $`F(\lambda)`$ and has the prescribed real signatures. The element $`\lambda`$ lies in an order, for example $`\mathcal O_F[\lambda]\oplus\mathcal O_F[\lambda]j`$ with $`j^2=-1`$ and $`j\lambda j^{-1}=\lambda^{-1}`$. The arithmetic Margulis lemma already gives a degree-linear scale for the subgroup generated by elements of small common displacement. The finite norm bounds above concern specified words and distinct product-trace values. They leave open the upper bound on distances to enough distinct product traces that would be needed to deduce a lower bound on $`\log\lambda`$ itself. [Frączyk, Hurtado and Raimbault, Theorem C](https://arxiv.org/pdf/2202.13619).
