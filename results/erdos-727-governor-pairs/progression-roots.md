# A comparison theorem for several progressions with distinct prime roots

This is the ergodic input to the [grouped slope estimate](grouped-slopes.md). It allows different shifts to use the same prime. The resulting averages can depend on the residues of the primes. No independence of terms *within* one progression is claimed.

## Statement

Let $`(X,\mu,T)`$ be an ergodic inverse limit of ergodic nilsystems on a standard probability space. For each $`1\le i\le r`$ fix a finite set $`J_i`$ of nonzero integers. Write $`T^a f(x)=f(T^a x)`$. For each $`v`$ let $`p_{i,v}`$ be distinct primes with minimum tending to infinity. On invariant factors $`\mathcal A_{i,v}`$ suppose we have invertible measure preserving transformations with

```math
R_{i,v}^{p_{i,v}}=T|_{\mathcal A_{i,v}} .
```

Take functions $`u_{i,j,v}`$ on these respective factors, bounded by one, converging in $`L^2(X)`$ to $`u_{i,j}`$. For $`W=\prod_{\ell\le w,\ \ell\ \mathrm{prime}}\ell`$ define

```math
C(v,w,N)=
\frac{\displaystyle\sum_{n\le N,\ (n,W)=1}\frac1n
 \int\prod_{i=1}^r\prod_{j\in J_i}R_{i,v}^{jn}u_{i,j,v}\,d\mu}
{\displaystyle\sum_{n\le N,\ (n,W)=1}\frac1n}.
```

Consider any second array with the same $`X,T,J_i`$ and the same limiting functions, with primes $`p'_{i,v}`$, possibly different factors and roots, and averages $`C'`$. Suppose that for every fixed positive integer $`d`$ we have eventually $`p_{i,v}\equiv p'_{i,v}\pmod d`$ for every $`i`$.

**Progression comparison.** Under these assumptions,

```math
\lim_{v\to\infty}\limsup_{w\to\infty}\limsup_{N\to\infty}
|C(v,w,N)-C'(v,w,N)|=0.
```

The two lists may overlap. The transformations on different factors need not commute.

## Large powers on a product of connected nilsystems

We first prove the precise separation used below. Let $`(K_i,S_i)`$ be fixed ergodic nilsystems on connected nilmanifolds. Write $`A=\prod_i p_i`$ with distinct primes. For any positive integer $`D`$, put

```math
V=\prod_i S_i^{D A/p_i}.
```

As $`\min p_i\to\infty`$, every $`V`$-invariant probability tends weakly to product Haar measure, uniformly in $`D`$. Here the systems are fixed while the invariant probability and the exponents can change. For comparison see the related [approximate orthogonality of powers on nilmanifolds](https://www-users.mat.umk.pl/~mlem/files/FlFrKuLe.pdf). We give the argument for the particular many-factor and common-multiplier assertion needed here.

To include disconnected acting groups, represent each $`K_i`$ as $`G/\Gamma`$ with $`G`$ nilpotent, and write the translating element as $`u\gamma`$ with $`u\in G^\circ`$ and $`\gamma\in\Gamma`$. This is possible by connectedness of the space, which gives $`G^\circ\Gamma=G`$. On $`G^\circ/(\Gamma\cap G^\circ)`$ the map is translation by $`u`$ following conjugation by $`\gamma`$. On the connected horizontal torus of this last presentation, using additive coordinates, it takes the form

```math
z\longmapsto (I+B)z+b
```

with $`B`$ integral nilpotent, since repeated commutators with $`\gamma`$ terminate. For a nonzero row character $`\eta`$ put $`d=1+\max\{a:\eta B^a\ne0\}`$. Then $`\eta B^{d-1}`$ is a nonzero invariant row for the linear part. Consequently $`\eta B^{d-1}b`$ is irrational modulo one, since otherwise a multiple would give a nonconstant invariant character. In $`\eta(S_i^n z)`$ the coefficient of $`n^d`$ is

```math
\alpha_i=\eta B^{d-1}b/d!
```

modulo rational ambiguity, independent of the initial point. Indeed the starting coordinate contributes only through degree $`d-1`$ and the last translation term is $`\binom nd\eta B^{d-1}b`$.

For any fixed nonzero horizontal character of the product take the largest such degree $`d`$ among its nonzero entries, attained on $`I`$. At the powers in $`V`$ the top coefficient is

```math
(DA)^d\sum_{i\in I}\alpha_i/p_i^d.
```

It is irrational for all sufficiently large minimum primes. In the rational vector space $`\mathbb R/\mathbb Q`$ take coordinates in the span of the finitely many $`\alpha_i`$. If the sum were rational, a nonzero coordinate after clearing fixed denominators would give $`\sum_{i\in I} b_i/p_i^d=0`$ with fixed integers not all zero. Multiplication by $`A^d`$ and reduction modulo each $`p_i`$ rules this out.

For completeness the polynomial sequences here fit [Green and Tao, Theorem 2.9](https://arxiv.org/abs/0709.3562). Pass to the simply connected cover of each identity component with the inverse image lattice. Conjugation lifts to a unipotent automorphism preserving that lattice. On the cover the iterates come from $`(u\gamma)^n z\gamma^{-n}`$, with $`\gamma`$ now denoting the generator acting by this automorphism in a semidirect product. This product is nilpotent. Indeed its iterated commutators project to those in the original group, and a sufficiently long commutator taking values in the discrete covering kernel is constant on each choice of the integer exponents, hence trivial by setting the connected coordinates to the identity. The same argument works if the original generator has relations in $`G`$. The expression lies in the connected group and is polynomial of bounded degree there. One can see this by iterating $`z\mapsto u\,\gamma z\gamma^{-1}`$ in exponential coordinates adapted to the lower central series of the semidirect product. On each successive layer the first difference is a polynomial in earlier coordinates by the finite Baker–Campbell–Hausdorff formula, so induction and summation give polynomial coordinates. Equivalently, polynomial coordinates of bounded degree in a fixed Mal'cev basis give a polynomial sequence for a fixed dilation of the lower central series filtration. Replacing $`n`$ by any integer multiple leaves this degree bound unchanged.

Fix a Lipschitz test and a positive tolerance. On these fixed connected presentations, failure of equidistribution at this tolerance along arbitrarily long initial intervals would give a nonzero horizontal character of bounded size with bounded $`C^\infty[N]`$ norm on those intervals. The bound on character size is independent of the coefficients, starting point and powers. There are only finitely many such characters. For sufficiently large minimum primes every one has the irrational top coefficient just proved. For fixed powers this forces the norm to diverge with $`N`$, since the leading coefficient in the binomial basis is also irrational. Thus all orbit averages have limiting deviation at most the tolerance, which also holds after integration against any invariant probability by boundedness and invariance. Continuous approximation gives the claimed weak convergence.

## Progressions on an ergodic system

We use the following consequence of [Moreira and Richter, Corollary 2.3](https://arxiv.org/abs/1609.03631), with their [corrigendum](https://doi.org/10.1017/etds.2023.61). For an invertible ergodic $`U`$, the sequence

```math
a(n)=\int h_0(x)\prod_{j\in J} U^{jn}h_j(x)\,d\mu
```

for bounded functions has zero Fourier mean at every frequency outside the discrete spectrum of $`U`$. Translate the full set of indices, including zero, to start at zero and fill gaps by ones. This also permits negative $`j`$. We only use this for rational frequencies. The erroneous simultaneous assertion about *all* eigenvalues of almost every orbit closure in the original Theorem 7.1 is unnecessary.

Two consequences will be useful.

1. If $`U^p`$ is ergodic for a prime $`p`$ and $`p\nmid L`$, the averages of $`a(n)`$ on any two classes modulo $`pL`$ agreeing modulo $`L`$ are equal in the limit. Indeed frequencies of denominator divisible by $`p`$ are absent, and the other characters modulo $`pL`$ agree on those classes. An eigenvalue of order divisible by $`p`$ would give one of order $`p`$ by taking a power of its unit eigenfunction.
2. In an ergodic nilsystem $`K`$ with $`d`$ connected components, the rational eigenvalues have order dividing $`d`$ by total ergodicity of the return maps. The averages on classes modulo a multiple of $`d`$ agree with those on the corresponding classes modulo $`d`$.

Both facts apply also to logarithmic averaging by partial summation. Limits on progressions exist by multiple ergodic convergence, or by the nilsequence decomposition in the cited paper. Since $`h_0`$ can be arbitrary, these are identities of conditional progression distributions with the starting point retained.

More explicitly on a finite-dimensional nilsystem and for $`x\in K`$, let $`\nu_{x,b,L}`$ denote the limiting law of

```math
(T^{j(b+Ln)}x)_{j\in J}
```

under averaging in $`n`$. This is Haar probability on the orbit closure, an ergodic nilsystem for $`\prod_j T^{jL}`$ by the nilrotation orbit theorem (see [Moreira and Richter, Section 3.2](https://arxiv.org/abs/1609.03631)). By item 2, for almost every $`x`$, it depends only on $`b\bmod d`$ when $`d\mid L`$. Test first on a countable dense family of continuous products and then use all countably many progressions. In particular $`\nu_{x,b,d}`$ is supported on a **connected** orbit closure. Otherwise the step-$`d`$ map cycles several components and taking the corresponding multiple of the step gives a different distribution. For an inverse limit the laws are defined by consistent projection to the finite stages, and are invariant under the indicated product map. The starting point here can be a point of the full inverse limit, with its image used at each stage.

## Lifting the joint law

Suppress $`v`$. Approximate the finitely many limiting functions by continuous functions $`f_{i,j}`$, bounded by one, on a single finite-dimensional nilsystem factor $`K`$ with $`d`$ components. Make the sum of $`L^1`$ errors less than $`\epsilon`$. The approximations are on $`X`$ and need not be measurable on the varying factors. This is the reason for the lift below.

Take the primes larger than $`d`$ and $`w`$ at least their maximum and $`d`$. Set $`A=\prod p_i`$, $`Q=[A,W,d]`$ (least common multiple), $`L_i=Q/p_i`$. Then $`p_i\nmid L_i`$ and $`d\mid L_i`$. Split the averaging index into classes $`a\bmod Q`$ with $`(a,W)=1`$. For fixed parameters these have equal limiting weight. Choose $`b_i`$ solving

```math
p_i b_i\equiv a\pmod{L_i}.
```

Within one such class, retain $`x`$ and the joint tuple of all progression points on their respective factors. Take any subsequential limiting distribution. For precision, one can take compact metric models for the standard probability spaces with the maps and coordinates in question coded by countably many bounded functions and their translates. For the starting coordinate use the compact inverse limit model of $`X`$. Each individual marginal is fixed, so measurable test functions of a single coordinate can be approximated in $`L^1`$ by continuous ones with uniform error in product tests. Thus a weak limit on the product also tests arbitrary bounded measurable products. In particular the limit is invariant under leaving $`x`$ fixed and applying $`T^{jL_i}`$ on its $`(i,j)`$ coordinates, by changing the index by $`Q`$ and using $`R_i^Q=T^{L_i}`$. The shift costs vanishing normalized logarithmic weight.

Condition on $`x`$. The marginal in group $`i`$ equals the image under the factor map, coordinate by coordinate, of

```math
\nu^{(i)}_{x,b_i,L_i}
```

for $`T`$ on $`X`$ and index set $`J_i`$. Indeed test against any function of the starting point. Project that function to $`\mathcal A_i`$ for this one-group calculation. On this factor $`R_i^{p_i}=T`$ is ergodic. Item 1 permits changing $`a\bmod Q`$ to $`p_i b_i\bmod Q`$. The new progression under $`R_i`$ is exactly the progression $`b_i+L_i n`$ under $`T`$, proving the marginal assertion. This substitution is performed for each **marginal** only.

Lift the joining to the full $`X`$ progression coordinates by taking the conditional laws of the displayed measures over their factor images independently between groups, given the original joining and $`x`$. The lift is invariant under the same product of powers upstairs. Indeed the maps intertwine the actions, and uniqueness of disintegration transports the conditional laws equivariantly under these invertible maps. All claims are almost everywhere assertions for countably many parameters. Unconditionally each lifted coordinate has law $`\mu`$ by invariance, since this is true of the progression coordinates before taking limits.

We may now replace the pulled-back $`u_{i,j,v}`$ by the fixed continuous $`f_{i,j}`$, at total cost at most $`\epsilon+o_v(1)`$ after integrating over $`x`$. Here the cost is bounded using the **unconditional** single-coordinate marginals, uniformly in all the progressions and all the joinings. Project to $`K`$. For almost every fixed starting point, group $`i`$ has law $`\nu^{(i)}_{x,b_i,d}`$ on $`K^{J_i}`$, where $`x`$ now denotes its image in $`K`$. This is a connected ergodic nilsystem for $`S_i=\prod_{j\in J_i} T^{jd}`$. The projected joining is invariant under

```math
\prod_i S_i^{L_i/d}
=\prod_i S_i^{(Q/(Ad)) A/p_i}.
```

Here $`Q/(Ad)`$ is integral, since the chosen primes exceed $`d`$. The product result above applies. For each $`x`$ only finitely many systems occur, indexed by $`b_i\bmod d`$. Thus in the limit of large minimum primes the continuous product test equals, up to an error tending to zero after integration,

```math
\int_K \prod_i
 \left(\int_{K^{J_i}}\prod_{j\in J_i} f_{i,j}(y_j)
          \,d\nu^{(i)}_{x,b_i,d}(y)\right)\,d\mu_K(x).
```

The error tends to zero uniformly in the choice of admissible classes and in $`w`$ in the specified range. Otherwise select a sequence of classes, bounds and limit joinings contradicting this, and use the pointwise product assertion and bounded convergence on that sequence.

Finally $`a\bmod d`$ is uniform on the units modulo $`d`$ in the average over admissible classes, by the Chinese remainder theorem. Also $`b_i\equiv p_i^{-1}a\bmod d`$. The resulting expression is identical for the two arrays as soon as their respective primes agree modulo $`d`$. This gives a limiting upper bound of $`2\epsilon`$ for the difference. Let $`\epsilon`$ decrease to zero. This proves the comparison.
