# A lower bound for the dimension of aligned blocks

This is a partial result on [Erdős 177](README.md). The [earlier argument](ORTHOGONALITY.md) treats a fixed automatic sequence. Here the rule generating new blocks may change at every scale.

Let $`x=(x_n)_{n\ge0}`$ be a signing satisfying

```math
 \left|\sum_{j=0}^{m-1} x_{a+jd}\right|\le C\sqrt d
 \qquad (a\ge0,\quad m,d\ge1).
 \tag{1}
```

For a bounded sequence $`y`$, let $`r_M(y)`$ be the least dimension, over all offsets $`h\ge0`$, of the complex span of

```math
 (y_{h+jM},\ldots,y_{h+(j+1)M-1}),\qquad j=0,1,\ldots .
```

For real words the real dimension gives the same number. Fix a finite nonempty set $`S`$ of primes and let $`\mathcal D`$ consist of the positive integers with no prime factors outside $`S`$.

**Theorem.** For some $`c=c(x,S)>0`$,

```math
 r_M(x)\ge c\sqrt M\qquad(M\in\mathcal D).
 \tag{2}
```

More generally let $`y`$ be a bounded complex sequence with $`\liminf_{M\to\infty,\ M\in\mathcal D} r_M(y)/\sqrt M=0`$. Then

```math
 \lim_{N\to\infty}\ \sup_{a,h\ge0}
 \left|\frac1N\sum_{j=0}^{N-1}x_{a+j}\overline{y_{h+j}}\right|=0 .
 \tag{3}
```

In (3) the length-$`N`$ word from $`x`$ can even vary arbitrarily with $`N`$, subject to (1) internally with the same constant. That is, every such sequence of correlations tends to zero. Taking $`y=x`$ proves (2), since every block has positive norm. In particular, an aligned hierarchy with boundedly many block types and lengths made up of a fixed set of primes cannot work, even if it has no fixed substitution rule. This leaves open the existence of a signing with no such restriction.

The proof uses a spectral measure on the circle. Disintegrate it over multiplication by $`M`$. The main point is that a positive amount of mass can be kept by selecting just one element of each fiber, uniformly in $`M\in\mathcal D`$. This will hold even after restriction to a nonzero submeasure. Small block dimension would allow that selected mass to be covered by too few short arcs.

## A selection result for spectral measures

Write $`\|t\|`$ for distance to the nearest integer and $`\mathbb T=\mathbb R/\mathbb Z`$. For a finite positive Borel measure $`\mu`$ define

```math
 \tau_M(\mu)=\sup\{\mu(E): E\subset\mathbb T\text{ Borel and }
             t\mapsto Mt\text{ is injective on }E\}.
```

Partition into the $`M`$ half-open intervals $`I_a=[a/M,(a+1)/M)`$ with $`0\le a\lt M`$. On pushing each part forward by multiplication by $`M`$, take its density relative to the full pushforward. The largest of the $`M`$ densities, integrated against that pushforward, gives $`\tau_M`$ by choosing a maximizing branch with ties broken by the first index. Also $`\tau_L\le\tau_M`$ when $`M\mid L`$.

**Lemma.** Every nonzero finite positive measure with

```math
 \int_{\mathbb T}\frac{d\mu(t)}{\|qt\|^2}\le Kq\qquad(q\ge1)
 \tag{4}
```

for some finite $`K`$ has $`\inf_{M\in\mathcal D}\tau_M(\mu)>0`$.

Normalize to a probability, changing $`K`$. Set $`b=\prod_{p\in S}p`$. If the conclusion fails then $`\tau_{b^j}(\mu)\to0`$, since every integer in $`\mathcal D`$ divides a power of $`b`$.

### Geodesic averages

Use the notation of the [spectral obstruction](ORTHOGONALITY.md). Put

```math
 H=\mathrm{SL}_2(\mathbb R),\qquad Y=\mathrm{SL}_2(\mathbb Z)\backslash H,\qquad
 u(t)=\begin{pmatrix}1&0\\ t&1\end{pmatrix},\quad
 a_s=\begin{pmatrix}e^s&0\\0&e^{-s}\end{pmatrix}.
```

Write $`\mu_s`$ for the image of $`\mu`$ under $`t\mapsto [u(t)a_s]`$. We recall two consequences of (4).

* Every interval of length $`0\lt r\lt1`$ has mass $`O_K(\sqrt r)`$. For a point $`t`$ in it, pigeonholing multiples gives $`1\le q\le 2/\sqrt r`$ with $`\|qt\|\le\sqrt r`$. Throughout the interval the corresponding distance is at most $`3\sqrt r`$. Apply (4).
* If $`\ell`$ is the shortest nonzero vector length of a row lattice and $`U_\epsilon=\{\ell\lt\epsilon\}`$, then
  $`\mu_s(U_\epsilon)\le K\epsilon^4`$ for $`s\ge0`$ and $`0\lt\epsilon\lt1`$. Indeed a short vector requires $`1\le q\lt\epsilon e^s`$ and $`\|qt\|\lt\epsilon e^{-s}`$. Sum (4) over these denominators.

By Mahler compactness the probabilities

```math
 \nu_N=\frac1N\int_0^N\mu_s\,ds
```

are tight. Take a weak limit $`\nu`$ along positive integers tending to infinity. It is invariant under the full real diagonal flow and satisfies $`\nu(U_\epsilon)\le K\epsilon^4`$ by openness. In particular $`\nu`$ cannot dominate a positive multiple of Haar probability on $`Y`$. Haar probability of $`U_\epsilon`$ is bounded below by an absolute constant times $`\epsilon^2`$, as seen by taking one primitive row of length below $`\epsilon`$, fixing its sign and taking the shear parameter of the other row modulo one. The [short-vector computation](ORTHOGONALITY.md) gives the details.

### Returns at the finite places

View $`Y`$ as

```math
 \Gamma\backslash(H\times L)/K_f,\qquad
 L=\prod_{p\in S}\mathrm{SL}_2(\mathbb Q_p),\qquad
 K_f=\prod_{p\in S}\mathrm{SL}_2(\mathbb Z_p),\qquad
 \Gamma=\mathrm{SL}_2(\mathbb Z[1/b])
```

with diagonal embedding of $`\Gamma`$. This identification sends $`[g]`$ to $`[(g,1)]`$. Indeed the projection of $`\Gamma`$ to $`L`$ is dense by the Chinese remainder theorem and elementary matrices. Once the finite components are integral, further changes between integral representatives use $`\mathrm{SL}_2(\mathbb Z)`$. This also gives the quotient topology since $`K_f`$ is open. The diagonal subgroup $`\Gamma`$ is discrete and meets $`L`$ trivially.

We verify recurrence along $`L/K_f`$ in the sense of [Lindenstrauss, Definition 2.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n1-p03.pdf#page=9). Use an increasing compact exhaustion $`B_m`$ of $`L`$ by the conditions that every matrix entry has $`p`$-adic modulus at most $`p^m`$ at every $`p\in S`$. The sets are bi-invariant under $`K_f`$. From $`[(g,1)]`$ the points on its leaf are $`[(g,l)]`$, with distinct parameters in $`L/K_f`$. Changing the integral representative only multiplies the parameter on the left by an element of $`K_f`$. Thus boundedness of the return parameters is unambiguous.

If recurrence fails, some positive-measure set has a positive-measure subset of points with no return to that set outside some $`B_m`$. The leaf relation is countable, with measurable local parametrizations since $`K_f`$ is open. By inner regularity we can choose a compact positive-measure set $`F`$ with no two members related by a parameter outside $`B_m`$.

Fix $`j>m`$. There is an open neighborhood $`V_j`$ of $`F`$ having no pair related by a parameter in $`B_j\setminus B_m`$. This last parameter set is compact. Its relation is closed, as one sees by taking locally convergent lifts of the first point in $`H`$ and a convergent subsequence of the parameters. Now use compactness of $`F\times F`$.

If $`r`$ is rational with denominator dividing $`b^j`$, then $`[u(t+r)a_s]`$ is related to $`[u(t)a_s]`$ by the parameter with components $`u(-r)`$ in $`L`$. This follows by left multiplication by the diagonal copy of $`u(-r)`$. This parameter belongs to $`B_j`$, and belongs to $`B_m`$ exactly when the reduced denominator divides $`b^m`$. Consequently in the preimage of $`V_j`$ at any time $`s`$, each fiber of multiplication by $`b^j`$ contains at most $`b^m`$ points. They must all differ from one of them by multiples of $`1/b^m`$. The branch description of $`\tau`$ gives

```math
 \mu_s(V_j)\le b^m\tau_{b^j}(\mu).
```

Average and use openness to get the same estimate for $`\nu(V_j)`$. The right side tends to zero. This contradicts $`\nu(F)>0`$ and proves recurrence.

### Positive entropy of the limit

We include the entropy argument because escape into the cusp or loss of entropy there could invalidate the use of rigidity. Put $`T(y)=ya_1`$, with natural logarithms for entropy. We show $`h_\nu(T)\ge1`$.

Choose a countable Borel partition $`\mathcal P`$ as follows. For some $`1/2\lt c_0\lt1`$ use level zero for $`\ell\ge c_0`$, and level $`j\ge1`$ for $`c_0 2^{-j}\le\ell\lt c_0 2^{1-j}`$. Choose the boundaries to be $`\nu`$-null. Split each level into at most $`C_0 2^{C_0 j}`$ cells with $`\nu`$-null boundaries, so that points in the same cell differ by a right multiplication by $`h`$ with
$`\|h-I\|\le \delta 2^{-2j}`$ in operator norm. Here $`\delta>0`$ is a sufficiently small absolute constant.

To justify these choices, each lattice at level $`j`$ has a representative $`g`$ with $`\|g\|+\|g^{-1}\|\ll 2^j`$. Use a shortest vector and a complementary vector reduced along it, using also the absolute upper bound on the shortest length in a unimodular planar lattice. Grid the resulting matrix box with mesh a sufficiently small constant times $`\delta 2^{-3j}`$. Representatives in the same grid cell differ by a right factor within $`\delta 2^{-2j}/10`$ of the identity. Around one representative per occupied cell take right neighborhoods of radii between $`\delta 2^{-2j}/8`$ and $`\delta 2^{-2j}/4`$ with null boundaries in the quotient, then make the cover disjoint in order. Such radii exist by monotonicity, or by the local embedding near each representative. Indeed a nonidentity stabilizer element is at distance at least $`c_1 2^{-2j}`$ from the identity for an absolute $`c_1>0`$, by conjugating a nonidentity integer matrix by $`g`$. This proves the asserted partition bounds.

Let $`\mathcal P^n=\bigvee_{i=0}^{n-1}T^{-i}\mathcal P`$. If two orbits have the same itinerary through $`n`$ observations, their small difference elements satisfy $`h_{i+1}=a_1^{-1}h_i a_1`$. Indeed the levels at consecutive observations differ by at most two, as the shortest length changes by a factor between $`e^{-1}`$ and $`e`$. The conjugated element is therefore within $`16e^2\delta 2^{-2j'}`$ of the identity at the next level $`j'`$. Uniqueness follows from the stabilizer bound by choosing $`\delta`$ small.

For initial points $`[u(t)a_s],[u(t')a_s]`$ with $`0\le s\le1`$ and $`0\le t,t'\lt1`$, the first difference element satisfies
$`a_s h_0 a_s^{-1}=u(-t)\gamma u(t')`$ for an integer matrix $`\gamma`$ of determinant one. The upper right entry must vanish and both diagonal entries must be one by closeness to the identity. Hence $`h_0=a_s^{-1}u(t'-t+k)a_s`$ for some integer $`k`$. The lower left entry of $`h_{n-1}`$ is $`e^{2(s+n-1)}(t'-t+k)`$. Thus the parameters of each atom lie in an arc of length $`O(e^{-2n})`$. By the interval bound,

```math
 H_{\mu_s}(\mathcal P^n)\ge n-O_K(1)\qquad (0\le s\le1).
 \tag{5}
```

The entropy of $`\mathcal P`$ is uniformly bounded under all $`\mu_s`$ for $`s\ge0`$ and under $`\nu`$. Indeed the mass at level $`j\ge1`$ is $`O_K(2^{-4j})`$, spread over at most exponentially many cells. Using the uniform distribution for the largest entropy at a fixed mass shows that the tail contributions after level $`J`$ are $`O_K((1+J)2^{-4J})`$.

Fix $`r\ge1`$. Divide the $`N`$ observations into consecutive blocks of length $`r`$, allowing an initial and a final incomplete block. Sum entropy subadditivity over the $`r`$ choices of the initial length from zero through $`r-1`$. The two ends together cost $`O_K(r^2)`$, giving

```math
 r H_{\mu_s}(\mathcal P^N)
 \le \sum_{i=0}^{N-1} H_{\mu_{s+i}}(\mathcal P^r)+O_K(r^2).
```

Integrate over $`0\le s\le1`$. By concavity the sum after integration is bounded by $`N H_{\nu_N}(\mathcal P^r)`$. Along the chosen subsequence $`H_{\nu_N}(\mathcal P^r)`$ converges to $`H_\nu(\mathcal P^r)`$. Indeed truncate the partition after level $`J`$ by merging deeper cells. Finite intersections are continuity sets by invariance of $`\nu`$. The truncation error is at most $`r`$ times the uniform tail bound by conditional entropy subadditivity. Thus (5) yields $`H_\nu(\mathcal P^r)\ge r`$ for every $`r`$, proving the entropy assertion.

### Applying rigidity

By entropy decomposition, the ergodic components for the diagonal flow with positive time-one entropy have positive total weight. Restrict $`\nu`$ to their invariant union and normalize. Recurrence passes to the restriction, since every positive-measure subset of it was already a test set for recurrence. By [Lindenstrauss, *Invariant measures and arithmetic quantum unique ergodicity*, Theorem 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n1-p03.pdf#page=2) the restriction is invariant under $`H`$. On $`Y`$ it must be Haar probability. This contradicts the fourth-power bound on $`\nu(U_\epsilon)`$. The contradiction proves the lemma.

## From blocks to spectral measures

Suppose (3) fails. Select length-$`N`$ words $`v,w`$ along a subsequence with averages of $`v_j\overline{w_j}`$ converging to a nonzero number. Here $`v`$ is any internally admissible word and $`w`$ is an interval of $`y`$. Set $`e(t)=\exp(2\pi i t)`$ and

```math
 V_N(t)=N^{-1/2}\sum_{j=0}^{N-1} v_j e(jt),
 \qquad W_N(t)=N^{-1/2}\sum_{j=0}^{N-1} w_j e(jt).
```

Take simultaneous weak limits of $`|V_N|^2dt, |W_N|^2dt,V_N\overline{W_N}\,dt`$, denoting them by $`\mu,\sigma,\xi`$. Their masses or total variations are bounded by Parseval and Cauchy–Schwarz. The limiting two by two matrix of measures is positive semidefinite, by testing on constant vectors and nonnegative continuous functions. Since $`\xi(\mathbb T)\ne0`$, there exists a nonzero positive measure $`\rho\le\mu,\sigma`$. Indeed, on every Borel set $`A`$ we have $`|\xi(A)|^2\le\mu(A)\sigma(A)`$, so $`\mu,\sigma`$ are not mutually singular. Take the smaller of their densities relative to their sum.

For each fixed $`m,d`$, Parseval and (1) give

```math
 \int\left|\sum_{i=0}^{m-1}e(idt)\right|^2\,d\mu(t)\le C^2d .
```

The incomplete windows at both ends contribute $`o(1)`$ before passage to the limit, since $`m,d`$ are fixed. Averaging in $`m`$ and using Fatou as in the [spectral test](ENTROPY.md#spectral-test) gives (4) for $`\mu`$, hence for $`\rho`$. In particular $`\rho(I_a)\le C_2/\sqrt M`$ and $`\tau_M(\rho)\ge c_2>0`$ for every $`M\in\mathcal D`$.

### The block span

Fix such an $`M`$. Choose an offset attaining $`r=r_M(y)`$, and denote the corresponding block span by $`E\subset\mathbb C^M`$. Trim $`w`$ to full aligned blocks starting at or after that offset, losing at most the offset plus $`2M`$ terms. With $`M`$ fixed this changes the squared-modulus measures by $`o(1)`$ in total variation, by Parseval and Cauchy–Schwarz. A change of origin does not affect the modulus.

For $`z\in[0,1]`$ and $`0\le a\lt M`$ put

```math
 v_a(z)=M^{-1/2}\big(e(-j(a+z)/M)\big)_{0\le j\lt M},
 \qquad b_a=\sup_{0\le z\le1}\|\Pi_E v_a(z)\|_2^2,
```

where $`\Pi_E`$ is orthogonal projection. There is an absolute bound

```math
 \sum_{a=0}^{M-1} b_a\le (1+4\pi)r .
 \tag{6}
```

Indeed at each $`z`$ the vectors are an orthonormal basis. The sum of the squared projected norms is $`r`$, and that of the projected derivatives is at most $`4\pi^2 r`$, since differentiation multiplies by a fixed diagonal operator of norm at most $`2\pi`$. Bound each supremum by its value at zero plus the integral of the absolute derivative of the squared norm. Sum by Cauchy–Schwarz.

Write $`P_M(t)=Mt\bmod1`$. We will use

```math
 (P_M)_*(\sigma|_{I_a})\le b_a(P_M)_*\sigma
 \quad\text{on }(0,1).
 \tag{7}
```

For the trimmed word take its successive blocks $`w^{(l)}`$ and put $`Z(z)=\sum_l e(lz)w^{(l)}\in E`$. At the $`M`$ points $`t=(a+z)/M`$ the squared Fourier moduli are proportional, with the same factor, to $`|\langle v_a(z), Z(z)\rangle|^2`$. Their sum uses $`\|Z(z)\|_2^2`$ and each part is bounded by $`b_a`$ times the sum. This proves (7) before taking the weak limit. Test with continuous nonnegative functions compactly supported inside $`(0,1)`$ to pass to the limit. Any mass at interval endpoints is irrelevant to $`\rho`$, which has no atoms.

Take a set on which $`P_M`$ is injective. The parts in $`I_a`$ for $`b_a\ge\delta`$ can have total $`\rho`$-mass at most $`(1+4\pi)r C_2/(\delta\sqrt M)`$ by (6). For all other indices the images of the parts are disjoint and (7) gives a total of at most $`\delta\sigma(\mathbb T)`$. Thus

```math
 c_2\le\tau_M(\rho)\le
 \frac{(1+4\pi)r C_2}{\delta\sqrt M}+\delta\sigma(\mathbb T).
```

Choosing $`\delta=c_2/(2\sigma(\mathbb T))`$ forces $`r\gg\sqrt M`$ uniformly over $`M\in\mathcal D`$. This proves (3) and completes the argument.

## Scope and checks

An example covered by (3) is a signing made from a nested sequence of constant-length substitutions, with substitution lengths at least two supported on a fixed finite set of primes and uniformly bounded alphabet sizes. At the product of the first several lengths, the aligned blocks are drawn from the images of individual letters. Even sub-square-root growth of these alphabet sizes along a subsequence suffices. No stationarity in the choice of substitutions is required. The conclusion concerns a fixed signing or test sequence. The coefficient in (2) has not been shown uniform over all signings.

The proof is written and author-checked. No independent review, Lean verification or external acceptance is claimed. The [source audit](SOURCES.md) covers the endpoint question. The additional inputs are the cited measure classification theorem and standard entropy and compactness facts. In particular, positive entropy of the limiting measure alone is insufficient for applying the classification directly. We first prove recurrence and then restrict to the positive-entropy components. The dependence on a fixed prime set enters precisely in the compact exhaustion of the finite-place group. The Fourier estimate uses full blocks for each fixed $`M`$ before sending $`N`$ to infinity.
