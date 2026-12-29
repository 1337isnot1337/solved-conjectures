# Which physical signals an affine scattering port can observe

For an odd prime $`p`$, let $`D`$ be the column transition matrix of $`v\mapsto x v+B-B'`$ on $`\mathbb F_p`$, with independent fair bits. A physical aperture $`A`$ measures the coordinates in $`A`$ of $`f,Df,\ldots,D^{T-1}f`$ for an unknown initial signal $`f`$. For the genuine multiplier $`x=2^{-1}\bmod p`$, one point can miss almost every dimension for arbitrarily long observations, including three-site signals. An interval occupying a fixed fraction of the field recovers all but a power-saving number of dimensions by time $`\lfloor\log_2p\rfloor`$. Both conclusions follow from the same finite propagation identity.

## One physical port

Write $`q=\mathop{\mathrm{ord}}_p(2)`$ and $`q'=q/\gcd(q,2)`$. At $`A=\{0\}`$ the rank of the observation map on all signals and its rank on zero-mean signals are respectively

```math
          \min(T,q'+1),\qquad \min(T,q').                               \tag{1}
```

Let $`U\delta_b=\delta_{b/2}`$ be the noiseless permutation. The operator $`L`$ having Fourier multiplier $`\sin^2(2\pi h/p)`$ acts by $`4Lg(v)=2g(v)-g(v-2)-g(v+2)`$. Its kernel is the constants, and it is invertible on the zero-mean space. For the characters $`e_h(v)=p^{-1/2}\exp(2\pi i hv/p)`$, the matrices $`U,D`$ send $`e_h`$ respectively to $`e_{2h}`$ and $`\cos^2(2\pi h/p)e_{2h}`$. Thus $`DL=LU/4`$ by the double-angle identity. For any initial signal $`f=Lg`$ of zero mean,

```math
   (D^tf)(v)=4^{-t-1}
   \big[2g(2^t v)-g(2^t(v-2))-g(2^t(v+2))\big].                         \tag{2}
```

At zero each of the first $`q'`$ rows uses a new unordered pair $`\{2^{t+1},-2^{t+1}\}`$. These rows are independent as functionals of $`g`$ even modulo constants. The subsequent rows repeat up to the scalar $`4^{-q'}`$. A constant initial signal has constant observation, so at time $`q'`$ its column separates from the first $`q'`$ directions. This proves (1). In particular the unobservable subspace of even, zero-mean signals has dimension $`(p-1)/2-q'`$. All odd signals are unobservable.

For any $`A`$, set $`H=\langle2\rangle`$. Each $`L\delta_b`$ has support $`\{b-2,b,b+2\}`$ and evolves exactly as $`4^{-t}L\delta_{2^{-t}b}`$. If $`bH`$ misses $`A+\{-2,0,2\}`$, this signal has zero response for all time. The vectors for $`b`$ in any proper subset of the field are independent because $`\ker L`$ is the constant line. Thus there are at least $`p-3|A|q-1`$ independent three-site signals invisible to $`A`$ whenever this bound is positive. For a finite check, $`p=73`$ has $`q=q'=9>\sqrt{73}`$, giving rank ten at zero, even zero-mean nullity $`27`$, and the invisible vector $`2\delta_3-\delta_1-\delta_5`$. Indeed $`3\notin\pm\langle2\rangle`$ here.

For every fixed integer $`J\ge2`$, a positive proportion of primes in every sufficiently large dyad split completely in $`\mathbb Q(\zeta_J,2^{1/J})`$ by Chebotarev. For these primes $`q\le(p-1)/J`$. The additional condition $`q>\sqrt p`$ removes a relative density zero set: in $`(X,2X]`$ orders below $`Z=\sqrt X/(\ln X)^2`$ are removed by the prime divisors of $`\prod_{j\le Z}(2^j-1)`$, and divisors of $`p-1`$ between $`Z`$ and $`\sqrt{2X}`$ are excluded by Ford's interval estimate. Taking $`J`$ successively larger gives a high-order sequence where a fixed number of physical ports miss $`(1-o(1))p`$ independent three-site signals. The binary endpoint support on this sequence is the entire field already at $`\lceil\log_2p\rceil`$: reversal and a nonzero scalar identify the endpoints at $`2^{-1}`$ with residues of the consecutive integers represented in binary. [Ford, Theorems 1(v) and 6](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf#page=12) · [The dyadic order calculation](isospectral-binary-affine-walks-with-different-logarithmic-growth.md)

## A macroscopic aperture at logarithmic time

Let $`A`$ now be any cyclic interval of consecutive residues and $`B_T=\mathbb F_p\setminus\bigcup_{t=0}^{T-1}2^t A`$. Write $`d_T(A)`$ for the nullity of its $`T`$ observations on zero-mean signals. Then

```math
       |B_T|-4T-1\le d_T(A)\le |B_T|+4T.                              \tag{3}
```

Indeed, at time $`t`$ equation (2) imposes the vanishing second difference of $`j\mapsto g(2^t j)`$ with step two on $`A`$. Lift $`A`$ to one ordinary interval of integers. On each parity subsequence the values in its interior are affine functions of the index, so at most four parameters specify $`g`$ on $`2^t A`$. Over the union this costs at most $`4T`$ parameters, and there are $`|B_T|`$ remaining coordinates. For the lower bound thicken the interval by $`\{-2,0,2\}`$ at each time, gaining at most $`4T`$ additional residues in the union. All remaining $`L\delta_b`$ satisfy the zero observations, with at most one linear relation.

Fix $`0<\delta\le1`$, $`|A|\ge\delta p`$ and $`T=\lfloor\log_2p\rfloor`$. For large $`p`$, one can choose a nonwrapping dyadic interval of length $`2^{-s}`$ for $`s=\lceil\log_2(8/\delta)\rceil`$ all of whose grid points belong to $`A`$, by taking the longer nonwrapping piece. Multiplying the elements of $`B_T`$ by $`2^{-(T-1)}`$ identifies their count with the number of $`h`$ whose $`h/p`$ avoids this aperture under the first $`T`$ binary shifts, with the aperture interpreted on the grid. In particular each of the $`b=\lfloor T/s\rfloor`$ disjoint blocks of $`s`$ digits avoids one specified word. The $`(2^s-1)^b`$ allowed dyadic cylinders each contain at most $`p2^{-bs}+1`$ grid points. Therefore

```math
       d_T(A)\ll_\delta p^{1-c_\delta}+T,\qquad
       c_\delta=-\frac{\ln(1-2^{-s})}{s\ln2}>0.                         \tag{4}
```

For $`A=\{v:0\le [v]_p/p<1/4\}`$, with $`[v]_p\in\{0,\ldots,p-1\}`$, the sharp order at this same $`T`$ is $`d_T(A)\asymp p^{\log_2\varphi}`$, where $`\varphi=(1+\sqrt5)/2`$. Avoidance means that the first $`T+1`$ digits have no consecutive zeros. There are $`O(\varphi^T)`$ permissible length-$`T`$ prefixes, and $`\asymp\varphi^T`$ of them end in one, allowing either following digit. These counts follow from the Fibonacci recursion. Each length-$`T`$ cylinder contains one or two grid points, so $`|B_T|\asymp\varphi^T`$. Use the terminating expansion at zero. The $`O(T)`$ loss in (3) is negligible.

## Stability of physical observations

Use counting $`\ell^2`$ norms on signals and on observation histories. For the single zero port write $`h_t(f)=(D^tf)(0)`$. If $`0\le t\le s\lt T\le\lfloor\log_2p\rfloor`$, the exact inner product of the two observation rows is

```math
      \langle h_t,h_s\rangle=\frac1B-\frac{A^2-1}{3AB^2},
      \qquad A=2^t,\quad B=2^s.                                          \tag{5}
```

Indeed the row of width $`A`$, at input site $`v=2k`$, is the periodized triangular law $`(A-|k|)_+/A^2`$. Multiplying the endpoint equation by $`2^{t-1}`$ leaves two ordinary binary expansions of length $`t`$ and the input $`k`$. The tent has no overlapping copies since $`B\le p/2`$. If $`k`$ has the first triangular law, its mean absolute value is $`(A^2-1)/(3A)`$ by summation. Averaging the second row proves (5).

The descending singular values of the first $`T`$ rows are $`\sigma_{j+1}\asymp2^{-j/2}`$ for $`0\le j\lt T`$, with absolute constants on both the full and the zero-mean space. In fact multiplying each row by $`2^{t/2}`$ gives a Gram matrix with Toeplitz entries $`\rho^{|t-s|}-\rho^{3|t-s|}/3`$, $`\rho=2^{-1/2}`$, plus the positive matrix with entries $`\min(1/A,1/B)/(3\sqrt{AB})`$ and trace at most $`4/9`$. Positivity follows from the Gram kernel $`\min(u,v)=\int\mathbf1_{[0,u]}\mathbf1_{[0,v]}`$. With $`P_b(\theta)=(1-b^2)/|1-be^{i\theta}|^2`$, the Toeplitz quadratic form is integration against $`P_\rho-P_{\rho^3}/3`$ of the coefficient polynomial's squared modulus, in normalized angular measure. This weight is bounded above and below by positive constants: the ratio $`P_\rho/P_{\rho^3}`$ is minimized at $`\pi`$ and exceeds $`1/3`$ there. Undoing the row scaling proves the claim on the full space. Centering the rows retains a fixed fraction of every row combination's squared norm. To see this, the constant unit vector has distance bounded below from the row span. For $`M=2^{T-1}\le p/4`$ the span is supported on at most half the grid. Otherwise on $`M/2\le k\le M`$ every combination is proportional to $`M-k`$. The best multiple of this ramp has squared distance from the constant one sequence at least an absolute constant times $`M`$, by summing the first two powers of the index. This gives a positive angle since $`M>p/4`$ (and the bounded small primes satisfy the same conclusion by (1)).

At the zero port $`h_t(\delta_0)=2^{-t}`$ in this range. Hence the first-arrival rows below are $`h_0`$ and $`h_t-h_{t-1}/2`$ for $`t\ge1`$. This triangular filter and its inverse have uniformly bounded operator norms, so the same singular-value bounds hold for first arrivals.

For a nonempty interval $`A`$ let $`\mathcal O_{T,A}`$ be the full history map, restricted to zero-mean initial signals. The bounds in (3) also hold for the **number of singular values below $`c|A|^{-2}4^{-T}`$**, counting zeros on the input space, for an absolute $`c>0`$. On each parity chain in $`A`$, subtract the affine sequence matching its first two entries, using the whole chain for lengths one or two. Discrete double summation bounds the $`\ell^2`$ error by $`|A|^2`$ times the $`\ell^2`$ norm of its interior second differences, since the summation kernel has $`\ell^1`$ norm at most $`|A|^2`$. Assign each site of $`\bigcup_{t<T}2^t A`$ to its first observing time. The functions unrestricted on $`B_T`$ and given by two affine functions in the original interval coordinate on the sites assigned to each time form a space $`V`$ of dimension at most $`|B_T|+4T`$. Equation (2), the preceding approximation and $`\|L\|\le1`$ give

```math
 \mathop{\mathrm{dist}}(Lg,LV)\le\mathop{\mathrm{dist}}(g,V)
                  \le |A|^2 4^T\|\mathcal O_{T,A}Lg\|_2 .               \tag{6}
```

Apply minimax on the orthogonal complement of $`LV`$. The exact invisible signals in (3) supply the other inequality. In particular (4) and the matching quarter-aperture order hold for the count below $`cp^{-4}`$ at the same logarithmic time.

## The relation to scattering and the fractal uncertainty principle

First-arrival data at the aperture have the same kernel as these unrestricted observations. With $`P_A`$ the aperture projection and $`Q_A=I-P_A`$, the first-arrival signal at time $`t`$ is $`k_t=P_A(DQ_A)^t f`$. Splitting by the first observed time gives $`P_A D^t f=\sum_{j=0}^t P_A D^{t-j} k_j`$, a triangular transformation with identity diagonal on the aperture. Thus (1) measures a physical detector's ability to recover arbitrary initial data. By contrast the scalar return response to a known impulse $`\delta_0`$ measures the binary collision probability of that impulse. The large kernel in (1) is compatible with exact recovery of that scalar. The triangular transformation has norm at most $`T`$ on histories since each propagation block is a contraction. Thus (6) gives the same weak-channel count for first arrivals at the smaller threshold $`c|A|^{-2}4^{-T}/T`$, with the same exact kernel. The Julia scattering matrix with all noise ports also observes additional channels. [Scalar binary collisions at physical angles](reading-binary-collisions-at-finitely-many-physical-scattering-angles.md)

Dyatlov and Jin obtain resonance gaps for open quantum baker maps from Fourier restriction to multiscale arithmetic Cantor trapped sets. Dyatlov and Jézéquel obtain mass bounds for eigenfunctions of fixed quantum cat maps on open sets in phase space, assuming a unique simple eigenvalue of greatest modulus and rational irreducibility of the characteristic polynomial. Here the physical evolution is a noisy permutation on residues and a point occupies $`1/p`$ of space. The exact intertwining (2) supplies the comparison for this model. The interval estimate (6) bounds the number of weak measurement directions at an explicit finite resolution. [Dyatlov and Jin, *Resonances for open quantum maps and a fractal uncertainty principle*](https://arxiv.org/abs/1608.02238) · [Dyatlov and Jézéquel, *Semiclassical measures for higher dimensional quantum cat maps*](https://arxiv.org/abs/2108.10463)
