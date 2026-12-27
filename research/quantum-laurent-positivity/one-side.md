# Uniformity in one vertex count

Consider the [two-alphabet formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/shuffle.md) at parameter $`v^p`$, $`p=2,3`$, for the local calculation in [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042). Write $`\{d,e\}=\{2,3\}`$. The alphabet $`[d]_v`$ has multiplicity $`a=dL`$ and $`[e]_v`$ has multiplicity $`b=eM`$. Let $`k`$ be the positive number of arrows per pair. Take either order and either input type on each side. For the output alphabet $`W`$ put $`R=v^2-1+v^{-2}`$.

**Theorem.** For each fixed $`M`$, with $`d,e`$ fixed, there are only finitely many pairs $`(k,L)`$ of positive integers for which $`RW`$ can have a negative coefficient.

This uses the graded character, duality and numerical hard Lefschetz inputs of the [hook-length proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hooks.md). In contrast to the [marked vertex result](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/regular.md) it uses the geometric comparison. No effective bound for the finite exceptions is asserted here.

## Reduction and the residual count

Only the two sign twists need to be considered, and $`M=1`$ or $`L=1`$ is already covered, by the [earlier results](https://github.com/1337isnot1337/solved-conjectures/tree/fe66997a3361a7699f69486584bbbf46971f19bc/research/quantum-laurent-positivity). By the [reflection](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hook-extension.md), $`L`$ can be replaced by $`kb-L`$, with zero output for a nonpositive replacement. Thus for each fixed $`k`$ only finitely many $`L`$ matter, and we may take
```math
 2L\le kb .
```
If the conclusion fails there is a sequence of failures with $`k\to\infty`$. By the result for fixed counts, after reflection we have $`L\to\infty`$ as well.

Use $`D=kab-a-b+1`$ and
```math
 \delta=d\binom L2+e\binom M2,\qquad r=\delta+t.
```
By symmetry and the Schur-value calculation only the central exponents $`p(2r-D)`$ with $`0\le t\le D/2-\delta`$ need to be checked. At each such exponent the two current images in (2) of the hook-length proof are paid for by the length-two adjoint in degree $`r`$ and the length-three adjoint in degree $`r-1`$, always taking the rectangle on the other side. The remaining deficit is at most
```math
 U_t=[z^t]\frac{1-z}{(z)_L(z)_M},
 \qquad (z)_j=\prod_{i=1}^j(1-z^i).
```

We may suppose $`t\to\infty`$. Indeed the free range $`C`$ in that proof tends to infinity. For clarity, at selected sizes $`u,w`$ on the two sides satisfying $`u/a+w/b\ge1`$, the loss of Vandermonde degree on the $`d`$ side is at most
```math
 Lu-u^2/d+1/2\le Luw/b+1/2\le kuw/2+1/2 .
```
The first inequality on the loss follows by writing the block lengths as $`L+\epsilon_i`$, where $`\epsilon`$ is zero or has one $`1`$ and one $`-1`$, and completing the square in $`\sum_i(c_i-\epsilon_i/2)^2`$. The loss on the other side is bounded by a constant depending only on $`M,e`$. Hence $`C\ge k/2-O_M(1)`$. The hook-length proof covers the whole interval through $`C`$.

## A supply of contributions in one degree

On the fixed side of size $`b`$ choose the twisted Specht partition
```math
 \rho=(M+2,M-2) \quad(e=2),\qquad
 \rho=(M+1,M,M-1) \quad(e=3),
```
omitting a zero part. Its Schur value times $`R`$ is nonnegative with central coefficient at least one. This follows from the values $`[5]_v`$ and $`[5]_v+[3]_v`$ before multiplication. Neither uses the already allocated central contribution at degree $`r`$ because the length-two shape is not the adjoint.

Take this multiplicity on the fixed side and on the varying side count the full weight $`(L,\ldots,L)`$ after tensoring the sign-twisted representation with $`(\mathbb C^d)^{\otimes a}`$ and taking source permutation invariants. Call the resulting dimension $`J_r`$. This weight specializes to the scalar one on $`[d]_v`$. Its full dimension is therefore a lower bound for available contributions to the central coefficient in degree $`r`$. It suffices that $`J_r\ge U_t`$. Since these are nonnegative linear combinations of multiplicities, $`J_r`$ is nondecreasing up to the middle.

Use the polynomial quotient from the cyclic argument with sink mean zero. Write $`x_i`$ for the $`a`$ source variables, $`y_j`$ for the $`b`$ sink variables. Let
```math
 s=\sum_i\binom{\rho_i}{2}=e\binom M2+c,
 \qquad c=4\ (e=2),\quad c=1\ (e=3).
```
The polynomial ring in the sink variables with mean zero contains the untwisted Specht module of shape $`\rho^T`$ in degree $`s`$, by the hook formula.

Take source monomials with exponents $`m_i`$ satisfying the following restriction for $`1\le w\le b`$:
```math
 \#\{i:m_i\ge kw-s\}\ \lt\ a(1-w/b)\quad (w\lt b),
 \qquad m_i\lt kb-s\quad\text{for all }i .                 \tag{1}
```
Their products with the full degree-$`s`$ piece on the sink side inject linearly into the quotient. Indeed in any term of a cut generator times a polynomial, of total sink degree $`s`$, each of the $`u`$ selected sources must have exponent at least $`kw-s`$ when the opposite sink set has size $`w`$. This contradicts (1) since $`u\ge a(1-w/b)`$, and $`u\ge1`$. The same applies term by term to balanced relations. Eliminating one sink variable by the mean does not change the total sink degree. Hence the injection is equivariant for the two permutation groups.

After taking the indicated weight, alternation within each of $`d`$ blocks of length $`L`$ gives one basis vector for each ordered $`d`$-tuple of subsets of $`L`$ distinct nonnegative exponents, one subset in each block, subject to (1) on their union with repetitions. This follows by alternating the monomials, whose orbits within the blocks are disjoint. Relative to $`\delta`$, the degree is $`c`$ plus the sum over blocks of their excesses, where the excess is the sum of the subset minus $`\binom L2`$.

## Counting subsets

Put $`\epsilon=1/100`$ and $`T=(1-\epsilon)t`$. For large $`t`$ let
```math
 m=\min\{L,\lfloor\sqrt{2T/d}\rfloor\},\qquad
 h=\lfloor 2T/(dm)\rfloor .
```
In each block include the first $`L-m`$ nonnegative integers, then choose $`m`$ places in the next $`m+h`$. Every subset is in $`[0,L+h)`$. Reflection of the last interval changes excess $`j`$ to $`mh-j`$. Thus at least half the $`\binom{m+h}{m}`$ choices have excess at most $`mh/2`$.

Uniformly along the proposed sequence, $`L+h\le(1-\epsilon/5)kb`$ for all large parameters. In fact
```math
 t\le (d/2)L(kb-L)+O_M(1),
```
so if $`m=L`$ the assertion follows from $`2L\le kb`$. If $`m\lt L`$ then $`h\le m+2`$, and using $`m\le\sqrt{(1-\epsilon)L(kb-L)+O_M(1)}`$ gives the same conclusion since $`L\le kb/2`$ and $`\sqrt{1-\epsilon}\le1-\epsilon/2`$ gives a saving of at least $`\epsilon kb/4`$. Only a fixed positive saving is needed below.

With probability $`1-o(1)`$ a random choice in one block has more than $`wL/b`$ exponents below $`kw-s`$ for every $`1\le w\lt b`$. To check this, start with a uniformly random $`L`$-subset of the interval of length $`L+h`$. Its expected count in the indicated prefix is at least $`wL/b+\Omega_M(L)`$, by the fixed saving just proved, with the prefix capped at the full interval. Its variance is at most $`L`$ by sampling without replacement. This suffices by Chebyshev since $`b`$ is fixed. Forcing the first $`L-m`$ positions only increases prefix counts. One may insert missing forced positions by deleting uniformly random selected positions outside the forced set, leaving a uniform choice by symmetry.

Consequently in each block at least one third of all choices have both the prefix property and excess at most $`mh/2`$. Combining any such choices satisfies (1), and $`c+dmh/2\le t`$ for large $`t`$. These independent vectors are in at most $`t+1`$ degrees through $`r`$, so monotonicity gives
```math
 J_r\ge\frac{\binom{m+h}{m}^d}{3^d(t+1)}.                   \tag{2}
```

## Comparison with the deficit

The residual bound is at most $`(t+1)^M`$ times the number of partitions of size at most $`t`$ into parts of size at most $`L`$. Even without the size bound on each part the latter count is at most $`\exp(\pi\sqrt{2t/3})`$. Indeed use $`z=\exp(-x)`$ in the generating product, bound its logarithm by
```math
 \sum_{j\ge1}\frac{1}{j(e^{jx}-1)}\le\frac{\pi^2}{6x},
```
then minimize $`xt+\pi^2/(6x)`$.

For $`m\lt L`$, we have $`h\ge m`$ and $`\binom{2m}{m}\ge 4^m/(2m+1)`$. The logarithm of (2) is at least
```math
 2\log(2)\sqrt{2d(1-\epsilon)t}-O_M(\log(t+1)).
```
The leading constant exceeds $`\pi\sqrt{2/3}`$ even at $`d=2`$. This proves the required comparison here.

For $`m=L`$ put $`x=t/L^2`$, so $`x\ge d/(2(1-\epsilon))`$. The box estimate for parts of size at most $`L`$ bounds their count by $`(t+L(L+1)/2)^L/(L!)^2`$. Thus
```math
 \log U_t\le L\big(2+\log(x+1/2+1/(2L))\big)+O_M(\log(t+1)).
```
By Stirling's bounds the logarithm of (2) is at least
```math
 dL F(2(1-\epsilon)x/d)-O_M(\log(t+1)),\qquad
 F(y)=(1+y)\log(1+y)-y\log y .
```
Rounding $`h`$ down costs a bounded amount since $`h/L`$ stays bounded away from zero. By concavity and $`F(0)=0`$, the leading term is at least $`2L F((1-\epsilon)x)`$.

For $`x\ge1`$ the difference
```math
 2F(0.99 x)-2-\log(x+1/2)
```
is positive at one and increases by at least a positive constant times $`\log x`$ from there. To see this, multiply its derivative by $`x`$ and use $`\log(1+1/y)\ge 1/(1+y)`$. This gives a lower bound $`1.98x/(1+0.99x)-x/(x+1/2)`$, uniformly positive for $`x\ge1`$. The leading gap is thus at least a positive multiple of $`L(1+\log x)`$, which dominates $`\log(t+1)=O(\log L+\log x)`$ as $`L\to\infty`$. This proves $`J_r\ge U_t`$ in the last case and contradicts the proposed sequence of failures.

The theorem does not control both vertex counts tending to infinity together. The fixed-side hypotheses are used in the sink degree, the prefix count, and the residual partition estimate.
