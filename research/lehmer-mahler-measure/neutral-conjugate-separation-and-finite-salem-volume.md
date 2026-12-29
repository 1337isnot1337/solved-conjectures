# Neutral conjugate separation gives a finite volume test

Let $`\beta`$ be Salem with degree $`d`$ and $`0\lt H=\ln\beta\le(\ln2)/3`$. Write $`D=|\mathrm{disc}(P)|`$ for its polynomial discriminant, $`u=d-2`$, and $`z_1,\ldots,z_u`$ for **all** of its unit-circle conjugates, including both members of every inverse pair. Use the integral power-basis coordinates of $`O=\mathbb Z[\beta]`$. At width $`m`$ write $`A_m`$ for the integer matrix with columns $`1,\beta,\ldots,\beta^{m-1}`$ in these coordinates, $`F_m`$ for their matrix of values at all $`d`$ conjugates, and $`K_m=|O\cap B_m|`$ for the number of lattice points in the binary zonotope. Here $`S_m(\beta)`$ is the set of sums of subsets of the $`m`$ columns and $`B_m`$ is its convex hull. See the [finite-width discriminant criterion](a-degree-uniform-count-for-binary-sums-at-every-width-of-a-small-salem-number.md#two-finite-width-estimates-that-would-force-a-salem-gap). Put

```math
 r=\min\{1,\ d\min_{i\ne j}|z_i-z_j|\},\qquad
 m=\lceil C_0 d/r\rceil .
```

For an absolute choice of $`C_0`$ and absolute implied constants we have

```math
 \ln\det(F_m F_m^*)\ge u\ln m-O\bigl(d(1+\ln(1/r))\bigr),\qquad
 \frac1d\ln\frac{K_m}{|S_m(\beta)|}
       \ge \tfrac12\ln\frac{d}{D^{1/d}}-\frac{C}{r}.                   \tag{A}
```

In particular spacing at least $`c/d`$ for fixed $`c>0`$ gives a width $`m=O_c(d)`$ with $`\ln\det(F_m F_m^*)\ge d\ln d-O_c(d)`$.

## A lower bound for the neutral Fourier matrix

Let $`N=m-2`$, $`J=\lfloor N/2\rfloor`$ and form $`E=(z_i^j)_{1\le i\le u,\,0\le j\lt N}`$. Weight its columns by the nonnegative triangular weights $`1-|j-(J-1)|/J`$ for $`0\le j\le 2J-2`$ and zero elsewhere when forming the Gram matrix. The weighted Gram is bounded above by $`EE^*`$ in the positive semidefinite order. Its diagonal is $`J`$. The absolute value of entry $`i,l`$ off the diagonal is at most $`4/(J|z_i-z_l|^2)`$ by the finite geometric-sum formula for the Fejér kernel. Measured from any chosen root, the $`h`$th point on either circular half-arc has angular distance at least $`hr/d`$. Its chord distance is at least $`2hr/(\pi d)`$. Thus each off-diagonal row sum is at most $`C_1d^2/(Jr^2)`$. Taking $`C_0`$ large makes this less than $`J/2`$. The minimum eigenvalue of $`EE^*`$ is at least $`J/2\gg m`$.

## Adjoining the real places without a spacing loss

Let $`Q(T)=(T-\beta)(T-\beta^{-1})`$. The coefficient matrix $`C_m`$ of the polynomials $`1,T,Q,TQ,\ldots,T^{m-3}Q`$ in the monomial basis through degree $`m-1`$ has operator norm bounded by an absolute constant. This follows by splitting off the first two columns and applying the triangle inequality to the three shifts in multiplication by $`Q`$. In $`F_m C_m`$ the last $`m-2`$ columns vanish on the two real rows. On the remaining rows they equal $`\mathrm{diag}(Q(z_i)) E`$. By Cauchy–Binet retain the minors containing both first columns, then use $`F_m C_m C_m^* F_m^*\le\|C_m\|^2 F_m F_m^*`$. We obtain

```math
 \|C_m\|^{2d}\det(F_m F_m^*)\ge
  (\beta-\beta^{-1})^2 \prod_{i=1}^u |Q(z_i)|^2\det(EE^*).
```

For $`|z|=1`$ one has $`|Q(z)|=|1-z|^2+(\beta-1)^2/\beta`$. Write the arguments in the upper half-circle in increasing order as $`\theta_h`$, $`1\le h\le u/2`$. The distance from the first root to its inverse is at least $`r/d`$, so $`\theta_1\ge r/(2d)`$. Consecutive arguments differ by at least $`r/d`$. It follows that $`|1-e^{i\theta_h}|\ge2\theta_h/\pi\ge hr/(\pi d)`$. Multiply this estimate over the upper half-circle and its inverses. Since $`u/2\ge d/4`$, Stirling's bound gives $`\sum_i\ln|Q(z_i)|\ge-O(d(1+\ln(1/r)))`$. Finally $`\beta-\beta^{-1}\ge2H`$ and Dobrowolski's theorem gives $`\ln(2/H)=O(\ln(2d))`$. These bounds give the first inequality of (A).

## Lattice points and the measure

The integral parallelepiped of any nonsingular $`d`$-column minor of $`A_m`$ lies in $`B_m`$ and contains at least its absolute determinant many lattice points, by taking one representative of every coset of its column lattice. Since $`F_m=F_d A_m`$ and $`|\det F_d|^2=D`$, the largest minor gives

```math
 K_m\ge\sqrt{\frac{\det(F_m F_m^*)}{D\binom md}} .
```

Use $`|S_m(\beta)|\le2^m`$, $`m\asymp d/r`$ and $`\ln\binom md\le m\ln2`$. The first part of (A) implies the second, since $`u\ln m\ge(d-2)\ln d`$ and $`1+\ln(1/r)\ll1/r`$.

Under the fixed separation $`r\ge c>0`$ let $`L=d^{-1}\ln(K_m/|S_m(\beta)|)`$. Then $`\ln(d/D^{1/d})\le2L+O_c(1)`$. Matveev's Theorem 1, with $`\varepsilon=1`$, bounds $`H`$ below by $`(\ln\ln\delta/\ln\delta)^3`$ for $`\delta=\max(\delta_0,d/D^{1/d})`$. One can take $`\delta_0`$ sufficiently large that the right side is positive and decreasing. Its hypothesis that all prime powers preserve the degree holds for Salem numbers because a pair of conjugates with the same power would give two conjugates of modulus $`\beta`$ after an automorphism of the splitting field. Consequently $`H\gg_c(\ln(2+L)/(1+L))^3`$. In particular, on a sequence with $`H\to0`$ and fixed $`c`$, the represented fraction at these linear widths is at most $`\exp[-c' d H^{-1/3}\ln(1/H)]`$ for some $`c'>0`$ depending on the separation. This conclusion is conditional on the angular separation, with no assumption about binary occupancy. [Matveev, Theorem 1](https://doi.org/10.4213/mzm1729).
