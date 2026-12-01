# Erdős #132: arbitrary translations of rotated triangular patches

**Erdős dot 2. Partial structural result, not a solution or reservation.** The full [Erdős–Pach conjecture](https://www.erdosproblems.com/132) asks for a positive subdiameter distance occurring at most $`N`$ times in any $`N\ge5`$ point planar set.

## Theorem

Let $`t=a+bi`$ have modulus one and suppose $`1,a,\sqrt3\,b`$ are linearly independent over $`\mathbb Q`$. Let $`X,Y`$ be finite subsets of the unit triangular lattice, each of diameter at most $`L\ge2`$. For **every** $`c\in\mathbb C`$, each value of $`\lvert c+x-ty\rvert^2`$ on $`X\times Y`$ has at most $`O_\varepsilon(L^{1+\varepsilon})`$ representations. The implicit constant does not depend on $`c`$ or $`t`$.

For two disjoint positive-density patches in an $`N`$-point set, with both diameters $`O(\sqrt N)`$ after unit-spacing normalization, this implies $`\gg_\varepsilon N^{3/2-\varepsilon}`$ distinct cross distances. A counterexample to #132 has at most $`\lfloor(N-2)/2\rfloor+1`$ distance classes: every nondiameter class uses at least $`N+1`$ unordered pairs and at least one pair realizes the diameter. Such two patches are therefore forbidden for large $`N`$. The conditions do not imply that arbitrary counterexamples contain such patches.

## Project and replace the offset coefficients

Fix a nonempty fibre and subtract one representative from each of the index sets. Then scale differences and the offset by two, so that the indices are in $`\mathbb Z[\sqrt{-3}]`$ and have size $`O(L)`$; rescaling does not change multiplicity. Denote the new offset by $`d`$. The rebased fibre has the equation
```math
 |x|^2+|y|^2-2\mathop{\mathrm{Re}}(\overline t x\overline y)
 + 2\mathop{\mathrm{Re}}(\overline d(x-ty))=0.
```
Take rational coordinate projections onto $`a,\sqrt3 b`$ in the span of the coefficients of this equation, using a rational basis extending $`1,a,\sqrt3 b`$. The first two norm terms vanish. If $`x\overline y=u+v\sqrt{-3}`$, its trace term is $`au+\sqrt3 b\,v`$, so the two projected equations combine to
```math
 x\overline y=F(x)+G(y)
```
for rational-linear maps $`F,G:\mathbb Q(\sqrt{-3})\to\mathbb Q(\sqrt{-3})`$. This works for arbitrary $`d`$, not just for offsets in the sum of the two rational lattice frames. We retain the real distance equation as well.

For the chosen fibre, the system giving the eight rational coefficients of $`F,G`$ is linear with integer coefficient entries $`O(L)`$ and integer right sides $`O(L^2)`$. Choose independent rows and a pivot minor, and set every free coefficient to zero. Cramer's rule yields another solution with a common integer denominator $`q\ne0`$ of size $`O(L^8)`$ and numerators $`O(L^9)`$. Linear consistency makes all original rows hold for these surrogate maps, even though other pairs may now also satisfy the projected equations. In rank zero use $`q=1`$.

## Slice and use divisibility

Fix the first coordinate $`m`$ of $`x=m+n\sqrt{-3}`$. As $`n`$ varies, the two equations are a square linear system for the two integer coordinates of $`y`$. Before applying the denominator $`q`$, its matrix is the difference of the matrix of $`y\mapsto x\overline y`$ and the fixed matrix of $`G`$. In the chosen basis its part from $`x\overline y`$ is
```math
 \begin{pmatrix}m&3n\\ n&-m\end{pmatrix}.
```
After clearing $`q`$, the determinant is an integer polynomial $`D(n)`$ with leading coefficient $`-3q^2`$, so it has at most two zeros. Away from these, Cramer's rule gives $`y_i=N_i(n)/D(n)`$, with both numerator degrees at most two. All coefficients have size $`L^{O(1)}`$ uniformly over the $`O(L)`$ slices.

If both rational functions are constant, then $`y`$ is fixed. The actual distance equation on this slice is the intersection of a line and a circle, so at most two values of $`n`$ contribute. Otherwise choose a nonconstant coordinate. Cancel its rational-polynomial gcd, and write the ratio as $`P(n)/Q(n)`$ with coprime integer polynomials of degree at most two and polynomially bounded coefficient height. One can obtain this height bound by using the primitive integral gcd of $`D,N_i`$, dividing in $`\mathbb Z[n]`$ by Gauss's lemma, and bounding the coefficients of each remaining factor using the root bound and its leading coefficient, which divides that of the original polynomial. Since the original numerator degree is at most that of the denominator, the nonconstant ratio has a nonconstant $`Q`$.

For any integral $`y_i`$, $`Q(n)`$ divides $`P(n)`$. The resultant of $`P,Q`$ is a nonzero integer of size $`L^{O(1)}`$, by its Sylvester determinant (including the constant numerator case). The adjugate gives an integer-polynomial combination of $`P,Q`$ equaling this resultant, so $`Q(n)`$ divides it. The ordinary divisor bound shows there are $`O_\varepsilon(L^\varepsilon)`$ possible signed nonzero values for $`Q(n)`$, each taken at most twice. Each such $`n`$ fixes the entire point $`y`$.

## Exceptional determinants

For each of the at most two roots of $`D(n)`$ in a slice, retain the actual equation, which constrains $`y`$ to a circle. An arbitrary circle contains at most $`O_\varepsilon(L^\varepsilon)`$ points of $`\mathbb Z[\sqrt{-3}]`$ in a set of diameter $`O(L)`$, with no restriction on the circle's radius. If it contains fewer than three there is nothing to prove. Otherwise rebase at one of three sites; the other two are independent since three distinct points on a circle are noncollinear. The two linear equations for the center have coefficients $`O(L)`$ and right sides $`O(L^2)`$, so the center lies in the quadratic field and Cramer's rule gives a denominator $`O(L^2)`$ and scaled numerator $`O(L^3)`$. After multiplying by that denominator, sites on the circle solve an Eisenstein norm equation with a positive integer right side $`O(L^6)`$. The Eisenstein UFD has at most $`6\tau(M)^2`$ elements of norm $`M`$: they divide $`M`$, and more directly for each prime the ideal norm condition gives at most $`(v_p(M)+1)^2`$ choices because there are at most two primes above it. The usual divisor bound proves the asserted uniform cap. Combining all slices finishes the theorem.

## Scope and exact checks

The preceding [bounded-height product fibre check](132-rotated-lattice-surrogate.mjs) instead supports a sharper $`O_\varepsilon(L^\varepsilon)`$ bound for nonrational distances when the relative translation belongs to $`\mathbb Q(\sqrt{-3})+t\mathbb Q(\sqrt{-3})`$. The new projection is a pair of linear maps, not a fixed product; the extra factor $`L`$ in the theorem is the cost of slicing. The [exact coefficient and slice checks](132-arbitrary-translation-check.mjs) exercise offsets outside the sum of rational frames and the possible branches in the slice argument, not the full conjecture. The proof still needs the independence of $`1,a,\sqrt3 b`$, and does not cover relative rotations with a rational linear dependence or broadly dispersed configurations without dense patches. Compare Mathialagan's [bipartite distinct distances paper](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v28i4p33) for the more general input geometry and different bound.

No independent review or prior-art priority is claimed.
