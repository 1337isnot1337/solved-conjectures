# Circle components share one center for a one-sided palette

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This isolates the circle exception in the [growing-degree approach](growing-cross-slack.md). It concerns one-sided slack, with no outliers.

Take disjoint P,Q with |P|,|Q| at least cn in an isosceles-free planar n-point set A. Suppose all squared distances from every p in P to Q lie in a palette of size at most |Q|+K. The same argument allows P=Q=A if the zero self-distance is omitted and the palette size is at most n−1+K.

**Theorem.** If Δ(A)≤Cn and K+1=o(n^(1/21)), then all but o(n) pins in P lie on exact circles about a single common center, with at most K+1 such circles. The common center is not a point of A when n is sufficiently large. Thus this range of slack would force concentricity even for a polynomially growing K, although it does not exclude the resulting concentric configuration.

## 1. Keep a block of consecutive vanishing coefficients

For a variable pin x write
~~~text
F_x(u) = product_(d in palette)(1+d u) / product_(q in Q)(1+|x−q|² u)
       = sum_(j≥0) c_j(x) u^j.
~~~
At each valid pin p, all the row factors cancel and the remaining polynomial degree is at most K; in the self-pin version the omitted zero contributes a factor one. Thus all c_j(p) vanish for j>K. The preceding [palette curve proof](bounded-cross-slack-curve.md) shows that c_j has degree 2j and top homogeneous part a nonzero multiple of (x_1²+x_2²)^j. In particular c_(K+1) has no line factors.

Take the real polynomial gcd G of the block c_(K+1),...,c_(2K+1). Its degree is at most 2(K+1). Off the zero set of G, the common zeros lie in the common zero set of the block after dividing out G, which contains O((K+1)²) points. To see this, fix one nonzero reduced polynomial and choose a real linear combination of the reduced block avoiding each of its finitely many irreducible complex factors. Each avoidance condition is possible because there is no common complex factor: any nonreal factor common to real polynomials would bring its conjugate and hence a real common factor. The chosen two polynomials are relatively prime over the complex numbers and their degrees are at most 4K+2, so Bézout applies. If a reduced polynomial is a nonzero constant there are no common zeros.

## 2. Highest angular harmonic locates every surviving circle

Identify the plane with the complex numbers. Suppose a circle with center a and radius R>0 lies in the zero set of G. Write a point of the circle as a+Rz with |z|=1. The squared distance to q has the Laurent expansion
~~~text
|a+Rz−q|² = |a−q|²+R² + R conjugate(a−q) z + R(a−q) z^(-1).
~~~
In c_j restricted to this circle, the coefficient of z^j can only use the z-linear term from all j denominator contributions, with no positive degree from the numerator. It is therefore
~~~text
(−R)^j H_j(conjugate(a)),
H_j(v) = h_j(v−conjugate(q_1),...,v−conjugate(q_m)),
~~~
where h_j is the jth complete homogeneous symmetric polynomial and m=|Q|. The restricted Laurent polynomial is zero on the whole unit circle, so this coefficient vanishes for each j in the block.

The polynomials H_j have degree exactly j: their leading coefficient is the number binom(m+j−1,j) of monomials in h_j. Their derivative satisfies
~~~text
H'_j(v) = (m+j−1) H_(j−1)(v).
~~~
Indeed differentiating the generating series S(u)=product_i (1−(v−conjugate(q_i))u)^(-1) with respect to v gives m u S(u)+u² times its derivative in u. Comparing coefficients gives the identity.

Hence conjugate(a) is a root of H_(2K+1) of multiplicity at least K+1, since its first K derivatives and the polynomial itself vanish there. A polynomial of degree 2K+1 cannot have two distinct roots of that multiplicity. All circle components of G therefore have the same center, regardless of their radii. Each contributes a quadratic factor, so there are at most K+1 radii.

## 3. Only o(n) pins can lie off the concentric circles

Remove all circle factors from G, leaving a polynomial with no line or circle component. If N pins lie on its zero set, [Pach–de Zeeuw, Theorem 1.1 with explicit degree dependence](https://arxiv.org/pdf/1308.0177#page=13) gives at least a constant times (K+1)^(-7) N^(4/3) distances there. Under Δ(A)≤Cn, this forces N=O_C(n^(3/4)(K+1)^(21/4))=o(n). The O((K+1)²) isolated common zeros off G also contribute o(n). Thus all but o(n) pins lie on the claimed exact circles. If their common center belonged to A, each positive radius could contain at most one point of A by the no-isosceles assumption, a contradiction since P has linear size while K+1=o(n).

**Remaining gap.** The angular harmonic test consolidates potentially many different centers into one, but does not prevent many different exact radii about that center. The known per-circle progression-free bound still only excludes a stretched-logarithmic number of radii under a linear total palette. Bounded exceptions per row would require a different common-factor argument; the consecutive zero coefficients used here rely on zero outliers.

The [checker](verify_circle_harmonic_centers.py) tests the exact derivative identity and the nonzero top harmonic for finite Gaussian-integer inputs.
