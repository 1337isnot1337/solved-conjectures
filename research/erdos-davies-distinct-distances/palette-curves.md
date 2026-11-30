# Pinned distance palettes with few edits lie on a curve

Partial result for [Erdős problem 657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This concerns the original planar target and is not a solution.

Let A be an isosceles-free planar n-point set. Let U_p be its set of positive squared distances from p in A to the other points of A. Write Δ(A) for the number of positive distances. Squaring does not change this count.

**Palette lemma.** Fix a finite palette S of positive reals and an integer s≥0 with n≥s+1. All pins p for which at most s elements are missing from S and at most s elements are added to S lie on one real algebraic curve of degree at most 2(s+1)². If U_p is contained in S and exactly s elements of S are missing, the degree can be taken as 2(s+1). In both cases the curve contains no line.

Define formal coefficients f_j(x,y) by the identity
~~~text
sum_j f_j(x,y) t^j = product_{u in S}(1+ut) / product_{q in A}(1+|| (x,y)-q ||² t).
~~~
Each f_j is a polynomial of degree at most 2j. Its degree-2j homogeneous part is
~~~text
(-1)^j binom(n+j-1,j) (x²+y²)^j .
~~~
Indeed, each denominator factor has the same leading quadratic form x²+y² in its coefficient of t. Replacing all factors by this leading form and taking the constant term of the numerator produces exactly the top degree for each coefficient; every other contribution has smaller degree.

At a pin p in A, the denominator is the product over U_p: the self term is 1, and the no-isosceles assumption makes all other factors distinct. Thus after cancellation there is a rational function whose numerator has degree at most s and denominator has degree at most s and constant term 1. The relation obtained by multiplying that denominator back shows, for every k≥s+1, that f_k(p) is the same linear combination of its preceding s values, where the coefficients may depend on p. Therefore the last column of the Hankel matrix with entries f_{1+i+j}(p) for 0≤i,j≤s is in the span of earlier columns. Its determinant vanishes at each such pin. If U_p is contained in S with s missing values, the ratio instead is a polynomial of degree s, so the single coefficient f_{s+1} vanishes.

The determinant is not the zero polynomial. Its degree-2(s+1)² homogeneous part is (x²+y²)^((s+1)²) times the determinant of the corresponding signed binomial coefficients. Ignore the nonzero row and column signs and replace column j successively by the j-th forward difference of the original columns. This is a unit triangular operation. The resulting entries are binom(n+i,n−1−j). From row i factor the falling factorial (n+i)_(n−1−s), which is nonzero; from column j factor 1/(n−1−j)!. The remaining entries are values at i=0,...,s of monic polynomials of respective degrees s,s−1,...,0. Evaluation on s+1 distinct integers is invertible, so the determinant is nonzero. The simpler coefficient f_{s+1} also has nonzero leading form. Both defining polynomials have a top homogeneous part that is a nonzero scalar times a positive power of x²+y². They cannot vanish identically on a real line, since restriction to any nonconstant affine line has a nonzero leading coefficient.

**Consequence 1: palette dispersion.** In a hypothetical counterexample family with Δ(A)≤Cn, every Hamming ball of fixed radius in the space of pinned palettes contains o(n) pins, uniformly in its center. Otherwise the lemma puts a positive fraction of A on a curve of fixed degree, contrary to the [original-plane nonconcentration bound](motion-planes.md). A bounded number of such balls cannot cover a positive fraction either.

**Consequence 2: an additive improvement to the linear floor.** There exist absolute constants c,α>0 such that Δ(A)≥n+c(log n)^α for all sufficiently large n. Use S equal to the global squared-distance palette and s=Δ(A)−(n−1). If s≤κ(log n)^α, where κ>0 is chosen below, the one-sided lemma gives a curve of degree d≤2(s+1) containing A and containing no line. Remove its circle components. A polynomial vanishing on an entire real circle is divisible by that circle's quadratic, by Bézout, so there are at most d/2 such circles. If at least n/2 points are not on any of them, those points lie on the remaining curve without line or circle components. [Pach–de Zeeuw, Theorem 1.1 and the degree remark after its proof](https://arxiv.org/pdf/1308.0177) gives at least an absolute constant times d^(-O(1))n^(4/3) distances there. This exceeds 2n for all sufficiently large n.

Otherwise some circle contains at least n/d points. A half-open semicircle contains at least half of them; its angles contain no nontrivial three-term arithmetic progression, because the midpoint angle would yield equal chords. Chord length on this half-circle is a strictly increasing function of the absolute angular difference. [Dumitrescu's collinear lower bound](https://doi.org/10.1016/j.disc.2007.11.046) is at least a constant times m(log m)^α for such a progression-free set of m real angles, for some absolute α>0. Since m≥n/(2d), its log is at least half of log n for large n here. Taking κ sufficiently small makes the circle alone produce more than 2n distances. Both cases contradict Δ(A)≤n−1+κ(log n)^α, which implies the claim upon reducing the constant.

**Scope.** This improves an additive term, not the linear order of growth, and does not exclude Δ(A)≤Cn for any fixed C>1 unless the palettes also concentrate. A proper edge coloring by O(n) colors does not by itself force bounded Hamming dispersion; the new algebraic constraint only applies to near-identical palettes. Search receipts: the [catalogue and indexed comments](https://www.erdosproblems.com/forum/thread/657) and [independent finite-case report](https://www.erdosproblemaday.com/report/657) distinguish the published linear floor from the open asymptotic problem; targeted searches did not find this palette argument. No novelty beyond that bounded search is asserted.

[Exact Python check](verify_palette_curve.py): 400 examples test formal-series cancellation and the leading-minor calculation; the bound itself uses the proof.
