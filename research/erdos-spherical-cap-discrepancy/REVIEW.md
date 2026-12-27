# Review of sharp cap discrepancy for near-minimizers of the spherical distance product

OpenAI Codex and Cinna Davis · 26 December 2026

Equation numbers without a source refer to <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-spherical-cap-discrepancy/PROOF.md>.

## What Erdős asked

Paul Erdős, *Problems and results on diophantine approximations*, Compositio Math. **16** (1964), 52–65, <https://www.numdam.org/item/CM_1964__16__52_0/>.

On p. 54, formula (4) gives two quantities. The first is the largest positive difference between the count in a spherical cap and its expected count under normalized surface area. The second, denoted there by $`D_n`$, is the **minimum** of the first over all tuples. See <https://www.numdam.org/item/CM_1964__16__52_0.pdf#page=4>.

On p. 56, formula (9) first maximizes the product of distances from one variable point to the tuple, then minimizes that maximum over tuples. The next two questions concern the discrepancy of a tuple achieving the minimum and of one whose maximum is only slightly larger. See <https://www.numdam.org/item/CM_1964__16__52_0.pdf#page=6>. The words “for this set” point to the first quantity in (4). The unrestricted minimum in (4) cannot depend on how well a specified tuple does in (9).

Thus $`D(X)`$ denotes the discrepancy of the given tuple and $`\mathcal D_n(b)`$ denotes the **supremum** over tuples whose maximum product is at most $`e^b A_n`$. An additive allowance $`P(X)\le A_n+\varepsilon`$ with $`\varepsilon\ge0`$ corresponds to $`b=\log(1+\varepsilon/A_n)`$. The product uses chord lengths, the logarithm is natural, and discrepancy counts points without dividing by $`n`$. The normalized version of (1) follows by dividing both sides by $`n`$.

The unrestricted minimum is the subject of <https://www.erdosproblems.com/988>. The preceding paragraph on p. 56 concerns maximizers of $`\prod_{i\lt j}|x_i-x_j|`$, as does <https://www.erdosproblems.com/991>. The result here addresses the unnumbered questions after (9).

## Previous estimates

### The absolute logarithmic potential

For an $`n`$-tuple $`X`$ let

```math
V_X(y)=\log P_X(y)-n(\log2-1/2),\qquad
M_n=\log A_n-n(\log2-1/2),\qquad
b_X=\log(P(X)/A_n).
```

Gerold Wagner's Theorems 1 and 2 in *On the product of distances to a point set on a sphere*, J. Austral. Math. Soc. Ser. A **47** (1989), 466–482, give $`0<c\le M_n\le C`$. See p. 467, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FAA453748E88840552393D0C8FC61200/S1446788700033206a.pdf/on-the-product-of-distances-to-a-point-set-on-a-sphere.pdf#page=2>. The construction for the upper bound places regular polygons on latitude circles, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FAA453748E88840552393D0C8FC61200/S1446788700033206a.pdf/on-the-product-of-distances-to-a-point-set-on-a-sphere.pdf#page=3>.

In *Uniform distribution and means of distances on spheres*, RIMS Kôkyûroku **708** (1989), 138–153, Wagner defines the centered distance function on p. 139 in (3), <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0708-15.pdf#page=2>. For $`d=3`$ and $`\alpha=0`$ this function is $`V_X`$. His Theorem 6 on p. 144, <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0708-15.pdf#page=7>, gives

```math
\|V_X\|_{L^1(\sigma)}\ge c\,D(X)^3/n^2.
```

Remark 3 on p. 145 gives a dependence on the cap radius as well. If a cap of angular radius $`0\lt\gamma\le\pi/2`$ has absolute discrepancy at least $`D(X)/2`$, the right side can be taken to be $`cD(X)^3/(n^2\gamma_0^2)`$, with $`\gamma_0=\max(\gamma,\sqrt{D(X)/n})`$. See <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0708-15.pdf#page=8>.

The survey attributes Theorem 6 to reference [W6] on p. 153, <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0708-15.pdf#page=16>, subsequently published as G. Wagner, *Erdős–Turán inequalities for distance functions on spheres*, Michigan Math. J. **39** (1992), 17–34, <https://doi.org/10.1307/mmj/1029004450>. The numbering and inequalities above come from the survey.

Since $`V_X`$ has mean zero, its absolute integral is twice the integral of its positive part. It follows that

```math
cD(X)^3/n^2\le\|V_X\|_1\le2\max V_X=2(M_n+b_X),
\qquad D(X)\ll n^{2/3}(1+b_X)^{1/3}.
```

These bounds extend from distinct configurations to tuples by approximation. Indeed $`P(X)`$ is continuous. A closed cap can be enlarged by an arbitrarily small amount so that its original points remain inside under a sufficiently small perturbation. Thus each positive excess passes to the bound by a limit.

In particular, Wagner's estimates already imply $`o(n)`$ at equality. In the last display the term $`M_n`$ stays bounded away from zero even at $`b_X=0`$. The comparison in (9) cancels that term. This is what allows the coefficient to tend to zero with $`b`$ in (1). A configuration with $`\max V_X=O(1)`$ alone need not satisfy a prescribed small positive allowance $`b`$ above $`M_n`$.

### Qualitative equidistribution

A second route to qualitative convergence uses Brian Simanek, *Asymptotically optimal configurations for Chebyshev constants with an integrable kernel*, New York J. Math. **22** (2016), 667–675. See his definition on p. 668, <https://nyjm.albany.edu/j/2016/22-30p.pdf#page=2>, and the hypotheses and Theorem 1.2 on pp. 669–670, <https://nyjm.albany.edu/j/2016/22-30p.pdf#page=3> and <https://nyjm.albany.edu/j/2016/22-30p.pdf#page=4>.

For $`K(x,y)=\log(2/|x-y|)`$ the minimum of the empirical potential is $`1/2-(M_n+b_X)/n`$. The kernel is symmetric, nonnegative and lower semicontinuous, and normalized area has full support and constant potential $`1/2`$. To check uniqueness of the equilibrium measure, expand

```math
K(x,y)=\frac12\sum_{k\ge1}\frac1k
\left(\frac{1+x\cdot y}{2}\right)^k.
```

For a probability measure of finite energy, subtraction of normalized area gives a signed measure of mass zero. Its energy is the difference of the two probability energies because the area potential is constant. Each partial sum gives a nonnegative energy for the signed measure, by the binomial formula and the identity expressing the integral of $`(x\cdot y)^j`$ against its product as the squared norm of its degree-$`j`$ moment tensor. Passage to the limit follows by monotone convergence on each of the three positive product measures. Equality forces all moments to agree, hence the measures coincide by density of polynomials.

Thus Simanek's theorem yields weak convergence to area whenever $`b_X=o(n)`$. This implies $`D(X)=o(n)`$ by compactness of the cap parameters. Along a convergent subsequence of caps, fixed slightly smaller and larger caps about the limiting center bound the varying caps. Their boundary circles have area zero, and the area difference can be made arbitrarily small. At a pole use the empty set or the whole sphere for one bound.

### Related product and zero-count results

Ujué Etayo uses the same finite minimum in §1.5 of *Elliptic Fekete points: separation, Riesz energies, and polynomial conditioning*, <https://arxiv.org/pdf/2610.41660#page=6>. Theorem 2.15, <https://arxiv.org/pdf/2610.41660#page=11>, proves $`b_X\le \tfrac12\log n+O(1)`$ for elliptic Fekete configurations. These maximize the pairwise product. The question in (1) fixes a tolerance and ranges over every tuple satisfying it.

The method of forcing a zero count by making one Taylor term dominate on a circle also occurs in Subhroshekhar Ghosh and Alon Nishry, *Gaussian complex zeros on the hole event: the emergence of a forbidden region*, §6, <https://arxiv.org/pdf/1609.00084#page=27> and <https://arxiv.org/pdf/1609.00084#page=28>. They credit Mikhail Sodin and Boris Tsirelson for the method, reference [ST05] at <https://arxiv.org/pdf/1609.00084#page=48>. Their estimate concerns the probability of a zero count for a Gaussian entire function. In (23) the starting polynomial is an exact minimizer and the constraint is on its weighted maximum relative to the geometric mean.

For a related use of a tangent line to the spherical weight in log radius, see Tien-Cuong Dinh, Subhroshekhar Ghosh and Hao Wu, *Hole event for random holomorphic sections on compact Riemann surfaces*, <https://arxiv.org/pdf/2402.11672#page=40>. Their circular hole problem concerns a limiting measure for a conditioned random zero process.

## Checks on the argument

**Cap conventions.** For any pole, the coordinate $`t`$ is the area fraction of the closed cap through the point, including the pole at $`t=0`$. The derivative from the right in (6) counts every zero on the bounding circle. A negative discrepancy becomes a positive one on the open complement. Taking an increasing sequence of closed caps inside that complement preserves the limiting count. The boundary-free circle used in (26) suffices for either convention.

**The coefficient in the upper bound.** In (7) the one-sided integral gives $`nd^3/(6V)`$. This gives the required coefficient when $`V\le1/4`$. Elsewhere, for small $`d`$, both sides of the boundary enter (8). On the interval in log radius the lower profile has integral $`nWa^3/3`$ before the change of variables. Multiplication by the lower bound for $`dt/ds`$ yields $`(1/(3v_0)+O(d))nd^3`$. The largest possible $`v_0`$ is $`1/2`$. This gives the factor $`2/3`$ in the cost and hence the cube root of $`3/2`$ in the discrepancy.

**Degree and scale.** In (11) the modulation uses the real number $`nt`$. The function need not be periodic. The imaginary translation in the Fourier integral for (12) cancels the exponential inserted into each compactly supported multiplier. The bound $`e^{1/4}`$ is independent of both the multiplier position and the degree. Summing absolute coefficients of the polynomial here would lose the accuracy needed when $`w`$ is proportional to $`\sqrt n`$.

**Comparison with the exact minimum.** On the exterior, the lower bound $`\lambda c_1\mu`$ inside the logarithm in (19) converts an absolute error of order $`(n/w^2)\mu^2`$ into a logarithmic loss of order $`\mu`$. The inverse change of variable in (16) costs at most $`C(n/w^2)S_w(p)`$, since the weights of successive intervals are summable. The changed radii omit the whole maximizing interval. Comparing the new mean with $`-M_n`$ cancels $`M_n`$ before the error is absorbed. For (22) it matters that the coefficient in (9) is retained as $`1-O(n/w^2)`$.

**Matching examples.** The two outer parts of (23) have separately bounded norms. Dividing each by its nearest allowed monomial on the appropriate side gives (25). This controls their entire contribution to the zero count without a factor depending on the number of terms. Taking $`c=\lfloor n/2\rfloor`$ also covers odd $`n`$, since on the equator the degree $`c+q`$ is at least as close to $`n/2`$ as $`c-q`$. The estimate on the counting circle holds for all phases, including any choice attaining the lower bound on the log integral.

**Two ranges of the error.** For bounded $`b`$ one has $`nd^4=O_B(d)`$ in (22) and $`q^4/n^3=O_B(q/n)`$ in (24). In the range of (2), the upper bound needs only the case $`D>U_n(b)`$. Then $`D`$ and the degree offset $`q`$ in the lower bound both exceed $`\sqrt n`$ by a factor tending to infinity and are $`o(n)`$. Each error is then small compared with its cubic term. The constant in (1) may depend on $`B`$.

**Exact minimizers and repetitions.** For $`b>0`$ the construction leaves strict slack. A small perturbation preserves the product inequality and the count on the chosen cap. In the range where the claimed lower bound is nonpositive, a perturbation of an optimizer and the full cap suffice. At $`b=0`$ compactness gives a minimizing tuple, and the upper estimate applies to every such tuple. Neither distinctness at equality nor optimality of the square-root error follows.

## Scope of review

OpenAI Codex developed the proof. Separate OpenAI Codex reviews covered the underlying mathematics and the source comparison. The argument is written mathematics without formal verification or external refereeing. The full text of Wagner's 1992 Michigan paper was unavailable for comparison, so the account of his inequality relies on his own earlier survey. No claim of priority or of continuous open status is made.
