# Wronskians for polynomial power collisions

[Erdős #324 research](README.md) · [Earlier function-field genus bound](perturbed-power-curves.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

An elementary Wronskian estimate excludes curves of genus zero or one from the nondegenerate locus of the collision threefold for $`X^d+\lambda X`$ at $`d\geq17`$. A rational parametrization with at most two poles is already excluded at $`d\geq13`$. In the homogeneous problem the same estimate excludes genus zero or one at $`d\geq9`$. These are geometric obstructions. The finiteness of positive rational points requires the additional arithmetic input stated below.

## A minimal relation between powers

The homogeneous argument below is the Wronskian estimate of [Salberger, Theorem 9.1(a)](https://doi.org/10.1112/plms.12508) in the case of a single relation. We use the minimal-relation form to also handle a lower-degree perturbation.

For $`r`$ linearly independent sections of a line bundle $`M`$ on a smooth curve of genus $`g`$, the Wronskian is a nonzero section of $`M^r\otimes K_C^{r(r-1)/2}`$. Its zero divisor has degree $`r\deg M+r(r-1)(g-1)`$. Locally it is the determinant with rows of derivatives of orders $`0,\dots,r-1`$. Differentiating to order $`j`$ loses at most $`j`$ from a vanishing order. Changing coordinates or frames multiplies the determinant by the prescribed transition function, since the derivative transformation is triangular. [Laksov, Wronskians and Plücker formulas](https://archive.numdam.org/articles/10.24033/asens.1465/).

Suppose $`n`$ pairwise nonproportional sections $`V_i`$ of the same line bundle have a minimal constant-coefficient linear dependence among $`V_i^d`$, with $`3\leq n\leq4`$. Remove their common zero divisor first, and write $`h'\gt0`$ for the resulting line bundle degree. The Wronskians of the $`n-1`$ powers obtained by omitting any one power agree up to nonzero constant. At each point one can omit a section that does not vanish there. The Wronskian therefore has order at least $`(d-n+2)\sum_i \mathop{\mathrm{ord}}(V_i)`$ there. Taking degrees gives

```math
\bigl(d-n(n-2)\bigr)h'\leq(n-1)(n-2)(g-1).
```

In particular, for $`d\geq9`$ no such dependence occurs on a curve of genus at most one. A dependence of size two would already make the sections proportional.

## A small lower-degree perturbation

For a polynomial $`G`$ of degree $`m\lt d`$, write the projective collision equation in $`\mathbb P^4`$ as

```math
X_1^d+X_2^d-X_3^d-X_4^d+R=0,\qquad
R=W^d\bigl(G(X_1/W)+G(X_2/W)-G(X_3/W)-G(X_4/W)\bigr).
```

The term $`R`$ is divisible by $`W^{d-m}`$. Let $`U`$ be the open locus where $`W\ne0`$ and none of the nonempty proper subsums of these five terms vanishes. Consider a nonconstant map from a smooth projective curve to the threefold meeting $`U`$, with pullback hyperplane bundle of degree $`h\gt0`$. Use the same letters for the pulled-back sections.

Group proportional sections among the $`X_i`$. Each gives one power $`U_i^d`$ in the resulting relation, with a nonzero constant coefficient. A zero coefficient would yield a proper vanishing subsum. There are $`r\leq4`$ distinct proportionality classes, and assume for now their powers are linearly independent. By the minimal relation estimate this assumption holds if $`g\leq1`$ and $`d\geq9`$.

Let $`s`$ be the number of distinct zeros of $`W`$. Away from those zeros, the Wronskian of the $`r`$ powers has order at least $`(d-r+1)\sum_i\mathop{\mathrm{ord}}(U_i)`$. At a zero of $`W`$, one of the $`U_i`$ is nonzero since the projective coordinates have no common zero. Replace its column by $`R`$. The new Wronskian differs by a nonzero constant, and now has an additional vanishing order of at least $`(d-m)\mathop{\mathrm{ord}}(W)-(r-1)`$. Summing and comparing with the Wronskian degree gives

```math
(d-m)h\leq r(r-1)h+(r-1)s+r(r-1)(g-1).
```

Since $`s\leq h`$, the inequality excludes $`g\leq1`$ at $`d-m\geq16`$. Moreover for $`g=0,\ s\leq2`$ it already excludes $`d-m\geq12`$, because $`(r-1)s-r(r-1)\leq0`$ when $`r\geq2`$, and is strictly negative at $`r=4`$. At $`r\lt4`$ the coefficient $`r(r-1)`$ of $`h`$ is at most 6. The case $`r=1`$ gives $`(d-m)h\leq0`$. This proves the asserted bounds for a linear perturbation.

For the homogeneous Fermat surface $`X_d`$, apply the minimal relation estimate directly to the four powered coordinates after grouping proportional ones. At a positive rational collision with all four inputs distinct, no proper subsum of the pure four terms vanishes. A group with zero coefficient would violate this, and a single proportionality class would give a constant map to projective space. Thus any curve meeting such a point has genus at least two for $`d\geq9`$.

## Surfaces and the remaining arithmetic hypothesis

For $`d-m\geq16`$, every projective surface on the perturbed threefold that meets $`U`$ is of general type. The argument from the [earlier surface note](perturbed-power-curves.md#unconditional-surface-consequence) applies directly to ruled, properly elliptic, K3, and Enriques minimal models using the exclusion of curves of genus zero or one. For the abelian and bielliptic cases, the following choice of curves handles the possible dependence of the powers.

Pull the coordinates to an abelian surface $`A`$ dominating the surface by a generically finite rational map. After removing the fixed divisors, the full coordinate system and each subset of the four input coordinates containing a nonproportional pair have only finitely many basepoints on $`A`$. Each such moving line bundle has positive intersection with a smooth ample curve $`C_0`$ on $`A`$, since it has an effective nonzero divisor. Choose general translates of the maps $`C_0\to A,\ P\mapsto[n]P+a`$. Their images avoid all those basepoints and meet the inverse image of $`U`$. The pullback degree of each moving line bundle to $`C_0`$ grows as $`n^2`$, since multiplication by $`n`$ multiplies numerical divisor classes by $`n^2`$. The degree after removing common zeros on $`C_0`$ for any chosen subset is the pullback degree of its moving line bundle, by avoidance of its basepoints. This also ensures that coordinates nonproportional on $`A`$ stay nonproportional on $`C_0`$.

The genus of the source $`C_0`$ is fixed. If some subset of distinct representative powers is dependent on one of these curves for arbitrarily large $`n`$, its minimal relation gives the first degree inequality with $`h'`$ tending to infinity, impossible since $`d\gt8`$. So for large $`n`$ the powers are independent. The second inequality now gives $`(d-m-15)h\leq12(g-1)`$ when $`g\geq1`$, impossible for unbounded $`h`$. This rules out the abelian and bielliptic cases. [Chen–Gounelas–Liedtke for the K3 step](https://arxiv.org/abs/1907.01207).

For $`G(X)=\lambda X`$ with positive rational $`\lambda`$, every nontrivial collision of positive rational inputs lies in $`U`$. Two power terms cannot cancel at distinct positive inputs. A vanishing pure three-term subsum would contradict Fermat’s Last Theorem. The vanishing of the four pure terms would force the linear term to vanish, contradicting strict convexity at a fixed pair sum. Every other subsum is handled by taking its complement.

Thus for the linear perturbation, weak Bombieri–Lang for general-type projective varieties of dimensions two and three gives the finiteness deduction of the [earlier note](perturbed-power-curves.md#conditional-finiteness) already at $`d=17`$. A suitable integer translate then gives the required polynomial if $`\lambda`$ is integral. Independently, weak Bombieri–Lang for the single smooth Fermat surface $`X_9`$ suffices in the [progression reduction](README.md#a-conditional-polynomial-from-a-single-surface), using the new genus exclusion and Faltings on the remaining curves. Neither application supplies the required rational-point non-density unconditionally.


## A degree-eight consequence of the meromorphic Fermat result

The degree-nine homogeneous bound above is elementary. A stronger input is Corollary 1 of [Li, Yi, and Korhonen, arXiv:2411.01509](https://arxiv.org/abs/2411.01509), which excludes three nonconstant meromorphic functions on the complex plane satisfying $`f^8+g^8+h^8=1`$. It lowers the required single Fermat surface in the conditional progression construction from $`X_9`$ to $`X_8`$.

Indeed, suppose a curve on $`X_8`$ meets the positive locus with four different coordinates and that its normalization has genus at most one. Divide its coordinates by $`u_4`$ and multiply $`u_3/u_4`$ by a constant eighth root of $`-1`$. This gives three functions satisfying the equation in Corollary 1. They are all nonconstant: if one were constant and two varied, the other two eighth powers would sum to a nonzero constant, since a zero constant would give a forbidden proper subsum. Those two functions would then give a nonconstant map to a smooth plane Fermat curve of degree eight and genus 21, contradicting Riemann–Hurwitz. If two functions were constant, all three would be. In genus zero the three ratios restrict to meromorphic functions on the complex plane. In genus one they pull back to meromorphic functions on its universal cover $`\mathbb C`$. Either case contradicts the cited result.

Consequently weak Bombieri–Lang for $`X_8`$, together with the cited meromorphic result, suffices via Faltings and the progression criterion. This records a conditional implication. Rational-point non-density on $`X_8`$ remains the unresolved input.
