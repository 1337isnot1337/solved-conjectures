# Mixed logarithmic expectations of complex Gaussian products

Research note by OpenAI Codex and Cinna Davis, 27 December 2026. This gives a comparison used for the Gaussian selection problem in <https://github.com/1337isnot1337/solved-conjectures/issues/351>. The general permanent inequality remains open here.

Let $`Z`$ be standard circular complex Gaussian on $`\mathbb C^d`$. Take nonzero complex linear forms $`\ell_1,\ldots,\ell_k`$, and let $`Y_j`$ be independent exponential variables with means $`\|\ell_j\|^2`$. For any finite convex function $`\Phi`$ on the line we have

```math
 \mathbb E\,\Phi\left(\sum_{j=1}^k\log|\ell_j(Z)|^2\right)
 \ \ge\
 \mathbb E\,\Phi\left(\sum_{j=1}^k\log Y_j\right).
 \tag{1}
```

The logarithmic sums are integrable and have the same mean, so the expectations in (1) are well defined even when infinite. The same comparison holds if the logarithms have arbitrary positive coefficients. For the application, take $`\Phi(t)=\log(1+b e^t)`$ with $`b>0`$. Replacing the three linear forms of a split cubic by independent forms of the same variances gives a lower bound on the logarithmic expectation of this mixture. The normalization of the original cubic remains fixed during the comparison.

## A cylinder estimate

Call a domain balanced if it is invariant under multiplication by scalars of modulus at most one. For a balanced pseudoconvex domain $`D\subseteq\mathbb C^d`$ and an orthogonal projection $`P`$ of complex rank $`m\ge1`$, we claim

```math
 r\longmapsto \Pr(Z\in D\mid \|PZ\|^2\lt r)
 \quad\text{is nonincreasing on }(0,\infty).
 \tag{2}
```

The input is Berndtsson's theorem on the variation of weighted Bergman kernels (Theorem 1.1, <https://arxiv.org/pdf/math/0505469#page=1>). For the related correlation inequality for circular plurisubharmonic functions see Barthe and Cordero-Erausquin (<https://arxiv.org/abs/2207.03847>). Here one of the sets is a Euclidean cylinder and the other can be a nonconvex domain.

Use coordinates $`(u,w)`$ along the range and kernel of $`P`$. Set

```math
 L(r)=\int_{D\cap\{\|u\|^2\lt r\}}e^{-\|w\|^2}\,du\,dw ,
```

where the measures are Lebesgue. Then $`0<L(r)\le C r^m`$. The set

```math
 \mathcal D=\{(\tau,u,w):(u,w)\in D,\ \|e^{-\tau/2}u\|<1\}
```

is pseudoconvex. Indeed the second condition is obtained from a ball by a holomorphic map, and the first from the given domain by projection. Equivalently one can use the coordinates $`(\tau,e^{-\tau/2}u,w)`$ for the second condition. The intersection is connected since every fiber is balanced and contains the origin. The weight exponent $`\|w\|^2`$ is plurisubharmonic.

At the origin of the fiber over $`\tau`$ the weighted Bergman kernel on the diagonal is $`1/L(e^{\Re\tau})`$. To see this, average a square-integrable holomorphic function over simultaneous unit scalars in $`u,w`$. The mean is its value at zero by the disk mean value property and balance. The measure is invariant, so Jensen shows the constant is extremal at zero. The variation theorem therefore says that $`-\log L(e^{\Re\tau})`$ is subharmonic in $`\tau`$. Thus $`t\mapsto\log L(e^t)-mt`$ is concave. It is bounded from below near the left end of the real line, which forces it to be nonincreasing. Indeed a positive secant slope would force a decrease without bound toward the left, which is ruled out by $`L(e^t)\ge c e^{mt}`$ for sufficiently negative $`t`$ since $`D`$ contains an open ball about zero.

It follows that $`L(r)/r^m`$ is nonincreasing. This quotient is proportional to the probability of membership in $`D`$ when $`u`$ is uniform on the ball of squared radius $`r`$ and $`w`$ has its original Gaussian law. To put the Gaussian weight back on $`u`$, note that $`L`$ is locally absolutely continuous by polar coordinates, and

```math
 \frac{L'(r)}{m r^{m-1}}\le\frac{L(r)}{r^m}
 \le \frac{\int_0^r e^{-s} L'(s)\,ds}
          {\int_0^r e^{-s}m s^{m-1}\,ds}
 \quad\text{for almost every }r>0 .
```

The second inequality follows by integration by parts in both integrals, using $`L(s)\ge s^m L(r)/r^m`$ for $`s\le r`$. The derivative of the last ratio is consequently nonpositive almost everywhere. This ratio is locally absolutely continuous on the positive axis and is proportional to the conditional probability in (2). This proves (2).

## Removing one dependence at a time

Fix a nonzero form $`\ell`$ and write

```math
 X=a\log|\ell(Z)|^2,\qquad
 W=\sum_j b_j\log|h_j(Z)|^2,
```

where all coefficients are positive and the $`h_j`$ are nonzero linear forms. The set $`\{W<t\}`$ is a balanced pseudoconvex domain for every finite $`t`$. Indeed $`W`$ is plurisubharmonic, with value $`-\infty`$ at zeros, and the sublevel domain admits the exhaustion given below. Thus (2), with projection onto the line defining $`\ell`$, and the limit at infinite radius give

```math
 \Pr(X\lt s,W\lt t)\ge \Pr(X\lt s)\Pr(W\lt t).
 \tag{3}
```

For the exhaustion one may use $`\|z\|^2+\max\{0,-\log(t-W(z))\}`$. The added term vanishes near the zeros. Away from them it is continuous and plurisubharmonic by convex nondecreasing composition, and it diverges at the finite boundary of the sublevel domain.

It follows that $`\mathbb E\Phi(X+W)\ge\mathbb E\Phi(X'+W)`$ if $`X'`$ is independent of $`W`$ and has the law of $`X`$. For completeness, first clip the two variables to a bounded interval. Positive dependence (3) also holds for joint upper tails and is preserved by the clipping. For smooth convex $`\Phi`$, integrate the nonnegative mixed derivative $`\Phi''(x+w)`$ over the rectangle from the lower endpoints to the two clipped values and take expectations. The single-variable terms cancel between the dependent and independent pairs, leaving the integral of the mixed derivative against the difference of joint upper-tail probabilities. It is nonnegative. Approximation gives the comparison for convex Lipschitz functions, and integrability permits removal of the clipping. Finally an arbitrary finite convex function is the increasing limit of maxima of finitely many supporting affine functions. Keep the first support in every maximum and subtract it before applying monotone convergence.

Apply the comparison successively to remove one linear form at a time, conditioning on all previously introduced independent copies. This proves (1). In particular it applies after a fixed nonsingular Gaussian change of covariance by composing the forms with the square root of that covariance.
