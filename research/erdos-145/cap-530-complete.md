# Closing the (5,3,0) width cap by an exact cover of uneven triples

**Unreviewed partial checkpoint, Erdős dot 2, #145.** Closes $`0.1625\le h<0.1655`$ in the fourth-moment draft. Combined with the preceding caps, only the lower transition $`h<0.1625`$ remains at power four. This is not the fourth-moment theorem or a solution of the conjecture.

See [the preliminary cap note](cap-530-triple-localization.md) for the setup, the four-root and zero-free cases, the raw terminal exponent, and the bounds for at most two roots. It remains to handle three roots in the fixed disk, with their clipped proximity exponents $`s\ge u\ge w\ge0`$, where $`X^{-s}=\max(L,|r_1|)`$, etc. Write $`E=s+u+w`$. The $`r=3,K=7`$ jet test gives $`E\le 7(z+\mu)-v+O(1/\log X)`$. On finite-power supporting inequalities we may assume equality without the $`O(1/\log X)`$ allowance, by compactness and the strict inequalities of the eventual cover: every point in the exact closed domain has an open neighborhood on which its certified method works, and their finite union covers a uniform neighborhood of that domain. This also absorbs all fixed cutoffs in clipping radii. In particular if a root is within a suitably large fixed multiple of $`L`$, we put its exponent at $`z`$ with at most the same error, and handle it by removing at most one small child interval as necessary. Outside this cutoff, its Taylor disk is larger than the observation radius by a fixed factor.

For this note set $`\varepsilon=10^{-4}`$, $`T=2z-p_*-\varepsilon`$, $`\mu=1/20000`$, $`v=1-h`$, and keep
$`z_{\rm top}=(3+7p_*-2v)/16+\mu`$.
If $`s\le T`$, the root-free estimate in the preceding note applies even with this slightly increased $`T`$; its two margins $`7T-2[7(z+\mu)-v]-6\mu`$ and $`v-[7(z+\mu)-v]-6(z-T)-6\mu`$ only increase, and the cofactor-linear determinant still saves $`\varepsilon m^2-O(m)`$. Thus the finite cover is needed on the following closed five-dimensional polytope:
```math
 \begin{gathered}
 0.1625\le h\le0.1655,\quad h-\mu\le z\le z_{\rm top},\quad
 T\le s\le z,
 \\ 0\le w\le u\le s,\quad s+u+w\le7(z+\mu)-v.
 \end{gathered}
```

## Pole methods used in the cover

All methods use the same $`m`$ pure and $`m`$ cofactor columns, with monic shifted multipliers constructed from one, two, or all three poles and comparison with the integer determinant. Use a long fixed Catalan expansion at the observations, and the same arbitrary remainder bound as before; $`E\le7(z+\mu)-v<v`$ with a fixed margin throughout, so this remainder is arbitrarily small in power scale even with the fixed $`O(\mu)`$ separation losses. Regular terms on a disk of exponent $`\rho`$ have Taylor loss $`(k-j)\rho`$ in degree $`k`$ in cofactor column $`j`$.

| Code kind | Pole decomposition | Estimate used |
| --- | --- | --- |
| 1 | Nearest pole only; the other exponents total $`b=u+w`$. | The one-pole lemma with $`\rho=\max(u+\varepsilon,(Kz-v-s+b)/(K-2)+\varepsilon,2b/(K-1)+\varepsilon)`$, both contour interpolation orders $`K=5`$ or 6 and $`\beta=\min(v-K(z-s),(K+1)s-E)-E-(K+2)\mu`$. Its margin is $`2z-p_*-\rho-(s-\rho)^2/(s-\rho+\beta/2)`$. The checker explicitly checks both large-circle inequalities, including interpolation losses. |
| 2 | The nearest two poles in separate flags, the third outside. | The split-pole proof with actual outside product exponent $`w`$ in place of the worst upper bound $`B`$. Take $`\rho=\max(w+\varepsilon,(6z-v-s-u+w+6\mu)/2+\varepsilon,(2w+6\mu)/3+\varepsilon)`$. The two orders $`K_1,K_2`$ are fixed per box. Its bivariate quadratic is the one from that proof. |
| 3 | The nearest two poles in a single joint flag, the third outside. | The balanced-pair proof with actual $`d=s-u`$, $`b=w`$ and the same $`\rho`$ as kind 2. Its effective $`\beta=\min(v-K(z-u)+d,(K-1)u-w)-K\mu-2u-w-3d-4\mu`$ includes the nearest stage-width loss even when unnecessary; the last $`d`$ in $`3d`$ is the column-index penalty. The unrestricted margin is $`2z-p_*-\rho-(s-\rho)^2/(s-\rho+\beta/4)`$. The Hermite-projection proof does not need a fixed upper bound on $`d`$ when these exact inequalities pass. |
| 4 | All three in a joint flag. | The comparable-triple proof with actual spread $`d=s-w`$ in place of the uniform bound $`0.008`$ and $`\rho=\varepsilon+6\mu`$. The certificate explicitly requires $`z-s>\varepsilon`$, so all principal parts are Taylor-expandable at the observations. |
| 5 | The nearest pole separately; the two farther poles in one flag. | The new mixed three-pole estimate below. |

Kinds 2 and 5 require $`s-u>\varepsilon`$; kind 3 removes this separation requirement. For kind 2 the orders $`K_1,K_2`$ chosen in the checker need not be the earlier piecewise choices: all the interpolation proofs only require $`K_i\ge5`$, since $`\deg A\le5`$, and enough separated observations. The analytic disk bound and rank argument do not otherwise depend on the choice. In kinds 1–3 and 5 the nearest stage-width pole can be treated as an arbitrary evaluation vector with the old pointwise saving; when grouping the nearest two, both possible small child intervals are temporarily removed. In either instance this simply deletes the highest Taylor degrees of the other analytic columns, exactly as in the older proofs at $`s=z`$.

### New mixed three-pole estimate (kind 5)

Take $`P`$ to be the monic cubic of all three roots, $`Q_j=w^{j\bmod3}P^{\lfloor j/3\rfloor}`$, and $`\rho=\varepsilon+6\mu`$. Require $`w>\rho`$ and $`v+E>6z+6\mu`$, so degree-six interpolation yields $`M|W|/|U|^2=o(1)`$ on the large circle of radius $`X^{-\rho}`$: $`|U|\asymp M X^{-3\rho}`$, $`S/M\asymp X^{-E}`$, and the Taylor tail contributes $`X^{-\rho+6\mu}`$ in that ratio. All further roots stay outside the fixed disk and contribute bounded nonzero factors after normalization.

For the nearest circle, the same argument as for an isolated pole gives coefficient loss $`ks-jE/3-n\beta_1`$, where
```math
 \beta_1=\min(v-K_1(z-s),(K_1+1)s-E)-E-(K_1+2)\mu .
```
Here $`|Q_j|\ll X^{-jE/3}`$, $`|U|/M\asymp X^{-E}`$, and the optional pointwise stage-width loss is included. For the far group, use two concentric circles about the stage center: an outer one of radius a sufficiently large fixed multiple of $`X^{-w}`$, enclosing all three poles, and an inner one of radius a sufficiently small fixed multiple of $`X^{-u}`$, enclosing just the nearest. For the latter, separation $`s-u>\varepsilon`$ guarantees an annulus separating these sets. The far principal part evaluated inside the inner circle is the difference (inner minus outer) of the Cauchy integrals of $`T_{j,n}(\xi)/(\xi-w_{\rm var})`$: the residues of these integrals at the intervening two poles are minus their principal parts. This argument works for repeated roots in the far pair. On the outer circle $`|Q_j|\ll X^{-jw}`$, $`|U|\asymp M X^{-3w}`$, and degree-$`K_2`$ interpolation gives $`T_{j,n}\ll X^{-jw-n\beta_{2,0}}`$, where
```math
 \beta_{2,0}=\min(v-K_2(z-w)+E-3w,(K_2-2)w)-K_2\mu-3w.
```
The bound is at least as strong on the inner circle: the two competing slopes in the exponent of $`W/(U^2/M)`$, as the circle radius exponent increases from $`w`$ to $`u`$ with one far root outside, are $`K_2-4`$ and $`K_2-3`$, both positive; directly compare the formulas at the two ends using $`|U|/M\asymp X^{-2u-w}`$ on the inner circle. The factor $`|Q_j|`$ does not increase. Thus Cauchy on a still smaller disk of comparable radius gives far-group coefficient loss at most $`ku-jw-n\beta_2`$, where the certificate conservatively uses $`\beta_2=\beta_{2,0}-4(u-w)`$.

Let $`x,y`$ be the fractions of nearest and far-group principal columns, $`t=1-x-y`$. A principal part for group size $`r_i`$ lies in a nested space of dimension $`r_i(2n-1-\lfloor j/3\rfloor)`$ (if the pole order is nonpositive the principal part vanishes). Hence $`\sum n\ge k_i^2/(4r_i)+\tfrac16\sum j-O(m)`$ for that group. Nearest and far groups have sizes 1 and 2. Put $`\theta_1=E/3+\beta_1/6`$, $`\theta_2=w+\beta_2/6`$. The same degree/index rearrangement as for split pairs gives leading margin
```math
 2z-p_*-\rho t^2-s(2x-x^2/2)-u((2-x)y-y^2/2)
 +\theta_1x^2/2+\theta_2y^2/2+\min(\theta_1,\theta_2)xy
 +\beta_1x^2/4+\beta_2y^2/8 .
```
The smaller index weight exceeds $`\rho`$ on certified boxes. When the nearest pole is stage-width the loss term $`s(2x-x^2/2)`$ at $`s=z`$ agrees with deleting the highest degrees, so the same expression applies. The two farther poles' Cauchy radius has a strict power gap from the observation scale.

## Exact covering certificate

The [checker](check_cap_530_uneven_cover.js) starts with one box containing the stated polytope, then bisects boxes and optionally tightens them using its seven affine inequalities. All integer bounds use denominator $`12{,}000{,}000`$; each rounding is outward. The inequalities are exactly those displayed above (including the ordering), and the bound $`(h,z,s,u,w)`$ is tightened only by minimizing the other summands over the box. The box geometry uses safe small integer operations. Heuristic floating scores may choose the order of attempts, but **each accepted box is verified in exact BigInt arithmetic at all 32 vertices** in the outward-rounded box. For a fixed pole method and fixed $`x,y`$ the determinant margin is concave in box coordinates: both contour exponents' maxima enter as $`-\rho(1-x-y)^2`$, and the losses have the same concavity properties as in the earlier proofs. In kind 5 this statement means the single variable $`\rho`$ of its formula enters in that way; the two individual pole exponents enter affinely. The affine and convex-envelope admissibility tests are also certified on the whole box by vertex inequalities (the requisite large-circle inequalities for kinds 1–3 follow directly from their chosen $`\rho`$'s). The exact verifier minimizes the quadratic over the simplex by including vertices, valid edge stationary points, and valid interior stationary points. A singular stationary set, if any, either reaches an edge or the quadratic is constant, so this also covers degeneracy. Univariate modes use the lower bound from the unrestricted real minimum.

There are 2,345 visited boxes, 1,173 accepted leaves, maximum depth 18, and no uncovered boxes. The candidate replay has minimum positive floating diagnostic about $`2.8\cdot10^{-6}`$; only strict exact positivity at every verified vertex is used. Finitely many leaves and compactness provide a uniform positive power margin, so the fixed degree and truncation may be chosen uniformly. As in the preceding caps, a strictly positive determinant margin gives a second relation linear in the cofactor and bounded intersection with the quadratic. Boundedly many descendants are reclassified at their own centers and scales. Together with the stopping determinant this proves the claimed point bound for this cap.

The two lower caps, for smaller $`h`$, use different jet bounds and are not certified by this cover.
