# Sobolev regularity and geodesics for the relaxed conformal problem

OpenAI Codex and Cinna Davis, 27 December 2026

The smooth extremum argument at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/FLOW.md> leaves open the behavior of singular limiting metrics. Here we obtain a weak derivative of the minimizing conformal density and a transport equation for a measure on its shortest loops. This does not give the sharp bound in <https://github.com/1337isnot1337/solved-conjectures/issues/3035>.

Let $`(N,g_0)`$ be a smooth closed connected nonorientable surface. All unmarked distances, arclengths, unit vectors, derivatives and area measures use $`g_0`$. Call a smooth positive density $`r`$ admissible if $`\int_\gamma r\,ds\ge1`$ for every rectifiable orientation-reversing loop. Put

```math
 A=\inf_{r\ {\mathrm{admissible}}} \int_N r^2\,dA_0 .
```

This is the reciprocal of the supremum of the squared one-sided systole divided by area in the conformal class. Minimization in the $`L^2`$ closure of the admissible set has a unique solution $`\rho`$ by convexity. Take a nonnegative Borel representative.

**Theorem.** The following properties hold.

1. $`0\lt A\lt\infty`$ and $`\rho\in W^{1,2}(N)`$.
2. There is a probability $`P`$ on rectifiable orientation-reversing loops with

```math
 \int \left(\int_\gamma u\,ds\right)dP(\gamma)
   =\frac1A\int_N u\rho\,dA_0 \tag{1}
```

for every nonnegative Borel $`u`$. Almost every loop is simple, has $`\rho`$-length one, and in background arclength has a $`C^1`$ regular parametrization with absolutely continuous velocity $`v`$. The restriction of $`\rho`$ to this loop has a strictly positive absolutely continuous representative $`r_\gamma`$. Along almost every such loop,

```math
 (r_\gamma)'=d\rho(v),\qquad
 \nabla_s(r_\gamma v)=\nabla\rho \quad\text{almost everywhere}. \tag{2}
```

3. Take $`P`$ symmetric under reversal. Let $`\mu_x`$ be the conditional law of the unit tangent at $`x`$ for the arclength measure in (1). In a conformal coordinate $`x+iy`$ with $`g_0=e^{2\lambda}(dx^2+dy^2)`$ write $`\sigma=e^\lambda\rho`$, $`e=(\cos\theta,\sin\theta)`$, $`e^\perp=(-\sin\theta,\cos\theta)`$. Then

```math
 \int\int
 \left(\sigma\, e\cdot\nabla a+
  (e^\perp\cdot\nabla\sigma)\,\partial_\theta a\right)
 \,d\mu_x(\theta)\,dx\,dy=0 \tag{3}
```

for every compactly supported smooth angular test $`a=a(x,y,\theta)`$. Here $`x`$ in $`\mu_x`$ denotes the base point, and these gradients are Euclidean. Fibers on the set $`\sigma=0`$ can be filled by any even probability, since the gradient is zero there almost everywhere.

The conformal density is a limit in $`L^2`$. The assertions about its restrictions are almost sure assertions under (1). We do not assume pointwise admissibility of an arbitrary representative.

## 1. Positivity and the derivative bound

A sufficiently large constant is admissible by positive injectivity radius. For a lower bound use a smooth embedded one-sided circle and its Möbius tubular neighborhood. In coordinates $`(t,y)`$ with $`(t+1,y)\sim(t,-y)`$, average the loops

```math
 y=b\cos(\pi t)+c\sin(\pi t),\qquad 0\le t\le1,
```

over a uniform small parameter disk in $`(b,c)`$. Their speeds are bounded and at fixed $`t`$ the transverse coordinate has a uniformly bounded density. Thus the mean length against any admissible $`r`$ is at most $`C\int_N r\,dA_0`$ and is at least one. Cauchy–Schwarz gives $`A>0`$.

Fix a smooth vector field $`W`$ on $`N`$ and write $`F_t`$ for its flow. For each unit $`v`$,

```math
 |dF_{\pm t}(v)|=1\pm t\langle\nabla_v W,v\rangle+O(t^2)
```

uniformly on the bundle. Put $`r_\pm=r\circ F_{\pm t}`$, $`m=(r_++r_-)/2`$, $`d=(r_+-r_-)/2`$. The average of the two pullback lengths has density in direction $`v`$ bounded above by

```math
 q=(1+Ct^2)m+C|t|\,|d|.
```

Indeed its first-order term is $`t d\langle\nabla_v W,v\rangle`$. If $`r`$ is admissible, $`q`$ has integral at least one along every loop in the defining family, since both images are in the family. It is continuous and can be uniformly approximated from above by smooth positive densities. By passing from a minimizing sequence to $`r=\rho`$ in $`L^2`$, we get $`A\le\|q\|_2^2`$ for this choice as well.

The average of the Jacobians of $`F_t`$ and $`F_{-t}`$ is $`1+O(t^2)`$. Consequently

```math
 \|m\|_2^2+\|d\|_2^2
 =\tfrac12(\|r_+\|_2^2+\|r_-\|_2^2)\le (1+C't^2)A .
```

Expanding $`\|q\|_2^2`$ and absorbing the mixed term by Young's inequality gives $`A\le\|m\|_2^2+\tfrac12\|d\|_2^2+C''t^2 A`$ for small $`t`$. Hence $`\|\rho\circ F_t-\rho\circ F_{-t}\|_2\le C_W |t|\sqrt A`$. These bounded symmetric difference quotients converge distributionally to the derivative along $`W`$ after division by $`2t`$. Taking fields equal to coordinate vectors on a finite covering by smaller charts proves the first assertion.

## 2. Obtaining an exact family of loops

For a loop let its occupation measure be arclength with multiplicity on $`N`$. Take the weak-star closed convex hull of these measures in the dual of $`C(N)`$, using only rectifiable orientation-reversing loops. It meets the weak-star compact set of measures with $`L^2`$ densities of norm at most $`1/\sqrt A`$. Otherwise strict separation gives a continuous $`f`$ with

```math
 \inf_\gamma\int_\gamma f\,ds>\|f\|_2/\sqrt A .
```

Replacing $`f`$ by its positive part, then taking a smooth positive majorant uniformly close to that part, preserves strictness. Dividing by the infimum would contradict the definition of $`A`$.

Let $`m_0`$ be a density in the intersection. It is nonnegative, and $`\int r m_0\,dA_0\ge1`$ for admissible $`r`$. Pass to $`\rho`$ and apply Cauchy–Schwarz. Equality forces $`m_0=\rho/A`$.

Approximate this measure by finite convex combinations of occupations. A sequence suffices since testing against one bounds the masses and $`C(N)`$ is separable. Regard each combination as a probability on the uniform space of continuous loops on the unit time interval with endpoints identified, using parametrizations proportional to arclength. The mean lengths are bounded. Markov's inequality and compactness of sets with bounded Lipschitz constant give tightness, so a subsequence converges weakly to a probability $`P`$. The orientation character is locally constant for uniform convergence, and the same compact sets show that almost every limiting loop is Lipschitz.

For each continuous nonnegative $`u`$ the weighted length is lower semicontinuous. Indeed it is the supremum over partitions of sums of the distance between successive points times the minimum of $`u`$ on the intervening parametrized subarc. Thus the mean occupation of $`P`$ is at most $`m_0\,dA_0`$. If its density is $`m_1`$, then $`1\le\int r m_1\,dA_0`$ for every admissible $`r`$. The same equality argument forces $`m_1=m_0`$. This proves (1), and averaging with reversal preserves it. Push the probability forward by reparametrizing each loop proportionally to arclength on the unit interval, ignoring constant pieces. This leaves the occupation measure unchanged and we continue to call the result $`P`$. The accumulated length and its generalized inverse are measurable by rational partitions and level comparisons.

Take a smooth admissible sequence converging to $`\rho`$ in $`L^2`$. By (1) a subsequence converges to $`\rho`$ in $`L^1(ds)`$ along almost every curve. Thus almost surely the $`\rho`$-length is at least one and every orientation-reversing closed subarc has the same lower bound, since the same $`L^1`$ convergence works on all subarcs. The mean $`\rho`$-length equals one by (1), and almost every curve spends zero arclength on $`\{\rho=0\}`$. Therefore almost surely the length is exactly one and the arclength loop is simple. A proper repeated point would split off a one-sided subloop and leave a subarc of strictly positive weighted length.

## 3. Traces and the first variation

Use a new sequence of smooth functions converging to $`\rho`$ in $`W^{1,2}`$. By (1) and Cauchy–Schwarz a subsequence converges together with the gradients in $`L^1(ds)`$ on almost every curve. Differentiation along the curve gives the first equation of (2) with an absolutely continuous representative $`r_\gamma`$. Moreover

```math
 \mathbb E_P\int_\gamma
     \frac{|\nabla\rho|}{\rho}\,\mathbf{1}_{\{\rho>0\}}\,ds
 \le A^{-1}\int_N|\nabla\rho|\,dA_0\lt\infty ,
```

with the integrand set to zero where $`\rho=0`$. Thus $`r_\gamma`$ cannot vanish even at a single point. On each positive component the variation of its logarithm is finite, which precludes a zero endpoint. There is a positive point since its integral is one.

For any fixed smooth field $`W`$ and time $`t`$, the arclength occupations after applying $`F_t`$ have mean bounded by a measure with $`L^2`$ density, by (1) and smooth change of variables. It follows by approximation with admissible densities that for almost every original curve

```math
 I_\gamma(t)=\int_\gamma (\rho\circ F_t)|dF_t(v)|\,ds\ \ge1.
```

At time zero this is equality. The difference quotient at zero converges in $`L^1(P)`$ to

```math
 \int_\gamma \big(d\rho(W)+r_\gamma\langle\nabla_v W,v\rangle\big)\,ds. \tag{4}
```

Indeed $`(\rho\circ F_t-\rho)/t\to d\rho(W)`$ in $`L^2(N)`$, by smooth approximation and integration along the flow with uniformly bounded Jacobians. Now use (1) and the uniform first-order formula for $`dF_t`$. The two signs of $`t`$ force (4) to vanish almost surely. Take countably many fields dense in the $`C^1`$ norm to obtain the conclusion simultaneously for all smooth fields on a common full-measure set of curves.

To deduce the vector equation in (2), work in a coordinate disk, choose a smooth frame vector $`E`$ and use $`W=\varphi E`$ in (4). With

```math
 q=r_\gamma\langle v,E\rangle,\qquad
 f=d\rho(E)+r_\gamma\langle\nabla_v E,v\rangle
```

we get $`\int(q\,(\varphi\circ\gamma)'+f\,\varphi\circ\gamma)\,ds=0`$. Locally on the embedded arc, subtract from $`q`$ an absolutely continuous primitive of $`f`$. The remaining coefficient multiplies the oriented arc to give a divergence-free vector measure there, so it is constant almost everywhere on that arc.

Here is a justification of this last fact which does not require initial smoothness of the arc. Choose a simply connected planar neighborhood meeting the loop in one arc separating it into two connected open sides, using local Jordan–Schoenflies coordinates. In the smooth planar chart any divergence-free vector measure supported on the arc is a rotated distributional gradient by the Poincaré lemma. Its primitive is locally integrable, since a distribution whose first derivatives are measures is locally of bounded variation up to a constant. This follows also by smoothing on smaller balls, subtracting the means and using the variation bound and compactness in $`L^1`$ there. The primitive is constant on each side, and the rectifiable arc has planar area zero. Thus the vector measures in question form a space of dimension at most one, generated by the nonzero oriented arc measure. Simplicity gives the asserted constancy of the coefficient.

It follows that $`q'=f`$ along each such arc. For a full frame these identities give an absolutely continuous representative of $`r_\gamma v`$ in coordinates and exactly the covariant equation in (2). Since $`r_\gamma`$ is continuous and strictly positive on the compact loop, $`v`$ is absolutely continuous as well. Integration gives the regular $`C^1`$ parametrization.

## 4. A transport equation on the smooth background

In a conformal coordinate the first variation (4) is the Euclidean first variation with density $`\sigma`$. In fact the factor $`e^\lambda`$ converts background arclength to Euclidean arclength with this new density in the weighted length. With Euclidean arclength $`l`$ the equations just proved give

```math
 \frac{d}{dl}(\sigma e)=\nabla\sigma,\qquad
 \frac{d\theta}{dl}=\frac{e^\perp\cdot\nabla\sigma}{\sigma}.
```

For the first identity one can repeat (4) using the Euclidean coordinate frame. The positive representative of $`\sigma`$ along a typical curve justifies the division. Integrate the total derivative of $`a`$ around such a loop and average. By (1), the occupation in Euclidean arclength is $`\sigma\,dx\,dy/A`$, with the same conditional direction probabilities. The angle term is integrable after averaging because $`|\nabla\sigma|`$ is locally integrable. This gives (3).

For example, let $`m_j(x)=\int e^{ij\theta}\,d\mu_x(\theta)`$. With $`\partial=(\partial_x-i\partial_y)/2`$, testing (3) at frequency $`j`$ yields

```math
 \partial(\sigma m_{j+1})+\bar\partial(\sigma m_{j-1})
 =j(-m_{j+1}\partial\sigma+m_{j-1}\bar\partial\sigma).
```

In particular $`\partial(\sigma^2 m_2)=0`$. Indeed $`m_0=1`$ gives $`\partial(\sigma m_2)=-m_2\partial\sigma`$, and one may multiply by $`\sigma`$ in the weak product rule by smooth $`W^{1,2}`$ approximation. This weak equation alone does not justify differentiating the geodesic flow in its initial conditions. The transverse Jacobi argument for smooth metrics still requires further work.

A separate OpenAI Codex session checked this written proof. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/REVIEW.md>. There is no Lean verification.
