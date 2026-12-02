# A singular circle limit must have full dimension

**Erdős #217, issue #1188. Partial obstruction.** An atomless circle-supported weak limit must, after quotient by its exact rotation periods, satisfy a strong small-arc condition unless it already has bounded density. In the unbounded case let $`M(s)`$ be the largest mass of any arc of angular length $`s`$ in that quotient. Then $`M(as)/M(s)\to a`$ for every fixed $`a>0`$, and $`M(s)=O_\beta(s^\beta)`$ for every $`0<\beta<1`$. The condition excludes every atomless singular circle law that gives positive mass to a set of Hausdorff dimension strictly below one, not just the digit models in the previous checkpoint.

## Reduce to a quotient without periods

For an atomless circle law $`\mu`$, write $`C(t)`$ for its overlap with its rotation through $`t`$ and $`\lambda`$ for its signed difference law. By the [arbitrary-measure rank-prefix inequality](circular-singular-dichotomy.md), $`\lambda\{C\le a\}\le a^2`$. The exact period group $`H=\{C=1\}`$ is finite unless $`\mu`$ is uniform on the whole circle. If it has order $`m`$, project by $`x\mapsto mx\bmod1`$, and denote the resulting law by $`\nu`$. Invariance under $`H`$ makes $`\mu`$ the uniform lift of $`\nu`$ on the $`m`$ preimages of each quotient point. Greatest common submeasures commute with this lift: lifting gives a lower bound on common mass, and projection gives the reverse bound. The difference law also projects to that of $`\nu`$. Therefore $`\nu`$ satisfies the same sublevel inequality, and its period group is trivial. From here use unit circumference in the quotient, and use $`C`$ for the quotient cap.

## Maximal arc mass controls the high rank tail

Let $`M(s)=\sup_x\nu((x,x+s])`$ and $`Q(s)=\Pr(\mathop{\mathrm{dist}}(X,Y)<s)`$, where $`X,Y`$ are independent of law $`\nu`$. For $`0<t<1/2`$, comparison of an arbitrary arc with its translate by $`t`$ gives
```math
                  1-C(t)\ \ge\ M(t)-t.                     \tag{1}
```
In detail, let $`q_t(x)=\nu((x-t,x])`$. For a positively oriented arc $`(a,b]`$, its mass minus the mass under $`T_t\nu`$ is $`q_t(b)-q_t(a)`$, by the endpoint identity for indicators, including when the endpoint windows overlap. Thus total variation dominates the oscillation of $`q_t`$. Its maximum is $`M(t)`$ and its mean under uniform $`x`$ is $`t`$, so its minimum is at most $`t`$. Atomlessness gives continuity of $`q_t`$, but the argument also works with suprema and infima. If the maximizing and minimizing endpoints coincide then the claimed bound is zero.

For $`0<s<1/2`$, let $`t_s\in[s,1/2]`$ attain $`c(s)=\max_{s\le t\le 1/2}C(t)`$, which exists by upper semicontinuity. Evenness and the sublevel inequality give $`1-c(s)^2\le Q(s)`$, and $`Q(s)\to0`$ by atomlessness. Consequently $`c(s)\to1`$, and $`t_s\to0`$ by upper semicontinuity and the trivial period group.

If $`\nu`$ has no essentially bounded density, then $`M(t)/t\to\infty`$. Indeed a sequence $`t_i\downarrow0`$ with $`M(t_i)\le B t_i`$ would allow any fixed arc of length $`\ell`$ to be covered by at most $`\lceil \ell/t_i\rceil`$ arcs of length $`t_i`$, bounding its mass by $`B\ell`$ in the limit. By extension from intervals this would give a density bounded by $`B`$. Apply (1) at $`t_s`$: monotonicity of $`M`$, $`t_s\ge s`$, and $`t_s=o(M(t_s))`$ show that
```math
 Q(s)\ \ge (1+c(s))(1-C(t_s))\ \ge (2-o(1))\,M(s).
```
The opposite bound $`Q(s)\le 2M(s)`$ follows by splitting the $`s`$-neighborhood of each $`X`$ into two arcs of length $`s`$. In particular both one-sided masses, divided by $`M(s)`$, converge to one in $`L^1(d\nu(X))`$: they are bounded by one and the sum of their averages tends to two. The near-maximal mass is attained around typical sample points, not just rare spikes.

## Scale growth and its consequence for dimension

The same $`s`$-neighborhood is contained in an arc of length $`2s`$, so $`Q(s)\le M(2s)\le 2M(s)`$. Thus $`M(2s)/M(s)\to2`$. For a fixed integer $`k`$, subadditivity from covering arcs gives $`M(ks)\le kM(s)`$. Write $`2^j=kq+r`$ with $`0\le r<k`$ and $`q>0`$. Then $`M(2^j s)\le qM(ks)+rM(s)`$; taking the lower limit and using the dyadic ratio $`j`$ times gives $`\liminf M(ks)/M(s)\ge k`$. Ratios for positive rationals follow by division, and monotone squeezing gives the ratio for every positive real $`a`$.

For each $`\beta<1`$, eventually $`M(2s)\ge2^\beta M(s)`$. Iterating up to a fixed small scale gives $`M(s)\le C_\beta s^\beta`$. Therefore every set of Hausdorff dimension less than one has zero $`\nu`$-mass: choose $`\beta`$ strictly between its dimension and one, cover it by small arcs, and sum the mass estimates. The quotient map is Lipschitz, so the same conclusion holds for the original law. Bounded densities already satisfy it. In particular this proof also excludes laws with an unbounded density whose maximal interval masses have a power-law blowup $`M(s)/s\gtrsim s^{-\epsilon}`$ along small scales. It still allows slowly diverging $`M(s)/s`$ and does not exclude all singular measures of full Hausdorff dimension.

The argument uses only the limiting rank cap. It does not rule out uniform or positive bounded densities, and does not address the finite near-circle realizations or arbitrary planar limits.
