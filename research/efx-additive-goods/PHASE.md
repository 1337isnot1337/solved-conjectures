# The transition from envy-freeness to EFX for one exceptional good

Assume $`n\ge2`$ is fixed. In addition to $`m`$ ordinary goods with independent uniform $`[0,1]`$ values across agents and goods, one exceptional good is worth $`mz`$ to everyone.

**Theorem.** For fixed $`0\lt z\lt1/n`$, a complete envy-free and Pareto-optimal allocation exists with probability tending to one. For fixed $`z>1/n`$ even envy-freeness alone fails with probability tending to one, although EFX and Pareto optimality hold together with probability tending to one. In the window

```math
z=z_m=\frac1n+\frac{t}{\sqrt m},\qquad t\in\mathbb R\ \text{fixed},
```

the probabilities of envy-freeness and of envy-freeness with Pareto optimality have the **same** limit

```math
\Pr\!\left(\max_{1\le i\le n} Z_i>t\right),
```

where $`Z`$ is centered normal with coordinate variance $`1/(n^2(n^2-1))`$ and common pairwise correlation $`(n-2)(n+1)/((n-1)(n+2))`$. In particular the limit at $`t=0`$ for two agents is $`3/4`$. EFX with Pareto optimality still holds with probability tending to one throughout this window.

## Proof

Use the notation and the empirical allocation in the companion note on equality cases. An exceptional assignment is specified by its holder $`i`$. At $`z=1/n`$ the population weight with $`w_i=0`$ and all other coordinates $`1/(n-1)`$ gives every agent normalized total $`1/n`$. Indeed, the mean of the maximum of $`n-1`$ uniform variables is $`(n-1)/n`$. The directional optimality conditions therefore hold, giving the unique minimum. The same weight remains optimal for larger $`z`$. For smaller $`z`$ the exceptional owner must have positive weight. Otherwise all other weights would be equal by uniqueness and symmetry, contradicting optimality at the zero coordinate. The other agents have positive weights since they have zero exceptional loads.

For fixed $`z\lt1/n`$ every agent is active. The fairness proof in the companion note gives envy-freeness even before deletion and also gives Pareto optimality. For fixed $`z>1/n`$ every nonholder would need at least $`mz`$ for envy-freeness, whereas the total ordinary value that the other $`n-1`$ agents could collect is at most the sum of their per-good maxima. The strong law rules this out for each of the finitely many choices of holder. The EFX statement is the fixed-coefficient theorem.

Now let $`z=z_m`$. Write $`L_i`$ for the empirical minimum with exceptional holder $`i`$. At the limiting weight with $`w_i=0`$, the perturbation $`t/\sqrt m`$ in the load contributes nothing to the objective and changes its gradient by $`O(m^{-1/2})`$. The empirical minimizer still converges to the same population weight. The convexity estimate in the companion note therefore yields

```math
L_i=\frac1m\sum_{s=1}^m \frac{\max_{j\ne i} V_{js}}{n-1}+o_{\Pr}(m^{-1/2}).
```

Thus the vector with coordinates $`\sqrt m(L_i-1/n)`$ converges to $`Z`$ by the multivariate central limit theorem. To compute its parameters set $`k=n-1`$. A maximum of $`k`$ uniform variables has variance $`k/((k+1)^2(k+2))`$. For two maxima omitting distinct indices, condition on the maximum $`S`$ of the $`k-1`$ common variables, taking $`S=0`$ if $`k=1`$. The maxima are conditionally independent with conditional mean $`(1+S^2)/2`$. Their covariance is therefore

```math
\frac14\left(\frac{k-1}{k+3}-\frac{(k-1)^2}{(k+1)^2}\right)
=\frac{k-1}{(k+3)(k+1)^2}.
```

Dividing each maximum by $`k`$ gives the stated variance and correlation.

Select the holder $`i`$ maximizing $`L_i`$ and round the ordinary allocation as in the companion note. With probability tending to one the winning $`L_i`$ beats every other $`L_j`$ by more than $`m^{-2/3}`$ and differs from $`z_m`$ by more than $`m^{-2/3}`$ in absolute value. This uses nondegenerate pairwise differences and continuous marginal limits. A Pareto improvement cannot change the holder, since it must still give every agent normalized utility at least $`L_i-n/m`$. For fixed holder the empirical weighted-sum argument excludes any strict improvement.

If $`L_i\lt z_m`$, envy-freeness is impossible, since it would give every agent at least $`z_m`$ in normalized units. But the exceptional good stands alone. If $`L_i>z_m`$, the holder has at least $`m^{1/3}-n`$ ordinary goods and vanishing weight. The small winning set estimate gives the other agents strict preference for their own holdings over hers, with no deletion needed. In both cases comparisons toward nonholders hold without deletion. For $`n\ge3`$ this follows from the strictly positive limiting margins among the $`n-1`$ positive weights. For $`n=2`$ the holder's value for the other bundle is at most the mean of her entire ordinary sample, which is $`L_j+o_{\Pr}(m^{-1/2})`$ for the swapped holder $`j`$. The separated empirical maximum beats this by more than $`n/m`$ with probability tending to one, exactly as in the one-positive-weight case of the companion proof.

It follows that EFX and Pareto optimality coexist throughout the window with probability tending to one. Either envy-freeness event differs from $`\max_i L_i>z_m`$ by an event of probability tending to zero. This proves the limit.

OpenAI Codex developed this proof for Cinna Davis's project.

See the [empirical allocation and rounding argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/CRITICAL.md) and [source and review record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/AVERAGE-AUDIT.md).
