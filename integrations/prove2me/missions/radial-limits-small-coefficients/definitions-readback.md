The disc is the set of complex numbers $`z`$ with $`|z|<1`$, excluding its boundary.

For every real $`t`$, the arc map takes $`t`$ to $`e^{\mathrm i t}`$, with no restriction to a single period.

A function $`\omega:\mathbb R\to\mathbb R`$ is a gauge if $`\omega(t)>0`$ for every $`t>0`$, it is nondecreasing on $`(0,\infty)`$ and $`\lim_{t\downarrow0}\omega(t)=0`$. Values at $`t\le0`$ are unrestricted.

A function $`M:\mathbb R\to\mathbb R`$ is a majorant if it is positive and nondecreasing on $`[0,1)`$ and for every real $`A`$ there exists $`t\in[0,1)`$ with $`M(t)>A`$. Values outside this interval, including $`M(1)`$, are unrestricted.

For arbitrary $`\omega,M:\mathbb R\to\mathbb R`$ and $`f:\mathbb C\to\mathbb C`$, the control condition means $`f`$ is complex differentiable for $`|z|<1`$, satisfies $`|f(z)|\le M(|z|)`$ there, and admits a single sequence $`(a_n)_{n\ge0}`$ of complex numbers such that $`\sum_{n=0}^\infty a_nz^n`$ sums to $`f(z)`$ for every $`|z|<1`$ and $`\sum_{n=0}^\infty |a_n|^2\omega(|a_n|)`$ is summable. Zero coefficients contribute zero regardless of $`\omega(0)`$. No positivity or monotonicity hypotheses on $`\omega,M`$ are imposed in this definition.
