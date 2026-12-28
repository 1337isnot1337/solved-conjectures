**exterior.** The set is $`\{z\in\mathbb C:|z|>1\}`$, excluding the unit circle.

**Normalized.** For $`f:\mathbb C\to\mathbb C`$, $`f`$ is complex differentiable and injective on $`D=\{z\in\mathbb C:|z|>1\}`$ and there exists $`c\in\mathbb C`$ such that for every real $`\varepsilon>0`$ some real $`R`$ satisfies $`|f(z)-z-c|<\varepsilon`$ for every complex $`z`$ with $`|z|>R`$. The radius need not be positive and $`c`$ may be zero. No regularity or injectivity on $`|z|\le1`$ is required.

**pre.** For any $`f:\mathbb C\to\mathbb C`$ and complex $`z`$, the value is $`f''(z)/f'(z)`$ using iterated complex derivatives. Each derivative takes value zero where it fails to exist, and division by zero gives zero.

**schwarz.** For any $`f:\mathbb C\to\mathbb C`$ and complex $`z`$, set $`P(w)=f''(w)/f'(w)`$ for all complex $`w`$. The value is $`P'(z)-P(z)^2/2`$, with complex derivatives assigned zero wherever absent and division by zero giving zero. No differentiability or nonvanishing assumption is imposed.

**stripMap.** For every complex $`z`$, the value is $`L(z)=\mathop{\mathrm{Log}}((z+1)/(z-1))`$ with the principal complex logarithm, taking $`\mathop{\mathrm{Log}}(0)=0`$ and division by zero as zero. In particular both $`z=1`$ and $`z=-1`$ give zero.

**limitMap.** For every complex $`z`$, the value is $`2/L(z)`$ where $`L(z)=\mathop{\mathrm{Log}}((z+1)/(z-1))`$ with the principal complex logarithm, taking $`\mathop{\mathrm{Log}}(0)=0`$ and division by zero as zero. A zero denominator gives zero, including at $`z=\pm1`$.

**approximant.** For any natural $`n`$ and complex $`z`$, define $`L(z)=\mathop{\mathrm{Log}}((z+1)/(z-1))`$ with the principal complex logarithm, taking $`\mathop{\mathrm{Log}}(0)=0`$ and division by zero as zero. Set $`b=2\pi i`$, $`\alpha_n=b/(n+b)`$ and $`A_n(z)=2\alpha_n/(\exp(\alpha_n L(z))-1)`$. The returned value is $`A_n(z)`$, including $`n=0`$ where $`\alpha_0=1`$. A vanishing exponential difference gives zero, in particular at $`z=\pm1`$.
