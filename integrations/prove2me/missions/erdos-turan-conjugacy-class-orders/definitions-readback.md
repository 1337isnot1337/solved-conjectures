# D1 · Cutoff and coverage

For each natural number $`n`$ (including zero) and every real number $`x`$, put $`L=\log n`$, with $`n`$ viewed as a real number. The real number `primePowerCutoff n x` is

```math
C(n,x)=\frac{2\pi}{\sqrt{6}}\,\frac{\sqrt n}{L}
          \left(1+\frac{5\log L-x}{L}\right).
```

The logarithms are natural and the square roots are nonnegative. In these real operations $`\log 0=0`$ and division by zero gives zero. For both $`n=0`$ and $`n=1`$, $`L=0`$ and $`C(n,x)=0`$ for every $`x`$.

For any such $`n,x`$ and any partition $`\mu`$ of $`n`$ into a multiset of positive integers summing to $`n`$, let $`M(\mu)`$ be the least common multiple of all its parts. The empty partition of zero has $`M=1`$.

`CoversPrimePowers x μ` holds exactly when, for every pair of natural numbers $`p,r`$, if $`p`$ is prime, $`r\ge 1`$, and $`p^r\le C(n,x)`$, then $`p^r`$ divides $`M(\mu)`$. The power is formed in the natural numbers and compared as a real number to the cutoff. Divisibility is in the natural numbers. The comparison includes equality, and the exponent range includes $`r=1`$ and excludes $`r=0`$. If $`C(n,x)<2`$, including at $`n=0,1`$, the condition holds vacuously for every partition. At $`C(n,x)=2`$ it requires precisely that $`2`$ divide $`M(\mu)`$.
