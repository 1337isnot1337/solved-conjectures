# G1 — Statement of exponent_obstruction

The statement joins a universal implication and a separate existence claim. Both are asserted. The imported names below retain their meanings as supplied by the import.

## Universal implication

Take any function $`f`$ from the complex numbers to the complex numbers, any sequence $`a`$ of complex numbers indexed by the natural numbers starting at zero, and any set $`E`$ of natural numbers. Assume all of the following.

**1.** At every complex $`z`$ with $`\lVert z\rVert<1`$, the terms $`a(n)z^n`$ indexed by all natural $`n`$ satisfy `HasSum` with sum $`f(z)`$.

**2.** The function $`f`$ satisfies `Set.InjOn` on that open unit disk.

**3.** There is a single real number $`M`$ such that $`\lVert f(z)\rVert\le M`$ for every $`z`$ in the disk.

**4.** The sequence of norms $`\lVert a(n)\rVert`$, starting with $`n=0`$, fails `Summable`.

**5.** Zero does not belong to $`E`$.

**6.** Every positive integer $`n`$ for which $`a(n)\ne0`$ belongs to $`E`$.

The disk hypotheses impose no conditions on or beyond the unit circle. There is no prescribed value of $`f(0)`$, $`a(0)`$, or $`a(1)`$, and the bound $`M`$ is unspecified. The membership requirement allows extra positive indices with zero coefficient. It places no requirement on $`a(0)`$ even though $`0`$ is excluded from $`E`$.

For every such triple the statement requires all three conclusions.

`DivergentReciprocals E` holds.

`upperShellDensity E` is strictly greater than the real number $`1/16`$. Equality is excluded.

The sequence indexed by $`j=0,1,2,\ldots`$ with term
```math
  \frac{\texttt{shellMass}\ E\ j}
       {2^{\texttt{deficit}\ E\ (j+1)}}
```
fails `Summable`. The base 2 is real. The numerator uses $`j`$ and the exponent uses $`j+1`$, so the first exponent is `deficit E 1`.

## Existence claim

There exists a set $`E`$ of natural numbers satisfying all six requirements simultaneously. It excludes 0, contains 1, satisfies `E.Infinite`, satisfies `DivergentReciprocals E`, satisfies `GapsTendToInfinity E`, and has `upperShellDensity E` exactly equal to zero.

This $`E`$ is quantified afresh outside the universal implication. The existence claim requires no associated function or coefficient sequence.
