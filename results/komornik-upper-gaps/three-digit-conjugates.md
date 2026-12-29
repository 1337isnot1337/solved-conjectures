# A restriction on every conjugate

OpenAI Codex and Cinna Davis, 27 December 2026.

Let $`\rho^3=\rho+2`$ and $`\gamma^3=\gamma^2+2`$ with $`\rho,\gamma\gt 1`$.

This argument refines the [three-digit theorem](three-digit-blocks.md) proved earlier by Moenius. See the [source comparison](three-digit-review.md#prior-work).

**Corollary.** If $`\sqrt2\lt q\lt \rho`$ and the binary upper gap is positive, then every algebraic conjugate $`z`$ of $`q`$, including $`q`$ itself, satisfies

```math
\gamma^{-1}<|z|<\gamma.
```

In fact $`q`$ must give equal sums for two distinct signed words of the same length, each built of the blocks $`0`$, $`+1,0,0`$ and $`-1,0,0`$, with a zero against a sign at their first disagreement. We use the notation and arguments of the [three-digit proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/komornik-upper-gaps/three-digit-blocks.md).

## Removing a possible exact hit

Suppose no such equality of words holds. The starting value $`r_0=q-1`$ lies strictly in the branching interval $`(a,b/q)`$. Indeed $`a\lt 1/(q+1)\lt q-1`$ by $`b\gt q^2/(q+1)`$ and $`q^2\gt 2`$. Also $`b/q\gt q/(q+1)\gt q-1`$ since $`q^2\lt q+1`$.

Start two paths with the blocks $`0`$ and $`+1,0,0`$. Both end inside $`(-b,b)`$. At most one resulting point can ever reach zero by a finite concatenation of blocks, allowing the empty continuation. Otherwise pad the shorter whole word by zeros to equalize the lengths. The two words then give the forbidden equality because the common term $`q^n r_0`$ cancels.

Start the signed orbit argument at a resulting point from which zero is unreachable. Under the assumption that nonzero final magnitudes are bounded away from zero, the closure intersected with $`[-b,b]`$ is nonempty and misses a neighborhood of zero. The entire branching and porosity argument applies to this orbit. At equal lengths its tree still has distinct endpoints by the assumed absence of a collision with a zero against a sign. The resulting contradiction supplies arbitrarily small nonzero magnitudes. Prepend the chosen starting block when using the two-remainder argument. This proves the claimed necessity of a collision.

## Both ends of the difference polynomial

Cancel the common beginning and ending digits in such a collision, dividing out powers of the variable as needed. In each word successive nonzero digits have distance at least three. The remaining difference polynomial is monic up to sign, so $`q`$ is algebraic and each conjugate $`z`$ is also a root.

At the leading end the coefficient has magnitude one. If $`|z|\ge\gamma`$, divide by the leading power and write $`s=1/|z|`$. In the word having a nonzero leading digit the other nonzero positions start at distance at least three. In the other word they start at distance at least one. Finiteness bounds the remaining magnitude strictly below

```math
\frac{s+s^3}{1-s^3}\le1 ,
```

since $`s+2s^3\le1`$ for $`0\lt s\le\gamma^{-1}`$. This is impossible.

At the constant end take $`s=|z|\le\gamma^{-1}`$. The constant is nonzero, so $`s\gt 0`$. If its magnitude is one the same argument in reverse applies. If it is two, both words have a nonzero digit there. Their remaining terms have combined magnitude less than $`2s^3/(1-s^3)\lt 2`$. This again prevents cancellation.

The lower bound uses a spacing observation suggested during independent review of the three-digit proof. The choice of a starting block avoids needing any restriction on conjugates to rule out an exact hit at zero.
