# The center and the outer arcs

Use the notation of the [shape test](PROOF.md) and suppose $`0\le nt\le A`$ for a fixed $`A`$. In particular $`H=o(n)`$. We verify its estimates with $`K=n`$ and $`u=1/n`$. The [short-hook estimate](TAILS.md) will be used only on a displaced arc.

## Variance and a small arc

Let $`P_j(q)=1+q+\cdots+q^{j-1}`$. The formula for $`F`$ is unchanged upon replacing each $`1-q^j`$ by $`P_j(q)`$, since the numbers of factors agree. A normalized factor

```math
 G_j(\theta)=P_j(re^{\mathrm i\theta})/P_j(r)
```

is the characteristic function of a variable supported on $`0,\ldots,j-1`$ whose point masses are at least $`e^{-A}/j`$. Consequently its variance $`v_j`$ satisfies

```math
 e^{-A}(j^2-1)/12\le v_j\le j^2.
```

For the lower bound minimize the expected squared distance to a constant and compare to the uniform law. Logarithmic differentiation of the quotient gives

```math
 V=\sum_{j=1}^n v_j-\sum_h m_h v_h\asymp_A n^3,
```

since the subtracted sum is at most $`nH^2=o(n^3)`$. For $`|\theta|\le1/(2n)`$ we have $`|G_j|\ge 1/2`$ by $`|G_j-1|\le j|\theta|`$. Its first three derivatives have absolute values at most $`j,j^2,j^3`$, respectively. Thus $`|(\log G_j)'''|\le Cj^3`$. Summing the bounds over all numerator and denominator factors gives $`O(n^4)`$. Taylor expansion, using the centering at $`k`$, proves (2) in the [main proof](PROOF.md).

## Intermediate arc

Fix the resulting small $`\delta\gt0`$. Set

```math
 \beta=(nH)^{-1/2}.
```

Then $`n\beta\to\infty`$ and $`H\beta\to0`$. Throughout $`|\theta|\le\beta`$ the denominator contributes at most $`\exp(o(n))`$ to the modulus of the normalized quotient. Indeed each $`|G_h|\ge1-H\beta`$. This bound also holds if the tilt is increased by any amount up to $`1/n`$.

For $`\delta/n\le|\theta|\le\beta`$ and $`j\ge n/2`$ we have $`|G_j|\le1-c_{A,\delta}`$ with $`c_{A,\delta}\gt0`$. To see this, the law contains a uniform component of weight $`e^{-A}`$. The absolute characteristic function of that component is

```math
 \frac{|\sin(j\theta/2)|}{j|\sin(\theta/2)|}.
```

It is bounded away from one because $`|\sin y|/y`$ has supremum strictly below one on $`y\ge\delta/4`$ and $`|\theta|/(2|\sin(\theta/2)|)\to1`$ uniformly here. All other numerator factors have modulus at most one. The integral over this arc is therefore exponentially small in $`n`$.

## Contour step

The integrand $`W(z)e^{-\mathrm i kz} F(re^{\mathrm i z})/F(r)`$ is entire and $`2\pi`$-periodic. In particular all apparent singularities of the hook quotient are removable. Move the two pieces $`\beta\le|\theta|\le\pi`$ up by $`\mathrm i/n`$, keeping the connectors at $`\pm\beta`$. The vertical integrals at $`\pm\pi`$ cancel. At height $`y\in[0,1/n]`$ use the normalized quotient with tilt $`s=t+y`$, multiplied in modulus by

```math
 e^{ky} F(e^{-s})/F(r)\le e^n
```

by coefficient positivity and $`k\le n^2`$. The factor $`W`$ stays bounded. We show that the normalized quotients on the connectors and translated arcs are at most $`\exp(-nL_n)`$ with $`L_n\to\infty`$, so this cost is harmless.

On either connector, the denominator estimate above still holds. For $`j\ge n/2`$ the normalized numerator factor at tilt $`s`$ is at most $`C_A/(n\beta)`$. Indeed the unnormalized geometric sum has modulus at most $`2/|1-e^{-s+\mathrm i\beta}|\le C/\beta`$ and its real normalizer is at least $`je^{-(A+1)}`$. The product over at least $`n/2`$ such factors gives the desired bound.

On the translated arcs, $`1/n\le s\le(A+1)/n`$. Write

```math
 R_h(s,\theta)=\log\frac{|1-e^{-sh+\mathrm i h\theta}|}{1-e^{-sh}}
   =\tfrac12\log\left(1+\frac{\sin^2(h\theta/2)}{\sinh^2(sh/2)}\right).
```

The logarithm of the modulus of the normalized quotient is

```math
 \sum_{j=1}^n R_j(s,\theta)-\sum_h m_hR_h(s,\theta).
```

The first sum is $`O(n)`$ by the [numerator bound](TAILS.md). For $`\beta\le|\theta|\le1/M`$ and $`h\le M`$ the ratio of absolute sine to hyperbolic sine in the formula is at least $`c_A n|\theta|\ge c_A n\beta\to\infty`$. For $`1/M\le|\theta|\le\pi`$ the [sine estimate](TAILS.md) gives at least $`cM`$ indices $`h\le M`$ with $`|\sin(h\theta/2)|\ge c`$, and for those the ratio is at least $`c_A n/M\to\infty`$. In either case the terms tending uniformly to infinity have total multiplicity at least a positive constant times $`M^2\asymp n`$. The subtracted sum divided by $`n`$ thus tends uniformly to infinity.

This settles the shifted integral and completes the estimate outside $`|\theta|\le\delta/n`$. The total error there is $`o(n^{-9/2})=o(\sigma^{-3})`$ as required.
