# When the two minimum weights sum to one

Use the [weights and partner maps](README.md). Assume $`a+b=1`$. Then the first fractional weights must be $`x=a`$ and $`y=b`$, with $`a\lt1/2\lt b`$.

## The larger first weight

Fix label d on the second die, of weight b, and map the labels of the first die to their partner labels on that die. There is a collision because the map misses $`\max S`$. Let the two input weights be r and s and the output weight w. Equation (1) with the dice exchanged gives

```math
w=r+s-2brs\lt r+s-rs\le1.
```

We claim that

```math
1-bM\lt M^2. \tag{3}
```

Suppose instead that $`1-bM\ge M^2`$. The inputs have distinct weights. If both are fractional, the partners on the second die have distinct weights as well, so at least one such partner weight is fractional. If one input is a unit, the partner on the second die corresponding to the fractional input must be fractional. Otherwise it would give a unit product with the unit input at the cross sum, where another positive term also occurs.

Thus some fractional input, say r, has a fractional partner weight on the second die, say c. Since w is fractional,

```math
M^2\ge wc=1-br\ge1-bM\ge M^2.
```

It follows that $`w=r=c=M`$. The collision equation now gives $`s(1-2bM)=0`$, impossible since s is positive and a product of weights cannot be one half. This proves (3).

Using $`a+b=1`$ and $`M=1-ab`$ gives

```math
1-bM-M^2=b(a-bM),\qquad b-M^2=a(bM-a).
```

Consequently $`b>M^2>9/16`$, so $`a\lt7/16`$.

## Following paths from unit labels

Now fix label d on the **first** die. Every partner product is at least $`1-a=b>M^2`$. If its second label h is fractional, its first label must be a unit. Thus whenever the map takes j to a fractional label h, the new weight is

```math
b_h=1-a b_j.
```

From each label of V follow the map until the next visit to V, taking at least one step. Each such path terminates. Otherwise its successive weights would be the infinitely many distinct values

```math
w_n=1-a+a^2-\cdots+(-a)^n
=\frac{1-(-a)^{n+1}}{1+a},\qquad n\ge0,
```

where $`w_0=1`$.

The resulting map from V to V misses $`\max T`$. Two paths from distinct starts therefore have the same final label. They have distinct penultimate labels. Indeed every fractional label has at most one preimage, since two would require identical first-die partner weights of one, contrary to the collision rule. Hence tracing back from a common fractional penultimate label would give the same start. A unit penultimate label would itself be the start.

The two penultimate weights are $`w_m,w_n`$. Neither is one, since for any positive weight s the collision with one would give $`1+s-2as>1`$. They are distinct. Take $`1\le m\lt n`$. The collision gives

```math
w_m+w_n-2aw_mw_n=1.
```

## The polynomial obstruction

Put $`z=-a`$ and multiply the last equation by $`(1-z)^2`$. This shows that $`-a`$ is a root of

```math
L(z)=1+2z-z^2-(1+z)(z^{m+1}+z^{n+1})+2z^{m+n+3}.
```

The sum of squared coefficients is at most 18. Without overlaps the sum is 14. An overlap at degree two when $`m=1`$ adds two, and an overlap when $`n=m+1`$ adds two more. There are no other overlaps.

For a polynomial with leading coefficient c and roots $`\rho_i`$ counted with multiplicity, its Mahler measure $`|c|\prod_i\max(1,|\rho_i|)`$ is at most the square root of the sum of squared coefficient moduli. Indeed replace each factor $`z-\rho_i`$ for $`|\rho_i|>1`$ by $`1-\overline{\rho_i}z`$. The modulus on the unit circle is unchanged, so Parseval preserves that sum. The new leading coefficient has modulus equal to the measure.

Since $`-a`$ is a nonzero algebraic integer, the product of the moduli of all its conjugates is at least one. All are roots of L. The one of modulus a is below one, so the leading coefficient two gives

```math
\sqrt{18}\ge 2\prod_{L(\rho)=0}\max(1,|\rho|)
\ge \frac2a>\frac{32}{7}>\sqrt{18}.
```

This contradiction eliminates equality of the sum of the minima with one.

[The strict case](count.md) · [Main proof](README.md)
