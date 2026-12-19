# Normalization and at most two active variables

We use the congruence and the convention about repeated variables in [Theorem A](criterion.md). These elementary cases complete its applicability to the original input. For the homogeneous two-variable antecedents see [the source notes](criterion-sources.md).

## Normalization

Discard zero coefficients. If none remain, a nonzero constant allows the full group at any modulus greater than its absolute value. For zero constant every nonempty set contains a solution, so the maximum is zero. Otherwise put $`g=\gcd(|a_1|,\ldots,|a_t|)`$. If $g$ does not divide $b$, the whole group at modulus $g$ is free. When $g$ divides $b$, divide through by $g$.

This last step preserves both the supremum and attainment when all moduli are allowed. A free set modulo $m$ for the original equation is free for the reduced one at the same modulus, by multiplication by $g$. In the other direction pull a reduced free set modulo $m$ back to modulus $gm$. Any original solution there could be divided through by $g$ to give a reduced solution modulo $m$.

For a primitive equation a periodic set of integers contains an exact solution if and only if its residues in a period contain a solution to the congruence. Indeed an error of a multiple of the period can be corrected by shifting the variables by multiples of the period, using Bézout's identity. Thus one can freely change to a multiple of a period.

If $b$ and the coefficient sum are both zero, any single element gives a solution by repetition. This case lies outside Ruzsa's noninvariant problem. For a single nonzero coefficient after normalization, precisely one residue is forbidden at every modulus, so $\rho=1$ without attainment.

## Two variables

Write the reduced equation as $`a x+d y=b`$, with $`1\le u=|a|\le v=|d|`$ and $`\gcd(u,v)=1`$.

* For $u=v=1$, multiply by a sign to obtain $`x-y=c`$ or $`x+y=c`$. In the difference case $c=0$ gives maximum zero. For nonzero $c$ the bound $1/2$ follows from disjointness from the translate by $c$ and is attained modulo $2|c|$.
* For $`x+y=c`$, take one point from each two-cycle of $`x\mapsto c-x`$ and exclude all fixed points. The supremum is $1/2$, attained exactly when $c$ is odd. For even $c$ there is always a fixed point and there are at most two, so the supremum is approached.
* For $v\gt1$ the answer is $`\rho=v/(v+1)`$, never attained.

To prove the last assertion put $s=a+d$, which is nonzero and coprime to $uv$. Let $`\nu_v(z)`$ be the largest $j$ with $`v^j\mid z`$ for $z\ne0$. Composite bases are allowed. Group the integers by

```math
 j=\nu_v(sx-b),\qquad i=\nu_u(sx-b)\quad\text{if }u\gt1.
```

The possible point $sx=b$ has density zero and is forbidden. By the Chinese remainder theorem a layer has density

```math
 (1-1/v)v^{-j}\,(1-1/u)u^{-i},
```

omitting the last two factors when $u=1$. These densities sum to one and the tails of large indices have vanishing density by divisibility.

Pair every layer with odd $j$ to the layer with $j-1$ and, if applicable, $i+1$. Indeed, $`y=(b-a x)/d`$ is integral on the first layer, with

```math
 d(sy-b)=-a(sx-b).
```

The coprimalities show this maps the layer bijectively onto its partner, using $`x=(b-dy)/a`$ for the inverse. This affine bijection preserves relative proportions of periodic subsets in the paired layers. For example, on $`d\mid sx-b`$ write $x=x_0+v z$ so that $y=y_0\pm u z$ and count both in a common period of $z$.

In a periodic free set the two relative proportions therefore sum to at most one. The even layer has $v/u\gt1$ times the mass of its odd partner. Every odd layer is paired once and the unpaired layers are even. The sharp upper bound is consequently the mass of the even layers,

```math
 (1-1/v)\sum_{j\ge0,\ j\ \mathrm{even}}v^{-j}=\frac{v}{v+1}.
```

A finite union of the conditions $`\nu_v(sx-b)=j`$ for even $j$ gives periodic free sets approaching this bound, since a solution would change the $v$-index by one.

Equality requires full occupancy of every even layer and none of every odd layer. For a periodic set these are pointwise statements on the layers, since a nonempty periodic discrepancy has positive density. For any proposed period $m$, write $m=m_0m_1$ with all prime factors of $m_0$ dividing $v$ and $m_1$ coprime to $v$. Fix a residue modulo $m$ satisfying $`sx\equiv b\pmod{m_0}`$. For every sufficiently large $j$, this same residue contains integers with $`sx-b\equiv v^j\pmod{v^{j+1}}`$, by the Chinese remainder theorem. It thus contains both parities of the index, a contradiction.
