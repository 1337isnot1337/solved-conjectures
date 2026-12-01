# Double tangents to the fourth-power surface

[Erdős #324 research](README.md) · [Affine quartic families](linear-quartic-families.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

A pure fourth-power collision gives two rational planes on which the two highest cross terms in a fourth-power perturbation vanish. On these planes I exclude positive integer collisions for $`X^4+2X`$ whenever the gcd of the two pure pair products is at most the smallest pure input. This applies to all sufficiently positive specializations of Euler's cited family, including every rational parameter at least 2.

## The two planes and the real interval

Write the pure collision as $`a^4+b^4=c^4+d^4=N`$ with $`0\lt a\lt c\lt d\lt b`$, and use signed sum notation $`\Delta z=z_1+z_2-z_3-z_4`$ and $`u=(a,b,c,d)`$. For $`\epsilon=\pm1`$ set

```math
w=(-b^2/a,\ a^2/b,\ -\epsilon d^2/c,\ \epsilon c^2/d).
```

These are the two directions from the [affine-family argument](linear-quartic-families.md); both have $`\Delta(u^3w)=\Delta(u^2w^2)=0`$. Write $`s=\Delta u,\ T=\Delta w,\ S=\Delta(uw^3),\ Q=\Delta w^4`$, so $`s,T,S\lt0`$ and $`Q\gt0`$. For an input vector $`x=t u+\beta w`$, the perturbed equality is exactly

```math
(4S\beta^3+2s)t=-(Q\beta^4+2T\beta).
```

Set $`\alpha=(b/a)^2,\ \gamma=(d/c)^2`$, and $`A=\alpha-\alpha^{-1},\ B=\gamma-\gamma^{-1}`$. The formulas for $`S,Q`$ give $`-S=N(A-\epsilon B)`$ and $`Q=N(A^2-B^2)`$. If $`\beta\gt0`$, nonnegativity of the first coordinate requires $`t/\beta\geq\alpha`$. The equality instead gives $`t/\beta\lt Q/(4|S|)=(A+\epsilon B)/4\lt\alpha`$. If $`\beta=0`$, the equality requires $`t=0`$.

If $`\beta\lt0`$, nonnegativity of the second coordinate gives $`t\gt0`$. Since $`Q\beta^4+2T\beta\gt0`$, the coefficient of $`t`$ must be negative. Therefore every nonzero point of the nonnegative collision region on these planes has

```math
\beta\lt0,\qquad |\beta|^3\lt\frac{|s|}{2|S|}.
```

## A denominator bound

Let $`G`$ be the positive rational gcd of the six minors $`u_iw_j-u_jw_i`$, meaning the gcd after clearing a common denominator divided by that denominator. If the four coordinates of $`x=t u+\beta w`$ are integers, then $`\beta G`$ is an integer, since $`\beta(u_iw_j-u_jw_i)=u_i x_j-u_jx_i`$. The two within-pair minors are $`N/p,\ \epsilon N/q`$ for $`p=ab,\ q=cd`$. Hence $`G\leq N g/(pq)`$ with $`g=\gcd(p,q)`$.

We have $`p\lt q`$, and $`A+B\lt N(p^{-2}+q^{-2})`$. The identity $`A^2-B^2=N^2(p^{-4}-q^{-4})`$ gives

```math
|S|\geq N(A-B)\gt N^2(p^{-2}-q^{-2}).
```

Along the real positive fixed-$`N`$ pair curve, let $`V`$ be the pair sum and $`P`$ the product. Then $`N=V^4-4V^2P+2P^2`$ and

```math
\frac{dP}{dV}=V\frac{V^2-2P}{V^2-P}\geq\frac23 V.
```

The branch used here connects $`(a,b)`$ to $`(c,d)`$ as the smaller coordinate increases. Its pair sum increases, and along it $`V\geq a+b\geq b`$. Thus $`q-p\geq(2/3)b|s|`$. Combining the inequalities gives

```math
G^3\frac{|s|}{2|S|}
\lt\frac{3Ng^3}{4pqb(p+q)}
\leq\frac34\left(\frac ga\right)^3.
```

For the last bound use $`q\geq p=ab`$ and $`N\leq2b^4`$. Hence $`g\leq a`$ makes the necessary integer $`\beta G`$ strictly between minus one and zero, impossible.

## Euler specializations

Take the published monic degree-13 polynomials $`A_0,B_0,C_0,D_0`$ in the [Euler identity](fourth-power-progressions.md). For a positive rational parameter $`n/m`$ in lowest terms, multiply each value by $`m^{13}`$. The pair products of the four resulting integer slopes have gcd at most 3:

- Exact resultants of $`(A_0,C_0),(A_0,D_0),(B_0,C_0),(B_0,D_0)`$ have absolute values $`2^{13}3^{32},2^8 3^{31},2^8 3^{31},2^{13}3^{32}`$, respectively. A prime dividing both products must divide at least one of these resultants if it is coprime to $`m`$. If it divides $`m`$, monicity makes the four homogenized values units at that prime.
- The four polynomials are odd at both residue classes modulo 2. Modulo 9, the first pair product vanishes only at $`1,3\bmod9`$ and the second only at $`4,6\bmod9`$. Hence 2 is absent and 3 has exponent at most one in the common gcd.

For $`n/m\geq2`$, all four translated polynomials at $`2+t`$ have positive coefficients, with least constant term $`555617`$, so the smallest homogenized slope exceeds 3. The four slopes are distinct for $`t\geq0`$, as each pairwise difference after translation has nonzero coefficients of one sign. Thus the plane obstruction applies at every such Euler parameter. It only concerns collisions on the two planes associated to the specified slope tuple.
