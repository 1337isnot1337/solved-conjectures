# An unconditional rate for almost all primes

**Partial theorem.** There are absolute positive constants $`c,C`$ such that, for all sufficiently large $`X`$, the proportion of primes $`X<p\le2X`$ for which

```math
p-\# A_p < c\,\frac{\log\log X}{(\log\log\log X)^2}
```

is at most $`C(\log\log\log X)^2/\log\log X`$. All logarithms are natural. This makes the [qualitative density theorem](missing-in-density.md) quantitative without GRH.

## Which side of the prime ideal theorem is needed

Write $`L_2=\log\log X`$ and $`L_3=\log L_2`$, take $`Y=b L_2/L_3`$ for a sufficiently small absolute constant $`b>0`$, and use the $`N\asymp Y/\log Y`$ prime degrees from the [double-transitivity lemma](double-transitivity.md). Put $`S(p)=\sum_q R_q(p)`$. In the identity

```math
\mathbf E(S-N)^2=\mathbf E S^2-2N\mathbf E S+N^2
```

we need an **upper** bound for the pair moments and a **lower** bound for the single moments. This allows different treatment of a possible exceptional real zero.

Let $`K`$ be any one of the single-root or two-root orbit fields used in the [field-degree and discriminant calculation](conditional-rate.md). Write $`d=[K:\mathbb Q]`$ and $`D`$ for its absolute discriminant. We use $`d\le Y^2`$ and $`\log D\ll Y^3\log(2Y)`$. Theorem 1.4 of Thorner and Zaman applied to the trivial extension $`K/K`$ says that the main term for $`\pi_K(x)`$ is

```math
\mathop{\mathrm{Li}}(x)-\mathop{\mathrm{Li}}(x^\beta)
```

if there is an exceptional zero $`\beta`$, and is simply $`\mathop{\mathrm{Li}}(x)`$ otherwise. The character on the trivial group has value $`+1`$, which fixes the minus sign. For $`x=X`$ or $`2X`$, the relative error is bounded by a constant times

```math
\exp\!\left(-c_1\frac{\log x}{\log D+d\log d}\right)
+\exp\!\left(-c_1\sqrt{\frac{\log x}{d}}\right).
```

The theorem's lower restriction on $`x`$ holds because $`\log D+d\log d\ll Y^3\log(2Y)`$. The displayed error is $`O_A(N^{-A})`$ for each fixed $`A`$. Upon subtracting the two endpoints the exceptional main term can only reduce the dyadic count, since $`\mathop{\mathrm{Li}}(x^\beta)`$ is increasing here. Thus every orbit has mean degree-one count at most $`1+O(N^{-3})`$. Discarding higher residue degrees costs $`O(d\sqrt{X})`$ in the unnormalized prime ideal count and is immaterial even for lower bounds. We use the ordinary prime number theorem with its classical zero-free-region error for the rational normalization. [Thorner and Zaman, Theorems 1.1 and 1.4](https://arxiv.org/abs/1803.02823)

For a single-root field, $`d=q`$ and $`\log D\ll q^2\log(2q)`$. Stark's effective bound, in equation (1.4) of the same source, gives

```math
(1-\beta)^{-1}\ll d^d\log D+D^{1/d}\le\exp(C_1 Y\log(2Y)).
```

Choose $`b`$ so that the last quantity is at most $`(\log X)^{1/2}`$ for all large $`X`$, absorbing absolute multiplicative constants. Then $`(1-\beta)\log X\gg\sqrt{\log X}`$, and the exceptional contribution is $`O_A(N^{-A})`$ of the dyadic rational prime count. This proves a matching lower bound $`1-O(N^{-3})`$ for the single-root mean. [Stark bound as quoted in (1.4)](https://arxiv.org/abs/1803.02823)

## Collision count

The discriminant exceptions in comparing fixed roots with prime ideals have the [same elementary bound](conditional-rate.md) as in the GRH calculation. At this choice of $`Y`$ their effect on each normalized moment is $`O(N^{-3})`$. We therefore have

```math
\mathbf E R_q\ge1-O(N^{-3}),\qquad
\mathbf E R_q^2\le2+O(N^{-3}),\qquad
\mathbf E R_qR_r\le1+O(N^{-3})\quad(q\ne r).
```

Expanding about $`N`$ gives $`\mathbf E(S-N)^2\le N+O(1)`$. At most $`O(1/N)`$ of the primes have $`S<N/2`$. The primes dividing any cross-degree resultant have proportion $`O(Y^4\log(2Y)/X)=o(1/N)`$. For all remaining primes each root contributes a distinct nonlast factorial position. Consequently $`p-\#A_p\ge N/2`$ outside this exceptional set. Finally $`N\asymp L_2/L_3^2`$ proves the assertion. The conclusion estimates a growing number of missing classes, with no linear main term.
