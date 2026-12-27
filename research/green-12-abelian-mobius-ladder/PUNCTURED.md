# A lower bound retaining both families of constant tuples

We use the [three-step walk identity](https://github.com/1337isnot1337/solved-conjectures/blob/cdd61a749b8ed4d72c79f067ebcf6237dc62eb90/research/green-12-abelian-mobius-ladder/EXTERIOR.md) for [Green 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9). All group averages in this note are unrestricted. To treat $`s\in A`$ we delete one row and one column of the walk matrix. This gives a criterion without the condition $`Np^3\le1`$. It also gives the two leading contributions at the transition $`p\asymp N^{-2/5}`$.

Recall that $`f=1_A/p`$, $`N=|G|`$, $`m=|A|`$, $`p=m/N`$, $`d=Np^2`$, $`\gamma=1/(pd^2)`$ and $`D=L/(p^{15}N^{10})`$. On the uniform space $`A`$, let $`J`$ project onto constants and let $`P_s`$ have kernel $`f(u+v-s)`$. Put

```math
 r(h)=\mathbb E_z f(z)f(z+h),\qquad
 g=r-1,\quad x=\mathbb E_h g(h)^2,\qquad
 \kappa=\|K\|_{\rm op},\quad K(u,v)=g(u-v).
```

Let $`Q_s`$ have the same kernel as $`P_s`$ except that all entries with $`u=s`$ or $`v=s`$ are zero. Write

```math
 A_s=Q_s-J,\qquad \alpha=\max_{s\in G}\|A_s\|_{\rm op},\qquad
 H_*=\mathbb E_s\operatorname{tr}(A_s^6).
```

**Theorem.** For $`0<p\le1/64`$, $`\kappa\le1/64`$ and $`\alpha\le1/16`$,

```math
 D\ge 1+\frac{x}{2}+(2-m^{-4})\gamma^2-\frac{33}{16}\kappa H_* .
```

In particular $`\kappa\alpha^4d^{5/2}\le1/2`$ suffices under these hypotheses. Indeed $`H_*\le\alpha^4/p`$, since replacing $`1/p`$ by zero cannot increase the squared distance to one and $`\mathbb E_s\|P_s-J\|_{\rm HS}^2=1/p-1`$. Thus the error is at most $`33\gamma/(32\sqrt d)`$. Use $`x\ge(1-p)^2/d`$ from the zero shift and $`\sqrt2(1-p)>33/32`$.

## What is removed

Put $`\xi_{st}(v)=f(v+t-s)`$ and $`X_{st}=Q_s^3\xi_{st}`$. The original count has the same expression with $`P_s`$ in place of $`Q_s`$. Termwise deletion gives

```math
 D\ge \mathbb E_{s,t}\langle X_{st},X_{ts}\rangle
      +(2-m^{-4})\gamma^2 .
```

To check the second term, fix a column at zero as in the walk identity. If all rows coincide, their common value is $`s`$, and the output row of $`Q_s`$ vanishes. If all columns coincide, the integration variable $`v=s+z`$ representing any further column $`z`$ in the first walk equals $`s`$. In particular the first matrix factor, from the triple on the output row, its neighbour and $`s`$, is zero. Thus neither family is counted by the new product. In the original unrooted count each family contributes $`Nm^5`$ and their intersection contributes $`Nm`$. Dividing by the target gives the displayed term.

## The antisymmetric part

Put $`h_s=A_s1`$, $`\rho_s=\|h_s\|`$, $`\delta_s=\langle1,h_s\rangle`$, $`V_*=\mathbb E_s\rho_s^2`$ and $`Z_*=\mathbb E_s\delta_s^2`$. For $`Y_{st}`$ use $`Y^\pm_{st}=(Y_{st}\pm Y_{ts})/2`$. Take

```math
 W_{st}=J Q_s\xi_{st},\qquad B_s=Q_s^3-JQ_s.
```

The covariance of $`\xi_{st}`$ in $`t`$ is $`K`$. The calculation for the subtracted square in the three-step estimate applies to $`B_s`$ verbatim. In detail, for $`E=A_s`$,

```math
 B_s=\delta_s J+EJ+JE^2+EJE+E^2J+E^3.
```

The first two terms applied to $`1`$ have sum $`h_s+\delta_s1`$, of squared norm $`\rho_s^2+3\delta_s^2`$. The remaining vector has norm at most $`(3\alpha+\alpha^2)\rho_s`$. Also $`\|B_s-E^3\|_{\rm HS}\le(2+3\alpha)\rho_s`$. Consequently

```math
 \mathbb E_{s,t}\|X_{st}-W_{st}\|^2
 \le\mathbb E_s\big(\|B_s1\|^2+\kappa\|B_s\|_{\rm HS}^2\big)
 \le 2V_*+3Z_*+2\kappa H_* .
```

The unmodified mean $`JP_s\xi_{st}`$ is symmetric. Zeroing its row $`s`$ subtracts $`1_A(s)r(t-s)/d`$ from the constant value. Zeroing column $`s`$ in the remaining rows subtracts $`1_A(s)1_A(t)(1-1/m)/(pd)`$, which is symmetric. Thus

```math
 \mathbb E_{s,t}\|W^-_{st}\|^2
 =\mathbb E_{s,t}\frac{(1_A(s)-1_A(t))^2 r(t-s)^2}{4d^2}
 \le \frac{p(1+x)}{2d^2}.
```

Use the contraction onto the antisymmetric part and $`(b+c)^2\le(33/32)b^2+33c^2`$. We get

```math
 \mathbb E_{s,t}\|X^-_{st}\|^2
 \le\frac{33}{32}(2V_*+3Z_*+2\kappa H_*)+\frac{33p(1+x)}{2d^2}.
```

## The symmetric part

The average of $`\delta_s`$ is $`-p(2-1/m)/d`$, since the zeroed row and column have $`2m-1`$ entries of value $`1/p`$ when $`s\in A`$. Put $`M_{st}=\langle1,X_{st}\rangle`$. The mean of $`\xi_{st}`$ in $`t`$ is $`1`$, so

```math
 \mathbb E_{s,t} M_{st}
 =\mathbb E_s (1+3\delta_s+2\rho_s^2+\delta_s^2+\langle h_s,A_s h_s\rangle)
 \ge 1-6p/d+(2-\alpha)V_*+Z_*.
```

Complete the square against $`r(t-s)1`$, abbreviating $`r=r(t-s)`$. As $`g(t-s)`$ has mean zero in $`t`$,

```math
\begin{aligned}
 \mathbb E_{s,t}\|X^+_{st}\|^2
 &\ge 2\mathbb E_{s,t}M_{st}-1+x
    +2\mathbb E_{s,t}g(t-s)(M_{st}-r)
 \\ &\ge 2\mathbb E_{s,t}M_{st}-1+x
       -\frac{13}2\sqrt{\kappa V_* x}.
\end{aligned}
```

Indeed $`M_{st}-r=\langle Q_s^3 1-1,\xi_{st}\rangle`$, with $`\|Q_s^3 1-1\|\le(3+3\alpha+\alpha^2)\rho_s\le13\rho_s/4`$. Apply the covariance identity to the centered vector $`\xi_{st}-1`$ and use Cauchy–Schwarz.

Finally $`(1-p)^2/d\le x=\langle1,K1\rangle\le\kappa`$. Thus

```math
 \frac{12p}{d}+\frac{33p(1+x)}{2d^2}
 \le\left(\frac{12p}{(1-p)^2}
 +\frac{33p(1+\kappa)\kappa}{2(1-p)^4}\right)x\le x/5.
```

Subtracting the antisymmetric square, using $`Z_*\le V_*`$ and restoring the two families of tuples gives the theorem, since

```math
 \frac45 x+\frac{23}{32}V_*-\frac{13}{16}\sqrt{V_*x}\ \ge\ \frac12 x .
```
