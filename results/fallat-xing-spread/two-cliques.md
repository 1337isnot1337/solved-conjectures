# The two-clique identity and its rounding consequences

Use nonnegative real block masses of sum one. For $`0<\beta\le 7/50`$, set

```math
d=4-\beta,\quad M=1/d,\quad F(p)=4M-\beta d(p-M)^2 .
```

A single clique of mass $`p`$ means the kernel equal to $`1-\beta`$ on that principal square and 1 elsewhere. Its squared spread is $`F(p)`$. For two disjoint cliques of masses $`p\ge q>0`$, $`p+q\le1`$, use the matrix on normalized indicators

```math
vv^T-\beta\mathop{\mathrm{diag}}(p,q,0),\qquad v=(\sqrt p,\sqrt q,\sqrt{1-p-q})^T .
```

All other eigenvalues are zero. Denote its top and bottom eigenvalues by $`\lambda_0,-\beta t`$, the middle one by $`-\beta r`$, and its spread by $`s_0`$. Then $`p\ge t\ge q>r\ge0`$. If $`p>q`$, the inequalities around $`t`$ are strict and

```math
\frac{p^2}{p-t}-\frac{q^2}{t-q}=1+\beta t .
\tag{1}
```

Indeed this is the secular equation for the rank-one update. Its original form is $`\beta=p/(p-t)+q/(q-t)-(1-p-q)/t`$, with the right side strictly increasing between the poles. For $`p=q`$, the difference vector on the two cliques gives $`t=p`$. Likewise $`r`$ satisfies

```math
1-p-q=(2-\beta)r+\frac{r^2}{p-r}+\frac{r^2}{q-r} ,
\tag{2}
```

including $`r=0`$ when the last block has mass zero. For positive last mass this equation has a unique root in $`(0,q)`$ by strict increase.

## A weighted average at the actual masses

Put $`A=p-r`$, $`B=q-r`$. The trace and squared Frobenius norm give

```math
s_0^2=2(1-\beta(2-\beta)(p^2+q^2))-2\beta^2r^2-
(1-\beta(p+q)+\beta r)^2 .
```

Subtracting $`F(p)`$ and using (2) gives

```math
(s_0^2-F(p))/\beta=2(1-\beta)AB-(2-\beta)B^2-2r^2(1-B/A).
```

Multiply by $`A`$ and add the interchanged expression multiplied by $`B`$. The terms in $`r^2`$ cancel, giving the identity

```math
s_0^2=\frac{AF(p)+BF(q)}{A+B}-\beta^2 AB
=4M-\beta d V,\qquad
V=\frac{A(p-M)^2+B(q-M)^2}{A+B}+\frac{\beta AB}{d}.
\tag{3}
```

If both masses are multiples of $`1/n`$, this proves the required comparison with the best single integer block without any rounding loss. For real masses we need the following more precise bounds.

## Localization lemma

Suppose $`n\ge21`$, $`q\ge1/n`$ and $`V<1/(4n^2)`$. Then

```math
.21\lt q\le p<.293,\qquad p>.216,\qquad t>.225,\qquad
0\le t-q\le 1.08\sqrt V .
\tag{4}
```

All terminating decimals here and below are exact. To prove (4), first show that $`z=\sqrt{B/A}`$ exceeds $`3/4`$. Put

```math
k=\frac{r}{\sqrt{AB}},\quad E=(1+z^2)(1+k^2)+dkz,\quad
H=\frac{1+z^4}{1+z^2},\quad \phi=\frac{1-z^2}{1+z^2}.
```

By (2), $`A=1/E`$, $`p=(1+kz)/E`$, $`q=(z^2+kz)/E`$. Taking the weighted mean and variance in (3) gives

```math
VE^2=X^2+z^2(\phi^2+\beta/d),\qquad
X=H-(1+z^2)(1+k^2)/d .
\tag{5}
```

If $`0<z\le.15`$, then $`2\phi>1.91`$. From $`4V<q^2`$ we have $`z+k>2\phi`$ and $`k=1.76+w`$ for some $`w>0`$. Since $`H\le1`$ and $`d\le4`$, we obtain $`-X\ge .0244+.88w`$. But then (5) would require

```math
4(.0244+.88w)^2\le4X^2\lt z^2((z+k)^2-4\phi^2)
\le .15^2 w(3.82+w),
```

which is false by expansion.

For $`.15\le z\le .75`$, use $`E=d(H+kz-X)`$ and $`|X|,z\phi<E/42`$. Thus $`E<(84/19)(H+kz)`$ and

```math
19(1+z^2)(1+k^2)<84H+8kz,\qquad
k>(19/2)\phi-H/z .
\tag{6}
```

Here the first inequality follows by substituting $`(1+z^2)(1+k^2)=d(H-X)`$. It implies $`k<2`$ since $`H\le1`$ and $`95(1+z^2)>84+16z`$, with the difference increasing in $`k`$ from 2 onwards. For $`.65\le z\le.75`$ it implies $`k<1.5`$, using $`H\le.85`$ (multiply by $`1+z^2`$ and check the convex quadratic in $`z^2`$ at both endpoints). These bounds contradict the second inequality of (6). Indeed

```math
19 z(1-z^2)-2(1+z^4)-2c z(1+z^2)
```

is concave on these intervals and positive at both endpoints for $`c=2`$ on $`[.15,.65]`$ and $`c=1.5`$ on $`[.65,.75]`$. This proves $`z>3/4`$.

In (3) the weight on $`p`$ is at least $`1/2`$, and the weight on $`q`$ exceeds $`9/25`$. Hence $`p>.216`$, $`p<.293`$, $`q>.21`$. By weighted Cauchy–Schwarz both $`p-q`$ and $`|p+q-2M|`$ are at most

```math
(z+1/z)\sqrt V\le (25/12)\sqrt V < .05.
```

If $`p=q`$, (4) follows. Otherwise let $`\theta=(t-q)/(p-q)`$. When $`p+q\le.5`$, evaluation at the midpoint in (1) gives $`t\ge(p+q)/2>.225`$ (the original secular function is increasing). When $`p+q>.5`$, we have $`t>q>.225`$ by $`p-q<.05`$. Finally (1) gives

```math
\theta=\frac12+\frac{p-q}{p^2+q^2}
\left((1+\beta t)\theta(1-\theta)-\frac{p+q}{2}\right)
\le\frac12+\frac{.05}{.45^2/2}
\left(\frac{1+.14\cdot .293}{4}-.225\right)<.518 .
```

Thus $`t-q\le.518(25/12)\sqrt V<1.08\sqrt V`$, as claimed.
