# The off-diagonal local estimate

This proves the [local step](proof.md#intervals-in-the-bounded-case) for an off-diagonal perturbation.
We work with bounded operators. Center the selected interval at zero
and let its radius be $`r\ge0`$. On $`\mathcal H_0\oplus\mathcal H_1`$
write the centered operator and its perturbation as
```math
\begin{pmatrix}a&0\\0&b\end{pmatrix},
\qquad
C_t=\begin{pmatrix}a&T\\T^*&b\end{pmatrix},
\qquad T=tT_1,\quad 0\le t\le1,\quad
\|T_1\|=v<\sqrt3/2.
```
The other spectral part is at distance at least one from the
interval. The remaining intervals in the selected part are at
distance at least two. Thus
```math
|a|\ge(r+1)I,\qquad
\mathrm{spec}(b)\subseteq [-r,r]\cup
\{s:|s|\ge r+2\}.
```
Let $`\mathcal Y=\mathcal Y(t)`$ be the range of the perturbed spectral
projection for $`[-r-1/2,r+1/2]`$. These projections are norm
continuous as shown in the [main proof](proof.md#intervals-in-the-bounded-case).
Write the inclusion of $`\mathcal Y`$ as a column of two operators
$`U:\mathcal Y\to\mathcal H_0`$ and $`W:\mathcal Y\to\mathcal H_1`$.
Use
```math
G=g_r(b),\qquad
g_r(s)=
\begin{cases}
-1,& |s|\le r,
\\ 2h-1+\dfrac{h(h-2)}{r+1},& |s|=r+h,\ h\ge2 .
\end{cases}
```

**Local lemma.** For every $`t`$,
```math
\|U\|^2<\tfrac12,\qquad W^* G W\le0 .
\tag{1}
```
We first show that whenever both weak inequalities hold, each has
a strictly positive margin. This will imply the lemma by continuity.

## The estimate on the opposite component

Put $`Z=U^*U`$, so $`W^*W=I-Z`$. Let $`L=C_t|_{\mathcal Y}`$
and $`p=r+1/2`$. We have $`\|L\|\le p`$ and
```math
aU+TW=UL,\qquad bW+T^*U=WL .
\tag{2}
```
For $`X=U^*aU`$ and $`Y=W^*bW`$ the off-diagonal structure yields
```math
X=Y+ZL+LZ-L.
\tag{3}
```
Indeed $`U^*TW=ZL-X`$ is also $`L(I-Z)-Y`$ by the adjoint of the
second equation in (2).

On the spectrum of $`b`$ one has $`|s|\le p+g_r(s)/2`$. Inside
the interval this is $`|s|\le r`$, and outside it follows from
$`g_r(s)\ge 2h-1`$. Hence the weak inequality $`W^*GW\le0`$ gives
$`W^*|b|W\le p W^*W`$. Cauchy–Schwarz for $`|b|^{1/2}`$ implies
```math
|\langle Yx,y\rangle|\le p\|Wx\|\|Wy\|.
\tag{4}
```

Assume $`Z\le I/2`$ and suppose for contradiction that $`\|Z\|=1/2`$.
Take unit vectors $`x`$ with $`Zx-x/2\to0`$, using the spectral
theorem. The first equation of (2) gives
```math
(r+1)^2\|Ux\|^2
\le \|aUx\|^2
\le v^2\|Wx\|^2+2\Re\langle Xx,Lx\rangle-\|ULx\|^2 .
```
By (3), along this sequence
```math
\begin{aligned}
2\Re\langle Xx,Lx\rangle-\|ULx\|^2
&=2\Re\langle Yx,Lx\rangle
+\|ULx\|^2-\|Lx\|^2+o(1)
\\ &\le 2p\|Wx\|\|WLx\|-\|WLx\|^2+o(1)
\\ &\le p^2\|Wx\|^2+o(1).
\end{aligned}
```
Here $`2\Re\langle ZLx,Lx\rangle=2\|ULx\|^2`$ and the term
from $`LZx`$ uses $`Zx=x/2+o(1)`$. The second line uses (4).
Since both $`\|Ux\|^2`$ and $`\|Wx\|^2`$ tend to $`1/2`$, we obtain
$`(r+1)^2\le v^2+p^2`$. This contradicts
$`(r+1)^2-p^2=r+3/4>v^2`$. Thus $`\|U\|^2<1/2`$.

## The weighted estimate on the selected component

For $`s\in\mathrm{spec}(b)`$ set $`g=g_r(s)`$ and
$`\lambda=1/(2r+1)`$. The following inequality holds for all complex
$`w,w'`$,
```math
|s w-w'|^2+\lambda g|w'|^2
\ge\left(\frac34+\frac{3+2r}{4}g\right)|w|^2 .
\tag{5}
```
If $`1+\lambda g>0`$, minimizing the left side over $`w'`$ gives
$`s^2g|w|^2/(2r+1+g)`$. When $`|s|\le r`$ and $`r>0`$, the
coefficient is $`-s^2/(2r)\ge-r/2`$, as required. For $`r=s=0`$
the two sides vanish. Outside the interval, $`|s|=r+h`$ with
$`h\ge2`$, and the needed comparison follows from
```math
\begin{aligned}
&4s^2g-(3+(3+2r)g)(2r+1+g)
\\ &\qquad =
\frac{h(h-2)(h+2r)(2r+1)(h+2r+2)}{(r+1)^2}
\ge0.
\end{aligned}
```

The positive semidefinite two-by-two form (5) also holds with
$`s,g`$ replaced by $`b,G`$ and vectors $`w,w'\in\mathcal H_1`$,
by spectral calculus. Apply it to $`w=Wx`$, $`w'=WLx`$ for any
$`x\in\mathcal Y`$. By (2), $`bw-w'=-T^*Ux`$. Also
$`\langle G w',w'\rangle\le0`$ by the assumed weak inequality
applied to $`Lx`$. Consequently
```math
\frac34\|Wx\|^2+\frac{3+2r}{4}\langle GWx,Wx\rangle
\le v^2\|Ux\|^2.
```
Using $`Z\le I/2`$ gives the strict bound
```math
W^*G W\le -\frac{2(3/4-v^2)}{3+2r}\,I .
\tag{6}
```

## Continuation

At $`t=0`$, $`U=0`$ and $`W^*GW=-I`$ on the spectral subspace.
The set of $`t`$ where both weak inequalities hold is closed by
norm continuity of the projections. For detail, if $`F(t)`$ is
the projection onto $`\mathcal Y(t)`$, the weak inequalities are
equivalent to nonpositivity of the two compressions
```math
F(t)(P_0-I/2)F(t),\qquad F(t)(0\oplus G)F(t).
```
At every such $`t`$ the bounds just proved are strict with a margin
on the range. They persist on nearby ranges. Indeed, a unit vector
in the range of $`F(t')`$ is within $`\|F(t')-F(t)\|`$ of its
projection onto the old range, and the two fixed forms are bounded.
Thus the set is open as well, and it contains all of $`[0,1]`$.
This proves (1).
