# Proof of the carry bound

[Theorem and applications](README.md) · [Finite checks](check.py)

Fix a nonempty integer Sidon set $`B\subset\{0,\ldots,m-1\}`$ of size $`k`$. No density assumption is needed until the end. Let

```math
 \Delta=\sup_{0\le v\le1}
 \left|\#\{y\in B:y/m\lt v\}-kv\right|.
```

Use $`d(r),p(r)`$ for the numbers of ordered differences and sums of two marks equal to $`r`$ **modulo** $`m`$. In particular $`d(0)=k`$. Put

```math
 a(r)=|d(r)-1|,\qquad e(r)=(p(r)-2)_+,\qquad
 W=\#\{r\ne0:d(r)=2\}.
```

## Accounting for the reduction modulo m

An integer difference other than zero has at most one representation, and an integer sum has at most two ordered representations. Hence $`d(r)\le2`$ for $`r\ne0`$ and $`p(r)\le4`$. The number of residues without any nonzero difference, counting zero among them, is $`m-k(k-1)+W`$. Thus

```math
 \sum_r a(r)=m-k(k-1)+2W+k-2.
 \tag{2}
```

Write $`p(r)=u_r+v_r`$, counting sums equal to $`r`$ and $`r+m`$ as integers, with $`0\le r\lt m`$. Each of $`u_r,v_r`$ lies between 0 and 2. Now

```math
 \sum_r p(r)^2=\sum_r d(r)^2=2k^2-k+2W,
 \qquad
 \sum_r(u_r^2+v_r^2)=2k^2-k.
```

The first equality counts equal sums by subtracting a term from each side. The last equality uses integer Sidonicity. Subtracting gives $`\sum_r u_rv_r=W`$, proving the alternative count for $`W`$ in the [statement](README.md). The possibilities for $`u_r,v_r`$ give

```math
 2\sum_r e(r)\le W,\qquad \sum_r e(r)^2\le W.
 \tag{3}
```

## One row of the triple count

For an integer $`t`$ define

```math
 T(t)=\#\{(y,z,w)\in B^3:y+z-w=t\},\quad
 A_t=\sum_{y\in B} a(y-t),\quad E_t=\sum_{w\in B} e(t+w).
```

We claim, with $`h(v)=(1/4-|v|)_+`$,

```math
 T(t)\ge k h(t/m)-5\Delta-\tfrac32 A_t-\tfrac12 E_t .
 \tag{4}
```

It suffices to treat $`|\tau|\le1/4`$ where $`\tau=t/m`$. Use **all** triples satisfying the congruence $`y+z-w\equiv t\pmod m`$. For each such triple the carry

```math
 L=(y+z-w-t)/m
```

is an integer at least $`-1`$. If $`L=-1`$ then $`y\lt t`$, since $`w\lt m`$ and $`z\ge0`$. Consequently

```math
 \mathbf1_{L=0}\ge1-L-2\mathbf1_{y\lt t}.
```

Sum this inequality, using symmetry between $`y,z`$ in the linear terms. Write $`w/m\ge 1/2-(1/2-w/m)_+`$. The number of triples at a fixed $`y`$ is $`d(y-t)`$, and at a fixed $`w`$ it is $`p(t+w)`$. This gives

```math
 \begin{aligned}
 T(t)&\ge \sum_{y\in B}d(y-t)g_\tau(y/m)
            -\sum_{w\in B}p(t+w)(1/2-w/m)_+,
 \\ g_\tau(u)&=3/2+\tau-2u-2\mathbf1_{u\lt\tau}.
 \end{aligned}
 \tag{5}
```

On $`0\le u\le1`$ the absolute value of $`g_\tau`$ is at most $`3/2`$. Replacing $`d`$ by 1 costs at most $`3A_t/2`$. Replacing $`p`$ by 2 in the subtracted term costs at most $`E_t/2`$ in a lower bound.

The integral of $`g_\tau`$ on the unit interval is $`1/2-|\tau|`$. The linear term in its sum has discrepancy at most $`2\Delta`$ by integrating counts of initial intervals. The step term costs another $`2\Delta`$. Similarly $`2(1/2-u)_+`$ has integral $`1/4`$ and discrepancy at most $`\Delta`$ by integrating initial counts up to $`1/2`$. This proves (4).

## Summing the rows

Let $`R(s)=\sum_{x\in B}T(s-x)`$. The two sums of errors in (4) satisfy

```math
 \begin{aligned}
 \sum_{x\in B} A_{s-x}
   &=\sum_r p(r)a(r-s)\le 4\sum_r a(r),
 \\ \sum_{x\in B} E_{s-x}
   &=\sum_r d(r)e(s+r)\le W+2k .
 \end{aligned}
```

For the second bound use (3) on the nonzero residues and $`e(s)\le2`$ at zero. This proves the finite inequality

```math
 R(s)\ge k\sum_{x\in B}h((s-x)/m)-5k\Delta
       -6\bigl(m-k(k-1)+2W+k-2\bigr)-W/2-k.
 \tag{6}
```

Now assume $`k\sim\sqrt m`$. Then $`\Delta=o(k)`$. For completeness take $`H=\lceil m^{3/4}\rceil`$ and count $`V(j)`$ representations of $`j`$ by a mark plus a shift in $`\{0,\ldots,H-1\}`$. Two distinct shifts contribute at most one coincidence by the integer Sidon property. Hence

```math
 \sum_j V(j)^2\le kH+H(H-1),\qquad
 \sum_{j=0}^{m+H-2}\left(V(j)-\frac{kH}{m+H-1}\right)^2=o(H^2).
```

The second assertion follows by expanding and using $`\sum V=kH`$. Cauchy–Schwarz gives an error $`o(kH)`$ for the sum of $`V`$ over any initial interval. To estimate $`H`$ times the number of marks there, bound it between this sum and the one extended by $`H-1`$ positions. The extension changes the predicted mean by $`o(kH)`$. This proves the discrepancy estimate. It also shows $`\sum_{x\in B}h((s-x)/m)=kJ(s/m)+o(k)`$ uniformly, by integrating interval counts over the levels of the tent.

Substitute in (6). Reflecting the interval by $`x\mapsto m-1-x`$ preserves $`W`$ and replaces $`s`$ by $`2(m-1)-s`$. Since $`J`$ is Lipschitz, the resulting two bounds give (1). The integral $`J`$ is positive on $`(-1/4,5/4)`$ and at least $`1/32`$ on $`[0,1]`$.

## A triple-sum consequence

Assume also $`W=o(m)`$. For any fixed $`\epsilon>0`$, all but $`o(k)`$ integers $`t`$ with $`|t|\le m/4`$ and $`t\bmod m\notin B`$ satisfy

```math
 T(t)\ge k(1/4-|t|/m-\epsilon).
```

Indeed $`a`$ away from zero takes only the values 0 and 1, with total $`o(m)`$ by (2). Let $`X`$ be any set of the indicated integers, distinct modulo $`m`$. The multiplicities of $`B-X`$ modulo $`m`$ have sum of squares at most $`k|X|+2|X|^2`$, by $`d(r)\le2`$ for nonzero residues. The same estimate holds for $`B+X`$. Thus Cauchy–Schwarz and (3) give

```math
 \sum_{t\in X}(A_t+E_t)
 \le o(\sqrt m)\sqrt{k|X|+2|X|^2}.
```

If a positive fraction of $`k`$ rows failed, taking that set for $`X`$ would contradict (4). For nonnegative $`t\in B`$, the choices $`y=t`$ and $`z=w`$ already give $`T(t)\ge k`$. For negative $`t`$ the exclusion of residues in $`B`$ matters. In a modular Sidon set with $`t+m\in B`$, every modular solution just pairs $`y,z`$ with $`t+m,w`$, so $`T(t)=0`$.
