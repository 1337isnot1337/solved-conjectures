# Counting the two shortest cycle lengths

We prove inequality (2) of [the spectral gap theorem](GAP.md). Use the affine isometries and the cycle condition there, with $`s\ge3`$, $`k-1\gt a\gt c\ge2`$. Put

```math
 r=k-1,\quad \ell=s-1,\quad q=\lfloor s/2\rfloor,\quad
 h=s-q,\quad d=h-q,\quad p=a-c,\quad N=(c-1)r+ap .
```

Here $`h`$ without subscripts is an integer. We may normalize the edge energy in (2) to one, since the zero case is immediate and scaling all translations preserves the cycle identities. Write $`\varepsilon=\sum_x\|b_x\|^2`$. We will show $`\varepsilon\ge a^2/[4096s(ck+a^2)]`$.

## 1. Path averages

Use counting measure for the starting vertex and then a uniform nonbacktracking path of the specified length. Each initial edge is chosen with probability $`1/k`$, and each allowed continuation with probability $`1/r`$. Integrals on this space will be denoted by inner products and squared norms. Each vertex marginal is counting measure. Every subpath has the corresponding path measure, and reversing a path preserves its measure.

On the path $`x_0,\ldots,x_j`$, let $`f_i`$ be the image of zero under the product from $`x_i`$ back to $`x_0`$ along this path, and let $`G_i=f_i-f_{i-1}`$. Thus $`f_0=0`$, and $`G_i`$ is the edge translation on the $`i`$th step transported by the preceding orthogonal operators. Each $`G_i`$ has squared norm one after integration. Products of two such increments on a subpath can be evaluated in the coordinates of the start of that subpath. In particular all integrations of products below converge absolutely by Cauchy–Schwarz, including on infinite graphs.

Set $`M_j=\|f_j\|^2`$, $`M_0=0`$. Our comparison quantities are

```math
 B_j=\sum_{i=0}^{j-1}r^{-i},\qquad
 m_j=j+2\sum_{i=1}^{j-1}(j-i)r^{-i}
     =\frac{r+1}{r-1}j-\frac{2r}{(r-1)^2}(1-r^{-j}) .
```

These formulas include $`m_0=0`$. Write $`C_t=\langle G_1,G_{t+1}\rangle`$ and $`A_j=\langle b_{x_0},G_j\rangle`$. Then

```math
 |A_j|\le2\varepsilon,\qquad
 |C_t-r^{-t}|\le3\varepsilon,\qquad
 |M_j-m_j|\le3j(j-1)\varepsilon .                              \qquad (1)
```

Indeed, the conditional mean of the next increment after step $`i\ge1`$ is $`G_i/r+(k/r)b_{x_i}`$ with the vertex vector transported back to the start. This follows by removing the reverse edge. Hence $`A_1=\varepsilon`$ and $`|A_{j+1}|\le |A_j|/r+k\varepsilon/r`$. Thus $`|A_j|\le (r+1)\varepsilon/(r-1)`$. Reversing the first $`t`$ steps takes their first increment to the negative of their last increment in the new coordinates. Consequently $`C_0=1`$ and

```math
 C_t=C_{t-1}/r-(k/r)A_t\qquad(t\ge1).
```

The error is at most $`((r+1)/(r-1))^2\varepsilon\le3\varepsilon`$, since $`r\ge4`$. Expanding the square of the sum gives (1).

## 2. The terminal layers

Fix a root $`x`$ and use the coordinates at $`x`$. On vertices at distance at most $`s`$, the image of zero along any path of length at most $`s`$ is well defined, by the cycle condition. Denote these values on the spheres $`Z=S_\ell(x)`$ and $`U=S_s(x)`$ by $`z`$ and $`v`$. Let $`F`$ be adjacency within $`Z`$, let $`P`$ have rows in $`Z`$ and columns in $`U`$ with entries indicating adjacency, and put $`R=PP^\top`$. In inner products on either sphere we divide counting measure by $`|Z|=kr^{\ell-1}`$ and sum over all roots. Matrix actions use the indicated common coordinates.

The path to a leaf of $`Z`$ is unique. On these leaves put

```math
 Q=f_q,\quad H=f_h,\quad J=(Q+H)/2,\quad G=H-Q,\quad
 z=f_\ell,\quad \delta=G_\ell .
```

The path norm and the leaf norm agree. Write $`B`$ for the value of $`b`$ at the leaf transported along that path. Summing the translations over all neighbors of a leaf, then counting all possible last steps of a nonbacktracking path, gives the two identities

```math
 Pv=rz+\delta-Fz+kB,\qquad rM_s=aM_\ell+c\|v\|^2.              \qquad (2)
```

In the first, the parent contributes $`z-\delta`$ to the sum of neighbor values. In the second, the last step stays within $`Z`$ in $`a`$ ways or arrives at each point of $`U`$ along $`c`$ paths. The value on a horizontal continuation agrees with the value on the shorter path.

## 3. Rotating the cycles

Here are the four identities needed below.

```math
 \begin{aligned}
 2\langle Q,Fz\rangle &=a(M_q+M_\ell-M_h),
 \\ 2\langle J,Fz\rangle &=aM_\ell,
 \\ 2\langle Q,(R+F^2)H\rangle
   &=2r\langle Q,H\rangle+N(M_q+M_h)
   \\ &\qquad -(c-1)rM_s-apM_\ell,
 \\ \langle G,(R+F^2)G\rangle
   &=d[r+(c-1)r(M_s-M_\ell)].
 \end{aligned}                                                \qquad (3)
```

The averaging in (3) is important. We mark a starting point and direction on each simple cycle and give each such list the same weight $`1/|Z|`$. Cyclic shift and reversal preserve this measure. On a cycle, transport all points into one coordinate system. The cycle condition makes the two arcs agree. The squared length of a difference of point values can therefore be computed along either arc, and its integral depends only on cyclic separation. Changing the origin or the initial vertex affects all coordinates by the same affine isometry.

For length $`2s-1`$, each directed path of length $`\ell`$ has $`a`$ completions, one for each horizontal edge at the last vertex. The girth makes the two branches disjoint away from the root. Thus a squared difference across any arc of length $`j\le\ell`$ integrates to $`aM_j`$. To compute $`\langle Q,Fz\rangle`$, take the point $`q`$ steps forward and the point $`\ell`$ steps backward. Their cyclic separation is $`h`$. Polarizing gives the first identity. Exchanging $`q,h`$ and averaging gives the second.

For length $`2s`$, every directed path of length $`\ell`$ has

```math
                (r-a)(c-1)+a(a-1)=N
```

completions. In fact a nonbacktracking path of length $`s`$ has endpoint distance $`s`$ or $`\ell`$. In the former case there are $`c-1`$ other paths of length $`s`$. In the latter case there are $`a-1`$, since the only possible horizontal step on a path of length $`s`$ ending at distance $`\ell`$ is its last step. All these paths are simple by the girth. Distinct ones have disjoint interiors. If they shared an interior vertex, the two prefixes of lengths at most $`\ell`$ to that vertex would agree by the girth, and so would the two suffixes.

It follows that the integrated squared distance at separation $`j\le\ell`$ is $`NM_j`$. At separation $`s`$ it is

```math
                   W=(c-1)rM_s+ap M_\ell .                   \qquad (4)
```

To see this, count every extension of an $`\ell`$-step path $`c-1`$ times, then give the $`a`$ horizontal choices weight $`p`$ more each. The shorter paths have the same endpoint values. The factor $`r`$ in (4) accounts for the path normalization in $`M_s`$.

The diagonal of $`R+F^2`$ is $`r`$. Off the diagonal it counts exactly these oriented cycles, from the first leaf via a common neighbor in $`U`$ or $`Z`$ to the last leaf, then back up the other branch. Indeed two distinct leaves in one first branch cannot have such a common neighbor by the girth. Conversely, at step $`s`$ the cycle has reached one of these two spheres. Polarizing between the points $`q`$ steps forward and $`h`$ steps backward gives the third identity, since their separation is $`s`$.

For the last identity take $`d=1`$, as otherwise $`G=0`$. The two increments from depth $`q`$ to depth $`h`$ on the two arms have opposite orientations around the cycle. Their inner product integrates to $`W-NM_\ell`$. Indeed the two cross separations from the start of one increment to the end of the other are both $`s`$, while the start-to-start and end-to-end separations are both $`\ell`$. Add the diagonal $`r\|G\|^2=r`$ and use (4). This proves (3).

## 4. The middle comparison

For any test function $`V`$ on the leaves and $`0\lt\beta\le c`$, the nonnegativity of $`\|v-P^\top V\|^2`$ and (2) give

```math
 \begin{aligned}
 0&\ge \beta\big[2r\langle z,V\rangle+2\langle\delta,V\rangle
       +2k\langle B,V\rangle-2\langle V,Fz\rangle
 \\ &\hspace{52pt} -\langle V,(R+F^2)V\rangle+\|FV\|^2\big]
       +aM_\ell-rM_s .
 \end{aligned}                                                \qquad (5)
```

By reversing the leaf path and applying (1), for $`V=J`$ or $`Q`$ we have $`|\langle B,V\rangle|\le2s\varepsilon`$. Also $`\langle\delta,V\rangle`$ is a sum or an average of sums of at most $`s`$ terms $`C_i`$. Its value when these are replaced by $`r^{-i}`$ is nonnegative.

**First case.** Suppose $`s`$ is even or $`c=2`$. Use $`V=J`$, $`\beta=2`$. The middle quadratic form for $`J`$ is the mixed form for $`Q,H`$ plus one quarter of the form for $`G`$. Also

```math
 2\langle z,J\rangle-\langle Q,H\rangle
    =M_\ell-(M_{q-1}+M_{h-1})/2+d/2 .
```

This follows from $`\|z-Q\|^2=M_{h-1}`$ and $`\|z-H\|^2=M_{q-1}`$. Set $`L=\|FJ-az/2\|^2`$. Inserting (3) in (5) yields

```math
 \begin{aligned}
 0&\ge r(2M_\ell-M_{q-1}-M_{h-1}-M_s)
 \\ &\quad+\frac{dr}{2}[1-(c-1)(M_s-M_\ell)]
        +(c-1)r(M_s-M_q-M_h)
 \\ &\quad+4\langle\delta,J\rangle+4k\langle B,J\rangle
 \\ &\quad+\frac{a(a-2)}2M_\ell-ap(M_q+M_h-M_\ell)+2L .
 \end{aligned}                                                \qquad (6)
```

To bound (6), replace every $`M_j`$ by $`m_j`$ and every $`C_i`$ in $`\langle\delta,J\rangle`$ by $`r^{-i}`$, and omit the term involving $`B`$. Keep $`L`$ unchanged. The total error is bounded in Section 5.

The two terms on the second line now add to $`2(c-1)B_q B_h-d B_\ell`$, using $`m_s-m_q-m_h=2B_qB_h/r`$ and $`m_s-m_\ell=1+2B_\ell/r`$. This is positive since $`B_q,B_h\ge1`$, $`B_\ell\le4/3`$. For $`q\ge2`$ the first line is also nonnegative. Its factor in parentheses is

```math
 \frac{2r}{(r-1)^2}
 [1-r^{1-q}-r^{1-h}+r^{-\ell}+(r-1)r^{-s}].
```

For the fourth line, the explicit formula in Section 1 gives

```math
 \begin{aligned}
 \frac{3m_\ell}{2}-m_q-m_h
 &=\frac{\ell-2}{2}\frac{r+1}{r-1}
  +\frac{2r}{(r-1)^2}\left(\frac12+\frac32 r^{-\ell}-r^{-q}-r^{-h}\right)
 \\ &\ge \frac{s-3}{2}\ge s/8 .
 \end{aligned}
```

Since also $`m_\ell/2\ge s/8`$ and $`0\lt p\le a-2`$, the fourth line is at least $`a(a-2)s/8\ge a^2s/24`$ whether $`m_q+m_h-m_\ell`$ is positive or negative.

At $`s=3`$ in this case, $`c=2`$. The first line is $`-2/r`$, the second is $`1+1/r`$, and the fourth is $`a(a-2)/r+2L`$. We may assume $`\varepsilon\le1/24`$, since otherwise the desired bound is immediate. By (1), $`M_2\ge 2-6\varepsilon\ge7/4`$. The odd cycle calculation in Section 3, now also applied to $`Q,FQ`$, gives

```math
 \langle Q,FJ-az/2\rangle=a(3/4-M_2/2).
```

Indeed, $`H=z`$, $`\langle Q,FQ\rangle=a(1-M_2/2)`$, $`\langle Q,Fz\rangle=a/2`$ and $`\langle Q,z\rangle=M_2/2`$. Hence $`L\ge a^2/64`$ as $`\|Q\|^2=1`$. Thus in both ranges the expression after replacement is at least $`a^2s/96`$.

**Second case.** Suppose $`s`$ is odd and $`c\ge3`$. Use $`V=Q`$, $`\beta=3`$. The $`2s`$-cycle calculation gives $`\langle Q,(R+F^2)Q\rangle=r M_q+N(M_q-M_\ell/2)`$, since $`2q=\ell`$. Put $`D=M_{q+1}-M_q`$. Bound $`\|FQ\|^2`$ below by expanding $`\|FQ-az/3\|^2\ge0`$. The first line of (3) gives $`2\langle Q,Fz\rangle=a(M_\ell-D)`$. Thus (5) implies

```math
 \begin{aligned}
 0&\ge r(3M_\ell-3M_q-M_s)+3N(M_\ell/2-M_q)
 \\ &\quad+6\langle\delta,Q\rangle+6k\langle B,Q\rangle
          +a(a-3)(2M_\ell/3-D).
 \end{aligned}                                                \qquad (7)
```

Make the same replacements as before. We have $`m_\ell=m_{2q}\ge2m_q`$. The first parentheses are at least $`m_q-(m_s-m_\ell)`$, positive for $`q\ge2`$ since $`r\ge5`$. For $`q=1`$ the actual parentheses are $`2/r-2/r^2\gt0`$. Also

```math
 \frac{m_{q+1}-m_q}{m_\ell}\le\frac7{12}.
```

At $`q=1`$ the ratio is $`(1+2/r)/(2+2/r)`$. At $`q\ge2`$ the numerator is at most $`3/2`$ and the denominator at least four. Hence the last term is at least $`a(a-3)m_\ell/12\ge a^2s/72`$, since $`a\ge4`$.

## 5. Error bound

In (6) and (7) the sums of the absolute coefficients of the $`M_j`$ are at most $`8(ck+a^2)`$. In (6) one can use $`5r+4(c-1)r+7a^2/2`$, and in (7) one can use $`7r+9N/2+8a^2/3`$. By (1) the total change from these terms is at most $`24(ck+a^2)s^2\varepsilon`$. The terms with $`\delta,B`$ cost at most $`(18+12k)s\varepsilon`$ more. This gives

```math
              0\ge a^2s/96-32(ck+a^2)s^2\varepsilon .
```

This proves (2) of [the gap theorem](GAP.md), with room in the constant. The [supplementary program](check_cycles.py) checks the four identities (3) on finite examples by comparing exact quadratic forms. The proof is analytic.

[Consequences](GAP.md) · [Sources and self-audit](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1666)
