# A character bound for all triangle colorings at once

[Line-sum argument](README.md) · [Exact enumeration](check_fourier.py) · [Sources and scope](SOURCES.md) · [Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352)

**Theorem.** If a graph with parameters $`(99,14,1,2)`$ exists, the ternary rank of its point-by-triangle incidence matrix $`B`$ is at least **89**. In the notation of the line-sum argument, $`\ell\le10`$ and $`K-K^2`$ has ternary rank at least **25**.

The proof uses two forced character coincidences at distance two, together with the cap in the shortened code. It applies even when the evaluation forms at a point and its neighbors are dependent.

## 1. Sizes and moments for a single coloring

Call graph triangles lines. Take the space $`F=L/\langle\mathbf1\rangle`$ of line-sum colorings modulo constants. Write $`N=|F|=3^{\ell-1}`$. For a nonzero element $`f`$, let $`n_i`$ be the number of vertices of color $`i`$ for a representative, $`b`$ the number of rainbow lines, and $`r_p`$ the number of these through a vertex $`p`$. All three colors occur, since a nonconstant coloring of the connected graph has an edge with distinct colors. The $`n_i`$ are multiples of three by isotropy applied to each shift of the coloring. Counting the seven lines through each point of a color gives

```math
\sum_{p:f(p)=i}r_p=b,\qquad 7n_i-b\equiv0\bmod 3.
```

If $`U_i`$ is the sum of the squares of these $`r_p`$ and $`U=\sum_i U_i`$, then

```math
3U_i=2n_i^2-198n_i+58b-U,\qquad
U=\frac{\sum_i n_i^2-99^2}{3}+29b.
```

Indeed the entries of $`A\mathbf1_i`$ are $`14-2r_p`$ in class $`i`$ and $`r_p`$ elsewhere. Squaring and using the adjacency identity gives the first formula, then summation gives the second.

When $`r_p=0`$, translate the color at $`p`$ to zero. This gives a word vanishing on the closed neighborhood of $`p`$. By [Sections 2–3](README.md#2-a-word-vanishing-on-a-closed-neighborhood) the two other sizes are equal to some $`a\in\{24,27,30,33\}`$, with $`b\le420-8a`$ and $`b=144`$ if $`a=24`$.

## 2. Functions with nonnegative mean

Fix $`p`$. Use the unique representative of each $`f`$ with $`f(p)=0`$. For any linear form $`g`$ in $`f`$ let $`[g]=\omega^{g(f)}`$, with $`\omega`$ a primitive cubic root of unity. Its average over $`F`$ is one for the zero form and zero otherwise. Call a function positive here if it is a linear combination of these characters with nonnegative real coefficients. Such functions have nonnegative average. They are closed under addition, multiplication and conjugation.

Put $`r=r_p`$. Choose one of the two neighbors on each line at $`p`$. Write $`g_1,\ldots,g_7`$ for their evaluation forms. The other seven neighbor forms are their negatives. Set

```math
k_j=[z^j](1+2z)^{7-r}(1-z)^r.
```

The polynomial on the right is the product over $`i`$ of $`1+([g_i]+[-g_i])z`$. Thus each $`k_j`$ is positive, comprising all signed sums from $`j`$ distinct incident lines. In particular $`k_1=14-3r`$.

On any line the three cyclic differences of the evaluations are equal since the three values sum to zero in the ternary field. Call this common linear form a direction, defined up to sign. Summing both signed characters of the direction on each line gives $`3h`$ with $`h=154-b`$. Omitting lines through $`p`$ gives $`t=3h-k_1`$. Thus $`h,t`$ are positive. Also $`9h^2-462`$ is positive, by omitting one cancellation partner for each of the 462 oriented lines.

Let $`m`$ be the size of the color class of $`p`$ and put

```math
S=\sum_v[f(v)],\qquad x=S+\bar S=3m-99,\qquad
s=S\bar S=\frac16\sum_i(3n_i-99)^2.
```

Here $`[f(v)]`$ uses the evaluation at $`v`$ as the linear form. The function $`q=s-99-9h`$ is positive, since it sums the characters of the differences on ordered nonedges. Each line contributes three copies of each oriented direction on its six ordered edges. Also $`x^2-2s=S^2+\bar S^2`$ is positive.

Let $`R`$ be the set of 84 vertices outside the closed neighborhood of $`p`$. Set $`C=1+k_1`$ and $`Z=S-C`$, the sum of the characters on $`R`$. The following three positive functions have integer values.

```math
u=Z+\bar Z=x-2C,\quad
v=2Z\bar Z=2s-2Cx+2C^2,\quad
w=Z^2+\bar Z^2=u^2-v.
```

Two improved lower bounds hold pointwise in the choice of root, averaged over all colorings.

* The mean of $`wk_1`$ is at least 336. Each neighbor of $`p`$ lies on six more lines, each with two points of $`R`$. These 84 lines give 168 ordered pairs in $`Z^2`$ whose evaluations sum to the negative evaluation of that neighbor. Multiplication by $`k_1`$ supplies the cancelling character. The conjugate square gives 168 more.
* The mean of $`vk_2`$ is at least 168. Take a point $`a\in R`$ and its two neighbors $`d,e`$ in the neighborhood of $`p`$. They lie on different lines through $`p`$ since a pair of adjacent vertices has a unique common neighbor. Complete $`a,d`$ and $`a,e`$ to lines with $`y,z\in R`$ respectively. Then $`y\ne z`$ and $`f(y)-f(z)=f(e)-f(d)`$. Each of the 168 ordered choices yields a cancelled character of $`Z\bar Z k_2`$. A fixed ordered pair $`(y,z)`$ can arise from at most two points $`a`$ since any pair has at most two common neighbors. Thus at least 84 distinct ordered pairs contribute, before the factor two in $`v`$.

Finally define $`P=8`$ at the zero element of $`F`$, $`P=-1`$ at a nonzero element with $`m=51`$ and $`r=0`$, and $`P=0`$ otherwise. This has nonnegative mean. Indeed the exceptional nonzero elements give words of half weight 24 after shortening at $`p`$. By [Sections 4–5](README.md#4-no-three-minimum-directions-on-a-projective-line) there are at most four projective directions of these words in a space of dimension at most three, with two signs per direction.

## 3. An integer certificate

For each root use the following score. The coefficients were found by linear programming and rounded. Only the displayed integers enter the check.

```math
\begin{aligned}
D_p(f)={}&67754831P +2003hq+2383(9h^2-462)
 \\&+41028t+4340(wk_1-336)
 \\&+7541uk_2+352(vk_2-168)+549tuk_2
 \\&+(28498u+2004w+235tu+17106h
 \\&\qquad +7300x+949(x^2-2s)+864xh)k_3
 \\&+3206uk_4.
\end{aligned}
```

By Section 2, $`\sum_{p,f}D_p(f)\ge0`$. To bound the same sum from above, fix $`f`$ and sum over $`p`$. The zero element gives 3,635,702,106,894. Every nonzero element gives at most $`-61\,966\,593`$ by the following finite enumeration, implemented in [check_fourier.py](check_fourier.py).

1. Take the three positive multiples of three $`n_i`$ summing to 99 in nondecreasing order. Take $`b`$ in steps of three from 3 through $`7\min_i n_i`$. Compute $`U_i`$ by Section 1.
2. For each class separately, enumerate all histograms $`c_0,\ldots,c_7`$ of nonnegative integers with sums of $`c_r,rc_r,r^2c_r`$ equal to $`n_i,b,U_i`$ respectively. If $`c_0>0`$, impose the last paragraph of Section 1. For efficiency, a residual histogram on indices through $`j`$ with moments $`M,B,U'`$ needs $`B\le jM`$ and $`B^2\le MU'\le MjB`$. At $`j=2`$ the three moments determine all remaining entries.
3. For a fixed class size $`m=n_i`$ and a fixed $`r`$, the score is determined by the profile. Maximize the class sum over the histograms at step 2, and add the three maxima. Each actual coloring is bounded above in this way since its three histograms are among the choices.

There are 108 size and rainbow profiles with at least one histogram in each class, and 31,332 class histograms across them, counting equal classes separately. The largest upper bound occurs at $`(33,33,33)`$ and $`b=189`$. Thus if $`N\ge3^{10}`$,

```math
0\le\sum_{p,f}D_p(f)\le3635702106894-(3^{10}-1)61966593
=-23301276570.
```

This contradiction gives the theorem by the rank identity in [Section 1 of the line-sum argument](README.md#1-lift-the-point-labels). The high ternary ranks remain possible under this test. In particular the argument gives no contradiction for a kernel consisting of the constants.
