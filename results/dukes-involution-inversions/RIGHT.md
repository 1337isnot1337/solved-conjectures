# High inversion counts

Let $`n\ge4096`$, $`N=\binom n2`$, $`2\le i\le N-2`$ and $`d=N-i`$. Here we prove the strict comparison at $`i`$ if $`d\le128`$ or if the tilt with $`\mathbb E L=i`$ has $`z=e^s\ge2`$. We use $`u=1/z`$ and $`x=u^2`$.

## Reversing the path

In the polynomial $`G_n(u)=u^NF_n(1/u)`$ each uncovered vertex $`j`$ has factor $`u^{j-1}`$, and edge $`k`$ has factor $`[k]_x=1+x+\cdots+x^{k-1}`$. Indeed $`N`$ is the sum of all vertex costs $`j-1`$, and on an edge they total $`2k-1`$, the largest digit. The reversed random variable counts deficiency $`N-L`$. For $`f`$ uncovered vertices, their positions have the form

```math
 j_l=l+2r_l,\qquad 0\le r_1\le\cdots\le r_f\le(n-f)/2.
```

The parity requirement is $`f\equiv n\pmod2`$. Exactly these lists permit filling the gaps by edges and the filling is unique. Put $`c_f=f(f-1)/2`$, $`R=\sum r_l`$. The total uncovered cost is $`C=c_f+2R`$. For given $`f,R`$ there are at most $`p_R`$ lists, where $`p_R`$ is the partition number and $`p_0=1`$. We can always use $`p_R\le2^{R-1}`$ for $`R\ge1`$ by counting ordered compositions.

Conditioning on the parity of the deficiency specifies $`f\bmod4`$, since $`c_{f+2}-c_f=2f+1`$ is odd. Write $`f_0\in\{0,1,2,3\}`$ for the least value consistent with $`n`$ and the parity of $`d`$. Put $`c_0'=c_{f_0}`$, $`m_0=(n-f_0)/2`$. The least possible deficiency of this parity is $`c_0'`$ and it occurs once.

## The last 128 places

Suppose $`d\le128`$ and put $`q=(d-c_0')/2`$. If $`q=0`$ the comparison is strict by the least-deficiency observation. Otherwise $`1\le q\le64`$. We bound the coefficients $`b_j=[u^{c_0'+2j}]G_n`$ for $`j=q-1,q,q+1`$. Set

```math
 m=m_0-\mathbf1_{\{f_0=0\}},\qquad
 B_j=\binom{m+j-1}j,\qquad y_j=\frac{j}{m+j-1}.
```

Here $`m\ge2046`$ and $`0\le y_j\le.031`$. With $`\epsilon=\mathbf1_{\{f_0\gt 0\}}`$ we claim

```math
 \left|b_j/B_j-(1+\epsilon y_j)\right|\le2.3y_j^2. \tag{1}
```

For the list with $`f=f_0,R=0`$, the edge lengths (indices $`k`$ in $`[k]_x`$) are $`f_0+1,f_0+3,\ldots`$. Delete the trivial factor $`[1]_x`$ if it occurs. There are $`m`$ factors left, with distinct indices at least two. Omitting all upper caps on their exponents gives the count $`B_j`$. Imposing the caps costs at most $`\sum_{k\ge2}B_{j-k}\le B_j y_j^2/(1-y_j)`$ by a union bound, using zero for negative indices. If $`f_0\gt 0`$ there is also one list with $`f=f_0,R=1`$, with $`m`$ distinct indices at least one. Its contribution lies between $`B_j(y_j-y_j^2/(1-y_j))`$ and $`B_j y_j`$ by the same argument.

For the upper bound, every further increase $`f=f_0+4l`$ with $`l\ge1`$ decreases the number of edges to at most $`m`$ and has extra cost $`2t=c_f-c_0'`$ with distinct $`t\ge3`$. At given $`t,R`$ its contribution is at most $`p_R B_j y_j^{t+R}`$. At $`f=f_0`$ the partition bound at $`R\gt 0`$ is needed only for $`f_0\gt 0`$. Thus with $`y=y_j`$,

```math
 b_j/B_j\le 1+\epsilon\frac{y}{1-2y}
   +\frac{y^3}{1-y}\left(1+\frac y{1-2y}\right).
```

These estimates give (1). The positive sequence $`1+\epsilon y_j`$ is concave and hence log-concave. The central square divided by the product of its two neighbors for $`B_j`$ alone is

```math
 \frac{B_q^2}{B_{q-1}B_{q+1}}
 =1+\frac{m-1}{q(m+q)}
 \gt  1+.96/64
 \gt  \left(\frac{1+2.3(.031)^2}{1-2.3(.031)^2}\right)^2.
```

This proves the strict comparison by (1).

## Moment bounds for the reversed path

Now let $`d\ge129`$ and $`z\ge2`$, with $`s`$ chosen to give mean deficiency $`d`$, so $`0\lt x\le1/4`$. We first bound two moments. Write $`\mathbb E_*`$ for expectation conditional on the specified parity. We need

| Range | $`\mathbb E C`$ | $`\mathbb E_* (C-c_0')^2`$ |
| --- | ---: | ---: |
| $`0\lt x\le1/10`$ | at most 2 | at most 2 |
| $`0\lt x\le1/4`$ | at most 9 | at most 25 |

For the conditional bounds, normalize using the list with $`f=f_0,R=0`$. Its edge factors have product at least

```math
 (1-x)^{-m_0}\left(1-\sum_{k\ge1}x^k\right)\ge\tfrac23(1-x)^{-m_0}.
```

Every other product is at most $`(1-x)^{-m_0}`$. Thus each list has probability at most $`(3/2)u^\delta x^R`$ where $`\delta=c_f-c_0'`$ is zero or a distinct cost at least six as $`f`$ varies. For the unconditional bound use instead the minimum $`f=n\bmod2`$ with zero cost. The identical argument gives $`(3/2)u^\delta x^R`$ with $`\delta=c_f`$, now ranging within $`0,1,3,4,5,\ldots`$.

For clarity put $`P_l=\sum_{R\ge0}(2R)^l p_R x^R`$ for $`0\le l\le2`$, with zeroth powers interpreted as one. With $`y=2x`$ the composition bound gives

```math
 P_0\le1+\frac{y}{2(1-y)},\qquad
 P_1\le\frac{y}{(1-y)^2},\qquad
 P_2\le\frac{2y(1+y)}{(1-y)^3}.
```

Write $`D_l(S)=\sum_{\delta\in S}\delta^l u^\delta`$. Use $`S_1=\{0,1\}\cup\{3,4,\ldots\}`$ and $`S_2=\{0\}\cup\{6,7,\ldots\}`$. Then

```math
 \begin{aligned}
 \mathbb E C&\le\tfrac32(P_0 D_1(S_1)+P_1 D_0(S_1)),
 \\ \mathbb E_*(C-c_0')^2&\le\tfrac32(P_0 D_2(S_2)+2P_1 D_1(S_2)+P_2D_0(S_2)).
 \end{aligned}
```

Substituting $`(x,u)=(1/10,1/3)`$ and $`(1/4,1/2)`$ into these monotone bounds gives the table by summing geometric series. In addition

```math
 \Pr_*(f\gt .04n)\le \tfrac32P_0 \sum_{\delta\ge n}2^{-\delta}\le5\cdot2^{-n},
```

because $`f\gt .04n`$ gives $`c_f-3\ge n`$ when $`n\ge4096`$.

## Applying the Fourier estimate

Put $`\beta=2x/(1-x)`$, $`b=4x/(1-x)^2`$, $`T_0=n\beta/2`$ and $`V_0=nb/2`$. For a given matching, the independent digits in deficiency are distributed as $`2h`$ with weights proportional to $`x^h`$, $`0\le h\lt k`$. They are translates of the [digits at tilt](PATH.md) $`-s`$. Their means are $`\beta-2kx^k/(1-x^k)`$. Consequently the conditional mean $`A`$ and variance $`V`$ satisfy

```math
 \begin{aligned}
 C-\frac{\beta f}{2}-\frac{2x}{(1-x)^3}
 &\le A-T_0\le C,
 \\ V_0-b(f/2+3)&\le V\le V_0 .
 \end{aligned}
```

Indeed the mean corrections sum to at most $`2\sum_{k\ge1}kx^k/(1-x)`$. The variance correction per digit is $`4k^2x^k/(1-x^k)^2`$, whose sum divided by $`b`$ is at most $`\sum_{k\ge1}k^2 x^{k-1}=(1+x)/(1-x)^3\le3`$.

As $`C\ge c_f`$ and $`\beta\le2/3`$, the left bound on $`A-T_0`$ is at least $`-B`$ with $`B=\beta/2+2x/(1-x)^3`$. Taking unconditional expectations gives $`-B\le d-T_0\le\mathbb E C`$. Therefore

```math
 \big(\mathbb E_* |A-d|^2\big)^{1/2}
 \le B+\max(3,\mathbb E C)+\sqrt{\mathbb E_*(C-c_0')^2}.
```

If $`x\le1/10`$, this is at most 5 since $`B\lt .39`$. We have $`V_0=2T_0/(1-x)\ge2(d-2)\ge250`$. If $`x\ge1/10`$, the mean displacement bound is at most 16 since $`B\lt 1.52`$ and $`V_0\ge 4096\cdot .2/.81\gt 1000`$.

On $`f\le.04n`$ we have $`V\ge.95V_0`$ and $`b/V\le2/(.95n)\lt .003`$. Apply [the Fourier estimate](FOURIER.md) to the independent reversed digits with their fixed extra cost. If $`x\le1/10`$ use the first row and $`H=\sqrt{4+9b}\le3`$. For the rest use the second row and $`H\le4.5`$. If $`D_0`$ denotes the corresponding displacement bound 5 or 16, the scaled integral averaged over the required parity is at least

```math
 C_0-\frac{C_2D_0^2+C_1 D_0H+C_3H^2}{.95^{5/2}V_0}
 -(C_0+V_0^{3/2})5\cdot 2^{-n}.
```

Here the scale factor is $`V_0^{3/2}`$. As in [the middle range](MIDDLE.md), we used Cauchy–Schwarz for the linear term and the trivial unscaled integral bound one for the discarded matchings. The fraction is at most $`.63`$ in the first case and $`.87`$ in the second. The final error is less than $`.001`$ since $`V_0\le n`$. Thus the integral is strictly positive. Fourier inversion gives the comparison for the reversed coefficients, which is the original comparison at $`i`$.
