# Common neighbors in the Bollobás–Erdős graph for a fixed irrational parameter

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The graph and the two deviations

Join distinct integers $`i,j\in\{1,\ldots,p\}`$ when

```math
\{\alpha(i-j)^2\}\lt d,
\qquad 0\lt d\lt 1,
```

where braces denote fractional part. Write $`C_p(i,j)`$ for the number of common neighbors of $`i`$ and $`j`$. In Remark 2 of *An extremal problem of graphs with diameter 2* (1975), p. 283, <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=3>, Bollobás and Erdős ask about using every irrational $`\alpha`$ in this construction. Their proposed count requires an error $`o(p)`$ uniform in the two vertices.

For a fixed difference $`j-i`$ the count is asymptotic to $`d^2p`$. When the difference grows with $`p`$, the two quadratic phases can differ by a linear function whose step is very close to an integer. We use the same differences at two different graph orders to produce errors of opposite signs.

Put $`r=\min(d,1-d)`$ and define

```math
A(d)=
\begin{cases}
r^2/2 & 0\lt r\le 1/4,
\\ r/2-1/16-r^2/2 & 1/4\lt r\le 1/2.
\end{cases}
```

**Theorem 1.** Fix an irrational $`\alpha`$, a threshold $`0\lt d\lt 1`$ and a real $`c>1`$. For positive integers $`k`$ set $`p=\lfloor ck\rfloor`$. Then $`A(d)>0`$ and

```math
\begin{aligned}
\liminf_{k\to\infty}\ \min_{1\le i\lt j\le p}\frac{C_p(i,j)}p
&\le d^2-\frac{2A(d)}5,
\\ \limsup_{k\to\infty}\ \max_{1\le i\lt j\le p}\frac{C_p(i,j)}p
&\ge d^2+\frac{2A(d)}5 .
\end{aligned}
\tag{1}
```

The two bounds may use different sequences of orders. Both hold for the count in Remark 2 and for the number of paths of length at most two, with the same witnesses for all three counts on each sequence.

Indeed, let $`a_{ij}`$ be the indicator of the edge $`ij`$. The count in Remark 2 tests the two inequalities at all integers $`1\le t\le p`$, including $`i,j`$, and equals $`C_p(i,j)+2a_{ij}`$. Each common neighbor gives one path of length two, and the direct edge gives one more short path if present. Thus the path count is $`C_p(i,j)+a_{ij}`$.

**Corollary.** In the range $`1\lt c\lt (3+\sqrt5)/2`$ of the paper, there is an $`\epsilon_0(c)>0`$ with $`c^{-1/2}+\epsilon_0(c)\lt 1`$ such that for every fixed irrational $`\alpha`$ there are infinitely many $`k`$ with the following property. Some pair has fewer than $`k`$ short paths simultaneously for every

```math
0\lt d\le c^{-1/2}+\epsilon_0(c).
\tag{2}
```

The graph still has $`dp^2/2+o(p^2)`$ edges. We prove the count formula in Section 2, (1) in Section 3 and the path assertion in Section 4. Section 5 recovers the induced subgraph estimates. Section 6 gives a choice of varying irrational parameters for which all the pair estimates hold.

## 2. An overlap formula uniform in the vertices

Work on the circle $`\mathbb T=\mathbb R/\mathbb Z`$ with normalized length. Let $`I_d=[0,d)`$ and put

```math
F_d(y)=|I_d\cap(I_d+y)|,\qquad g_d(y)=F_d(y)-d^2.
```

With $`\|y\|`$ the distance to the nearest integer and $`x_+=\max(x,0)`$, we have

```math
g_d(y)=(r-\|y\|)_+-r^2,\qquad
\int_{\mathbb T}g_d(y)\,dy=0 .
\tag{3}
```

For $`d\le 1/2`$ the overlap has length $`(d-\|y\|)_+`$. For $`d>1/2`$, use the complementary arcs, since complementing both indicators preserves their covariance. Integrating the overlap over the shift gives $`d^2`$.

**Proposition 2.** More generally, in the graph of order $`p`$ use a real parameter $`\alpha_p`$ with $`\alpha_p\to\alpha`$ irrational. This includes the constant sequence. Put $`\beta_p=2\alpha_p`$, $`q=j-i`$ and $`m=(i+j)/2`$. As $`p\to\infty`$,

```math
\begin{aligned}
\deg(i)&=dp+o(p),
\\ \frac{C_p(i,j)}p
&=\frac1p\sum_{t=1}^p F_d\big(\beta_p q(t-m)\big)+o(1).
\end{aligned}
\tag{4}
```

For each such parameter sequence the degree estimate is uniform in all vertices and the common-neighbor estimate in all distinct pairs. Both are uniform in $`0\lt d\lt 1`$.

**Proof.** Write $`E(x)=\exp(2\pi\mathrm i x)`$. First, if $`\gamma_p`$ tends to an irrational number, then

```math
\sup_{\theta\in\mathbb R}
\left|\frac1p\sum_{t=1}^p E(\gamma_p t^2+\theta t)\right|\longrightarrow0 .
\tag{5}
```

For a fixed positive integer $`H`$, replace each summand $`z_t`$ by $`H^{-1}\sum_{h=1}^H z_{t+h}`$. The mean changes by $`O(H/p)`$ from the endpoints. By Cauchy–Schwarz the squared modulus of the new mean is at most the mean of the squared moduli. Expanding, the diagonal contributes $`1/H`$. For $`h\ne h'`$ the average of $`z_{t+h}\overline{z_{t+h'}}`$ is a unit factor times the normalized geometric sum $`p^{-1}\sum_{t=1}^p E(2\gamma_p(h-h')t)`$. Its frequency tends to a noninteger, so the sum tends to zero uniformly in $`\theta`$. Take $`p\to\infty`$, then $`H\to\infty`$.

Let $`\mu`$ be the empirical probability measure of the points

```math
(X_t,Y_t)=\big(\alpha_p(t-i)^2,\alpha_p(t-j)^2\big)\pmod1,
\qquad 1\le t\le p .
```

Form $`\nu`$ by adding one independent uniform $`u\in\mathbb T`$ to both coordinates of a point sampled from $`\mu`$. Each marginal of $`\nu`$ is uniform. For integers $`h,l`$, the character $`E(hX+lY)`$ has the same average under both measures when $`h+l=0`$. Otherwise its $`\nu`$-average vanishes and its $`\mu`$-average tends to zero uniformly in $`i,j`$ by (5) with $`\gamma_p=(h+l)\alpha_p`$. The linear coefficient is allowed to depend on both vertices. Trigonometric polynomials approximate each continuous function on the two-torus uniformly. Hence the two integrals of any fixed continuous test differ by $`o(1)`$ uniformly in the vertices.

For fixed $`d`$, bound the indicator of $`I_d\times I_d`$ above and below by continuous functions in $`[0,1]`$ agreeing with it outside strips of width $`\eta`$ on either side of the four boundary lines. The strips have total $`\nu`$-mass at most $`8\eta`$ by the uniform marginals. Let $`p\to\infty`$ and then $`\eta\downarrow0`$. This also works for a single coordinate. To obtain uniformity in $`d`$, use a finite grid on $`[0,1]`$ including the empty and full intervals. Both square probabilities are monotone in $`d`$, and for $`\nu`$ the change between consecutive grid points is at most twice their distance. Let the mesh tend to zero.

The single-coordinate estimate gives the degree formula after dropping the vertex itself. Given $`(X_t,Y_t)`$, the probability that both shifted coordinates lie in $`I_d`$ is $`F_d(X_t-Y_t)`$. Now

```math
X_t-Y_t=\beta_p q(t-m)\pmod1.
\tag{6}
```

The square probability under $`\mu`$ differs from $`C_p(i,j)/p`$ by at most $`2/p`$. This proves (4). Summing the degrees and dividing by two gives the claimed edge count.

## 3. Two orders for the same vertex difference

Return to a fixed irrational $`\alpha`$. Infinitely many positive integers $`q`$ admit an integer $`a`$ with

```math
e=2\alpha q-a,\qquad 0\lt |e|\lt 1/q .
```

Indeed, among the $`Q+1`$ fractional parts of $`2\alpha j`$ for $`0\le j\le Q`$, two fall in the same one of $`Q`$ equal half-open subintervals of $`[0,1)`$. Subtraction gives $`1\le q\le Q`$ with $`0\lt |e|\lt 1/Q`$. Bounded denominators cannot give errors tending to zero. Pass to a sequence $`q\to\infty`$ on which the sign $`\sigma`$ of $`e`$ and the parity of $`aq`$ are constant. Put $`b=0`$ for even $`aq`$ and $`b=1/2`$ for odd $`aq`$.

For each $`S\in\{3/2,5/2\}`$ take

```math
k=\left\lfloor\frac{S}{c|e|}\right\rfloor,
\qquad p=\lfloor ck\rfloor .
```

Then $`S/|e|-(c+1)\lt p\le S/|e|`$, so $`p|e|\to S`$ and $`p-q>(S-1)/|e|-(c+1)\to\infty`$. Choose $`i`$ nearest to $`(p+1-q)/2`$ and put $`j=i+q`$. For large $`q`$ these are vertices and their midpoint $`m`$ satisfies $`|m-p/2|\le1`$. Since $`t-i`$ is integral, (6) gives

```math
2\alpha q(t-m)=(a+e)(t-i-q/2)
\equiv b+e(t-m)\pmod1.
```

In particular, the term $`-aq/2`$ can shift the overlap by half a turn. Uniformly for $`1\le t\le p`$ the last expression differs on the circle from $`b+\sigma S(t/p-1/2)`$ by $`o(1)`$. By (3) the function $`g_d`$ is continuous. Subtracting $`d^2`$ in (4) and taking Riemann sums gives

```math
\frac{C_p(i,j)}p-d^2
\longrightarrow
\int_0^1 g_d\big(b+\sigma S(x-1/2)\big)\,dx
=\frac1S\int_{b-S/2}^{b+S/2}g_d(y)\,dy .
\tag{7}
```

To evaluate the last integral, set $`u=\min(r,1/4)`$. By (3),

```math
\int_{-1/4}^{1/4}g_d(y)\,dy
=2\int_0^u(r-y)\,dy-\frac{r^2}{2}
=2ru-u^2-\frac{r^2}{2}=A(d).
```

The second branch of $`A`$ increases from $`1/32`$ to $`1/16`$, so both branches are positive. The other half of a period, from $`1/4`$ to $`3/4`$, has integral $`-A(d)`$.

Delete one full period from the left of the interval in (7) for $`S=3/2`$ and two for $`S=5/2`$. The remaining intervals have length $`1/2`$ and centers $`b+1/2`$ and $`b+1`$, respectively. Thus (7) gives the following limits.

| Parity of $`aq`$ | $`S=3/2`$ | $`S=5/2`$ |
| --- | --- | --- |
| Even | $`-2A(d)/3`$ | $`2A(d)/5`$ |
| Odd | $`2A(d)/3`$ | $`-2A(d)/5`$ |

Either row gives both signs, each of magnitude at least $`2A(d)/5`$. The orders tend to infinity in both columns. Taking the minimum or maximum over all pairs proves (1).

## 4. The short paths required by Bollobás and Erdős

Property $`P(p,k)`$ requires at least $`k`$ paths of length at most two between every two distinct vertices. See pp. 281–282 of the original paper, <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=2>. The construction in Remark 2 takes $`d=c^{-1/2}+\epsilon`$. A surplus of common neighbors at some pairs would be harmless for this purpose.

We give an explicit choice of slack. Write $`d_0=c^{-1/2}`$, $`r_0=\min(d_0,1-d_0)`$ and put

```math
\epsilon_0(c)=\frac{r_0^2}{100},\qquad d_*=d_0+\epsilon_0(c).
```

We have $`A(d)\ge r^2/4`$ on both branches, since on the second $`A(d)-r^2/4=(6r-1)(1-2r)/16\ge0`$. As $`\epsilon_0(c)\lt r_0/2`$, we have $`\min(d_*,1-d_*)>r_0/2`$. Consequently

```math
d_*^2-\frac1c=(d_*+d_0)\epsilon_0(c)\lt\frac{r_0^2}{50}
\lt\frac{r_0^2}{40}\lt\frac{2A(d_*)}5 .
```

For any fixed irrational $`\alpha`$, use the negative column of the applicable row of the table at $`d=d_*`$. The short-path count divided by $`p`$ has limit strictly below $`1/c`$, whereas $`k/p\to1/c`$. Hence even counting a possible direct edge we have fewer than $`k`$ such paths for all sufficiently large terms of this sequence. Decreasing the threshold can only remove edges. The same pair therefore witnesses failure throughout (2), including eventually along any choice $`d=d_0+o(1)`$. Extending the edge rule to nonpositive thresholds gives no edges, so the same failure holds there as well. The argument for this corollary works for every fixed $`c>1`$.

For comparison, if $`d>(1+1/c)/2`$ is fixed, the two neighborhoods have intersection of size at least $`\deg(i)+\deg(j)-p=(2d-1)p+o(p)`$ uniformly by (4). This exceeds $`k`$ for all sufficiently large $`k`$. The failure in (2) concerns a particular construction. The asymptotic extremal theorem of Bollobás and Erdős and the separate question about extremal graphs in Remark 1 are unaffected.

## 5. Exceptional differences and jumbledness

Assume again that $`\alpha_p\to\alpha`$ irrational, as in Proposition 2. Put

```math
D_p(x)=\frac1p\sum_{t=1}^p E(tx).
```

The Fourier coefficients of the overlap $`F_d`$ are the squared moduli of those of $`\mathbf 1_{I_d}`$, by integration in the shift. The constant coefficient is $`d^2`$. For $`h\ne0`$ the coefficient is $`\sin^2(\pi hd)/(\pi^2 h^2)`$, so the series converges absolutely with a tail bounded uniformly in $`d`$. Since $`F_d`$ is continuous, this series represents it everywhere. Formula (4) becomes

```math
\frac{C_p(i,j)}p-d^2=
\sum_{h\in\mathbb Z\setminus\{0\}}
\frac{\sin^2(\pi hd)}{\pi^2 h^2}
E(-h\beta_p qm)D_p(h\beta_p q)+o(1).
\tag{8}
```

For $`x\notin\mathbb Z`$, geometric summation and $`|\sin(\pi x)|\ge 2\|x\|`$ give

```math
|D_p(x)|\le \min\left(1,\frac1{2p\|x\|}\right).
```

At integral $`x`$ the value is one. For each fixed positive $`q`$, every nonzero frequency $`h\beta_p q`$ tends to a noninteger. Thus (8) tends to zero uniformly in $`d`$ and in the location of a pair with that difference.

**Proposition 3.** For every $`\eta>0`$, there are only $`o(p)`$ positive differences $`q\lt p`$ for which some pair of that difference and some threshold $`d`$ satisfy $`|C_p(i,j)/p-d^2|\ge\eta`$. Moreover there are numbers $`\lambda_p=o(p)`$ such that for every threshold and every vertex set $`U`$ the number $`e(U)`$ of induced edges satisfies

```math
\left|e(U)-d\binom{|U|}{2}\right|\le\lambda_p |U|.
\tag{9}
```

**Proof.** Choose $`H`$ large enough that the tail of (8) beyond $`|h|=H`$ is less than $`\eta/4`$. For large $`p`$ the error term is also less than $`\eta/4`$ in absolute value. Since the coefficient bounds $`1/(\pi^2h^2)`$ sum to less than one, at least one $`1\le h\le H`$ must satisfy $`|D_p(h\beta_p q)|\ge\eta/2`$ at an exceptional difference. In particular,

```math
\|h\beta_p q\|\le \frac1{\eta p}.
```

For a fixed such $`h`$, any two different solutions in $`q`$ must be arbitrarily far apart as $`p`$ grows. Otherwise some fixed positive difference $`a`$ between solutions would recur along a subsequence, giving $`\|h\beta_p a\|\le 2/(\eta p)`$ and hence $`2h\alpha a\in\mathbb Z`$. This contradicts irrationality. The number of solutions in $`[1,p)`$ is therefore $`o(p)`$ for each of the finitely many $`h`$. Each vertex has at most two partners for each difference, so it has only $`o(p)`$ exceptional partners, uniformly in the vertex.

Let $`B`$ be the adjacency matrix minus $`dJ`$, with $`J`$ the all-ones matrix. For $`i\ne j`$,

```math
(B^2)_{ij}=C_p(i,j)-d\big(\deg(i)+\deg(j)\big)+d^2p
=C_p(i,j)-d^2p+o(p)
```

uniformly by (4). Every entry of $`B^2`$ has absolute value at most $`p`$. In each row, the diagonal and the exceptional entries contribute $`o(p^2)`$ to the sum of absolute values. The remaining entries contribute at most $`\eta p^2+o(p^2)`$. Sending $`\eta`$ to zero gives maximum absolute row sum $`o(p^2)`$ uniformly in $`d`$. This bounds the spectral radius of $`B^2`$, which is $`\|B\|_{\mathrm{op}}^2`$ by symmetry. Consequently

```math
\big|2e(U)-d|U|^2\big|
=\big|\mathbf 1_U^{\mathsf T}B\mathbf 1_U\big|
\le\|B\|_{\mathrm{op}}|U| .
```

Taking $`\lambda_p=1+\frac12\sup_{0\lt d\lt1}\|B\|_{\mathrm{op}}`$ proves (9). In the terminology of Thomason, p. 177, <https://www.dpmms.cam.ac.uk/~agt2/bcc.pdf#page=5>, this is $`(d,o(p))`$-jumbledness. For small moving $`d`$, the error here is absolute, with no assertion that it is $`o(d^2p)`$.

## 6. Varying irrational parameters can succeed

In Remark 2, <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=3>, Bollobás and Erdős credit Cassels with a choice depending on $`p`$, the reciprocal of the least prime at least $`p`$. Theorem 1 leaves this choice untouched. In fact one can require all the varying parameters to be irrational and their limit to be any prescribed irrational.

**Proposition 4.** For every irrational $`\alpha`$ there are irrationals $`\alpha_p\to\alpha`$ for which

```math
\sup_{0\lt d\lt1}\ \max_{1\le i\lt j\le p}
\left|\frac{C_p(i,j)}p-d^2\right|\longrightarrow0 .
\tag{10}
```

**Proof.** Write $`2\alpha=b_0+\xi`$, with $`b_0`$ integral and $`0\lt\xi\lt1`$. For large $`p`$ let $`L`$ be the largest positive integer with $`L!\le\sqrt p`$. Choose the least $`N\ge p`$ with $`N\equiv1\pmod{L!}`$ and put

```math
a=\lfloor L\xi\rfloor\,\frac{N-1}{L},
\qquad
\alpha_p=\frac12\left(b_0+\frac aN\right)+\frac{\sqrt2}{p^3}.
```

We have $`0\le N-p\lt L!\le\sqrt p`$ and $`L\to\infty`$. The first factor of $`a`$ is eventually between 1 and $`L`$, hence divides $`L!`$ and is coprime to $`N`$. The second factor is an integer dividing $`N-1`$ and is also coprime to $`N`$. Thus $`\gcd(a,N)=1`$. Since $`a/N\to\xi`$, these irrational parameters tend to $`\alpha`$. Use $`\alpha`$ itself at the finitely many omitted orders.

Fix a positive frequency $`h`$. Eventually $`h\le L`$ and $`\gcd(h,N)=1`$. For every $`1\le q\lt p`$ the sum of $`E(haqt/N)`$ over $`1\le t\le N`$ vanishes, since $`N\nmid haq`$. Truncating at $`p`$ and dividing by $`p`$ costs at most $`(N-p)/p`$. Replacing $`a/N`$ by $`\beta_p=2\alpha_p`$ adds an integer term to the phase and a perturbation of size at most $`2\sqrt2\,h/p`$ for $`q,t\le p`$. Since $`|E(x)-1|\le 2\pi |x|`$, this gives $`\max_{1\le q\lt p}|D_p(h\beta_p q)|\to0`$. Negative frequencies follow by conjugation. The uniform tail in (8) proves (10).

For the threshold $`d=c^{-1/2}+\epsilon\lt1`$ with fixed $`\epsilon>0`$, the limit in (10) now guarantees $`P(p,k)`$ for all sufficiently large $`k`$, and (4) supplies the edge count. The difference between this conclusion and (2) persists even with the limit of $`\alpha_p`$ specified.

## 7. Comparison with two printed bounds

The survey and book below denote the graph of Section 1 by $`R(n,\alpha,\delta)`$, with $`n=p`$ and $`\delta=d`$. Each attributes its bound to R. G. E. Pinch.

Andrew Thomason, *Random graphs, strongly regular graphs and pseudo-random graphs*, in *Surveys in Combinatorics, 1987*, pp. 173–195, Theorem 5.3 on p. 185, <https://www.dpmms.cam.ac.uk/~agt2/bcc.pdf#page=13>, gives an upper bound of $`\delta^2n+f_\alpha(n)`$ for every pair with $`f_\alpha(n)=o(n)`$. The positive deviation in (1) contradicts this even with $`\delta`$ fixed. Proposition 3 proves the jumbledness assertion in the preceding paragraph of the survey by allowing a sparse set of exceptional differences.

Béla Bollobás, *Random Graphs*, second edition (2001), Chapter 13, <https://doi.org/10.1017/CBO9780511814068.015>, defines the graph on p. 368 and states Theorem 13.17 on p. 369. See <https://www.liutianren.com/discrete/ref/Probabilistic%20Method/Random%20Graphs%20%28B%C3%A9la%20Bollob%C3%A1s%29.pdf#page=386> and <https://www.liutianren.com/discrete/ref/Probabilistic%20Method/Random%20Graphs%20%28B%C3%A9la%20Bollob%C3%A1s%29.pdf#page=387>. The bound there is on the absolute difference between the common-neighbor count and $`\delta^2 n`$, again with one $`f_\alpha(n)=o(n)`$ for all pairs and thresholds. Either deviation in (1) rules this out.

The publisher's extract of Pinch, *A sequence well distributed in the square* (1986), <https://doi.org/10.1017/S0305004100063878>, gives the uniform counting problem. Our comparison concerns the explicit inequalities in the survey and the book. It requires no assumption about the precise statement or proof in the 1986 article.
