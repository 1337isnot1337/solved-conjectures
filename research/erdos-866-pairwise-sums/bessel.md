# An upper coefficient for the pairwise sums problem

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1364>

Let $`F_r(n)`$ be the maximum size of a subset of $`[1,n]`$ containing no complete set of pairwise averages of $r$ distinct **integer** roots. Roots may lie outside this interval. Equal averages from different pairs are allowed.

**Claim.** For fixed $`r\ge5`$ put $`d=2^{r-5}`$, $`\gamma=1-1/(8d)`$. Then
```math
 \limsup_{n\to\infty} F_r(n)n^{-\gamma}
 \le \left(\frac{789}{1000}d^{-1/8}\right)^{1/d}. \tag{1}
```

[Koch, *Translated Differences and a Fibonacci Threshold in Erdős Problem 866*](https://doi.org/10.5281/zenodo.25128830), Sections 3–4, proves the same estimate with $`(19/20)2^{-1/4}=0.798851\ldots`$ in place of $`0.789`$. The proof below uses his translated difference bound, short shifts, projection method and triangular weight. The change is to apply the projection one intersection earlier. An estimate for [translated triples](https://github.com/1337isnot1337/solved-conjectures/blob/deecbeee71aba4596a96efa1968b6450fbeeb152/research/erdos-866-pairwise-sums/triples.md) gives the required small inner product at this stage.

For $`k=r+2`$ let $`g_k(N)`$ be the least surplus over $N$ forcing all sums of two different members of a set of $k$ distinct integers in every subset of $`[1,2N]`$ of that size or larger. By Koch's (3) the bound in (1) applies to $`g_k(N)N^{-\gamma}`$ in the limit superior as well. At seven, the [integer rigidity result](https://github.com/1337isnot1337/solved-conjectures/blob/89d01f7e12df1627274360a8cbe18d0b769a77fd/results/erdos-866-pairwise-sums/rigidity.md) gives the stronger
```math
 \limsup_{N\to\infty} g_7(N)N^{-7/8}\le (789/1000)2^{-7/8}.
```
The order remains open. We make no claim for positive roots or for distinct sums.

## Intersections

Use $`r_X(h)=\#\{x\in X:x+h\in X\}`$, $`T(v)=(1-|v|)_+`$ and $`H=\lfloor\sqrt n\rfloor`$. All error terms can depend on $r$. For $X$ in an interval of $L$ sites the window inequality is
```math
 \sum_e r_X(e)T(e/U)\ge U|X|^2/(L+U).
```
Indeed the sum on the left times the positive integer $U$ counts ordered pairs in all windows of $U$ consecutive sites, with their multiplicities. Apply Cauchy–Schwarz to the window counts. Hence if at most $`O_r(1)`$ positive shifts are excluded and $`U=\lfloor\sqrt L\rfloor`$, some allowed $`a\in[1,U]`$ satisfies
```math
 r_X(a)\ge |X|^2/(L+U)-O_r(|X|/U) \tag{2}
```
for $L$ sufficiently large. Use the window inequality with width $`U+1`$ and the fact that the weights on nonzero shifts sum to $U$.

We use the following consequence of Koch's Lemma 4. Let $`A\subseteq[1,n]`$ avoid the labels of $r$ roots. For $`r-3`$ positive directions having distinct subset sums $V$, let $`W=\{x:x+V\subseteq A\}`$. If $W$ lies in an interval of $L$ sites and $J$ members of $V$ are $`O(\sqrt L)`$, then as $`L\to\infty`$
```math
 |W|\le (J^{-1/2}+o(1))\sqrt L. \tag{3}
```
This is his (9) with any fixed implicit constant. In detail, $`w=|W|=O(\sqrt L)`$ by his weak Sidon bound. For the specified $J$ subset sums $v$, set $`R(e)=\sum_v 1_{e\ne v}r_W(e-v)`$. His (8) gives $`\sum_e(R^2-R)=O_r(w)`$. With $`U=\lfloor L^{3/4}\rfloor`$ and $`U'=U+\max v`$, we have $`U'T((e+v)/U')\ge UT(e/U)`$. The window inequality and $`R\le1+R^2-R`$ give
```math
 J(U/U')\left(Uw^2/(L+U)-w\right)
 \le\sum_e R(e)T(e/U')\le U'+O_r(w).
```
Division by $U$ proves (3).

Suppose (1) fails, or that its right side is attained as a limit. Take sets $A$ along a sequence with $`|A|/n^\gamma`$ at least the stated constant up to $`o(1)`$. Choose $`r-5`$ directions from $`[1,H]`$ by (2), intersecting the current set with its translate at each step. Keep all subset sums distinct by excluding differences of earlier subset sums. Write $F$ for these directions, $V_0$ for their $d$ subset sums and
```math
 B=\{x:x+V_0\subseteq A\},\qquad m=|B|.
```
For $`r=5`$ this means $`B=A`$. At each step the input is at least of order $`n^{7/8}`$, so iteration gives
```math
 d^{1/8}m/n^{7/8}\ge 789/1000-o(1).
```

Write $`S_a=\{x\in B:x+a\in B\}`$. Call $a$ admissible if $`a\in[1,H]`$ and adjoining it to $F$ preserves distinct subset sums. Put $`K=2^{-1/2}`$, $`J_0=2^{-1/4}`$. We need three uniform bounds
```math
\begin{aligned}
 s_a:=d^{1/4}|S_a|/n^{3/4} &\le K+o(1),\\
 r_{S_a}(h)&\le n^{1/2}\left(K d^{-1/2} T(h/n)^{1/2}+o(1)\right),\\
 r_B(h)&\le n^{3/4}\left(J_0 d^{-1/4} T(h/n)^{3/4}+o(1)\right). \tag{4}
\end{aligned}
```
Here $a$ is admissible and $`0<|h|<n`$ in the last two lines. Exclude any $h$ for which adjoining $`|h|`$ to the directions already used in that line gives a repeated subset sum. This costs only $`O_r(1)`$ exceptions per line.

* For the first line choose another direction by (2) on $S_a$ with $`L=n`$. All $4d$ translates in (3) are small, giving $`|S_a|^2/(n+H)-O_r(|S_a|/H)\le ((4d)^{-1/2}+o(1))\sqrt n`$. This first bounds $`|S_a|=O(n^{3/4})`$, then gives the stated constant.
* For the second, take the extra direction $`|h|`$ and use $`L=n-|h|`$. When $`L/n`$ stays bounded below by a positive constant, the $2d$ translates omitting $`|h|`$ are $`O_r(\sqrt L)`$ with a constant depending on that lower bound. When $`L=o(n)`$, the weak Sidon bound $`O(\sqrt L)`$ suffices.
* For the third, first use $`|h|`$, then choose another direction by (2) in length $L$. For $`L/n`$ bounded below use (3) with the $2d$ translates omitting $`|h|`$ and take the square root as for the first line. If $`L=o(n)`$ the same argument with the weak Sidon bound gives $`O_r(L^{3/4})`$ as $`L\to\infty`$, and bounded $L$ is immediate.

Passing to subsequences with $`L/n`$ convergent proves the asserted uniformity. By (2) on $B$ and the first line of (4) we may pass to a subsequence with
```math
 d^{1/8}m/n^{7/8}\to c\ge 789/1000,\qquad c^2\le K.
```
Take a weak limit $`\mu`$ of the uniform probability measures $`\mu_n`$ on $`B/n`$.

## A projection for the penultimate intersection

Take any sequence of admissible $a$ with $`s_a\to s>0`$. Abbreviate $`S=S_a`$, $`l=|S|`$. After passing to a subsequence, let $`\nu`$ be the weak limit of the uniform probability measures on $`S/n`$. Put
```math
 \begin{aligned}
 g(h)&=r_S(h),& p(h)&=\#\{x\in S:x+h\in B\},\\
 P(h)&=n g(h)/l^2,& Q(h)&=n p(h)/(ml).
 \end{aligned}
```
The two counts are precisely the completed squares and translated triples with directions $a,h$. We have
```math
 \sum_h p(h)g(h)\ll_r n^2. \tag{5}
```
Indeed $B$ cannot supply labels of five distinct roots $`u,u+2a,u+2h,u+2b,u+2b'`$ with $`u\in B`$ and $`a,h,b,b'\notin F`$. Adjoin the roots $`u+2f`$ for $`f\in F`$. Their mutual labels lie in $`u+V_0`$, and the mixed labels in $`B+V_0`$, giving the forbidden $r$ roots in $A$. The [translated triple inequality (1)](https://github.com/1337isnot1337/solved-conjectures/blob/deecbeee71aba4596a96efa1968b6450fbeeb152/research/erdos-866-pairwise-sums/triples.md) now bounds each product by $`O_r(n)`$ outside $`h\in F\cup\{0,a\}`$. Each exception costs at most $`l^2`$.

Use $`\langle f_1,f_2\rangle=n^{-1}\sum_{h\in\mathbb Z} f_1(h)f_2(h)`$ and $`T_n(h)=T(h/n)`$. Then
```math
 \begin{aligned}
 \langle P,Q\rangle&\ll_r n^3/(ml^3)=o(1),&
 \|T_n\|^2&\to 2/3,\\
 \langle P,T_n\rangle&\to z=\iint T(x-y)\,d\nu(x)d\nu(y),&
 \langle Q,T_n\rangle&\to q=\iint T(x-y)\,d\mu(x)d\nu(y).
 \end{aligned}
```
Here $z>0$ since a half interval contains at least half the mass. Using (4) and Jensen's inequality with probability weights $`g(h)/l^2`$ gives
```math
 \begin{aligned}
 \|P\|^2&=\frac{n}{l^4}\sum_h g(h)^2
 \le K s^{-2}z^{1/2}+o(1),\\
 \|Q\|^2&=\frac{n}{m^2l^2}\sum_h g(h)r_B(h)
 \le J_0 c^{-2}z^{3/4}+o(1).
 \end{aligned}
```
The second identity counts equal differences of a point of $B$ and a point of $S$ in two ways. The exceptional shifts, including zero, cost $`O_r(n/l^2)`$ and $`O_r(n/(ml))`$ respectively.

Expand the squared norm of $`T_n-(s^2z^{1/2}/K)P-(c^2 q z^{-3/4}/J_0)Q`$. Nonnegativity gives
```math
 \frac{s^2}{K}z^{3/2}+\frac{c^2}{J_0}q^2 z^{-3/4}\le\frac23 .
```
With $`v=z^{3/4}`$ this implies
```math
 \frac{c^2}{J_0}q^2\le\max_{v\ge0}\left(\frac{2v}{3}-\frac{s^2 v^3}{K}\right)
 =\frac{4\sqrt{2K}}{27s}.
```
Since $`J_0\sqrt{2K}=1`$, we obtain $`s q^2\le 4/(27c^2)`$.

Let $`\psi(x)=\int T(x-y)\,d\mu(y)`$ and $`\beta=29/100`$. The inequality $`4\beta(q-\beta)\le q^2`$ yields, uniformly over admissible $a$,
```math
 d^{1/4} n^{-3/4}\sum_{x\in S_a}(\psi(x/n)-\beta)
 \le \frac{1}{27\beta c^2}+o(1). \tag{6}
```
Indeed any contrary sequence has a subsequence on which $`s_a`$ converges. A zero limit makes the left side tend to zero. Otherwise use the preceding argument with $`q=\int\psi\,d\nu`$.

## Averaging over one shift

Choose $`a\in[1,H]`$ with probability $`2(H+1-a)/(H(H+1))`$, and set $`S_a=\varnothing`$ for inadmissible $a$ in this average. As in Koch's Section 4.2, $`\mu`$ has a probability density $`\alpha\in L^2[0,1]`$ and, for continuous $`f\ge0`$,
```math
 c^2\int_0^1 f\alpha^2\le
 \liminf d^{1/4} n^{-3/4}\mathbb E_a\sum_{x\in S_a} f(x/n). \tag{7}
```
To see this, partition $`[0,1]`$ into finitely many intervals $I$ of positive lengths with interior cuts of zero $`\mu`$-mass. Count only pairs inside each interval. For $`m_I=|B\cap nI|`$, the window calculation with width $`H+1`$ gives at least
```math
 \frac{H+1}{H}\frac{m_I^2}{n|I|+H+O(1)}-O_r(m_I/H)
```
such pairs in expectation, allowing for the excluded shifts. Scale and weight by $`\min_{\bar I} f`$ to get the lower bound $`c^2\sum_I(\min_{\bar I} f)\mu(I)^2/|I|`$ in (7). With $`f=1`$, (4) bounds the squared $`L^2`$ norms of the partition densities by $`K/c^2`$. Let the mesh go to zero. The measures converge weakly to $`\mu`$ by uniform continuity of test functions. Weak compactness in $`L^2`$ therefore gives a density $`\alpha`$ with
```math
 c^2\int\alpha^2\le K.
```
Its interval averages tend to $`\alpha`$ in $`L^2`$ by approximation by continuous functions, proving (7).

## The numerical estimate

Write $`h=\alpha-1`$, $`\rho=\|h\|_2`$, $`w=\int(x-1/2)h(x)\,dx`$, all integrals now over $`[0,1]`$. Then
```math
 \rho^2\le K/c^2-1<(37/100)^2,\qquad |w|\le \rho/\sqrt{12}.
```
The concave function $`\psi`$ takes its minimum at an endpoint, so $`\psi\ge 1/2-|w|>\beta`$. Combining (6) and (7) with $`f=\psi-\beta`$ gives
```math
 27\beta c^4 I\le 1,\qquad I=\int \alpha^2(\psi-\beta).
```

Put $`t(x)=\int T(x-y)\,dy=1/2+x-x^2`$, $`\ell=\int h t`$, and $`H_1(x)=\int_0^x h(y)\,dy`$. Since $`\int t=2/3`$ and $`\int(t-2/3)^2=1/180`$, we have $`|\ell|\le\rho/\sqrt{180}`$. Integration by parts gives
```math
 \int h(\psi-t)=2\int H_1^2\ge 2(w^2+3\ell^2).
```
Indeed $`(\psi-t)'=-2H_1`$, both endpoint values of $H_1$ are zero, and $`w=-\int H_1`$, $`\ell=-\int H_1(1-2x)`$. Project onto the orthogonal functions $1$ and $`1-2x`$. Expanding $`(1+h)^2`$ now yields
```math
 \begin{aligned}
 I&\ge 2/3-\beta+3\ell+12\ell^2+4w^2+(1/2-\beta-|w|)\rho^2\\
 &\ge 2/3-\beta-\frac{\rho}{2\sqrt5}+(17/30-\beta)\rho^2-\rho^4/16.
 \end{aligned}
```
Here $`3\ell+12\ell^2`$ is increasing over the indicated range, and $`4w^2-|w|\rho^2\ge-\rho^4/16`$. Replacing $`1/(2\sqrt5)`$ by $`224/1000`$ gives a smaller expression decreasing on $`[0,37/100]`$. At the right endpoint it exceeds $`33/100`$, while
```math
 27\,(29/100)\,(789/1000)^4\,(33/100)>1.
```
This contradiction proves (1).
