# The weighted shadow at the Brown–Erdős–Sós threshold

OpenAI Codex and Cinna Davis, 26 December 2026

In a simple $`r`$-uniform hypergraph, suppose every $`k`$ distinct edges span at least $`(r-2)k+4`$ points. How many edges can it have? At fixed $`r\ge 3`$ and $`k\ge 4`$, let $`b(r,k)`$ be the limit superior of the maximum number of edges divided by $`n^2`$, where $`n`$ is the number of vertices. We prove

```math
 b(r,k)\le\frac{(k-3)(3r-5)}{2r^2(r-1)^2(r-2)}.
```

In particular $`b(r,k)=O(k/r^4)`$ with an absolute constant. The order of the limits matters. We first take the limit superior in $`n`$ for each pair of parameters. For $`r\ge4`$ we give a strictly smaller explicit bound below. One example is

```math
 b(4,4)<\frac{889}{74240}.
```

All these statements allow repeated pairs of vertices in different edges. The question whether $`b(r,k)=0`$ remains open. The estimates are partial results on [Erdős 1178](https://www.erdosproblems.com/1178).

The proof counts edges through each vertex pair **with multiplicity**. For two hyperedges through a common vertex, this puts a bound on the sum of the weights between the two sets of remaining vertices, with few exceptions. Testing this bound on two marked copies of a link gives control of an entire row of the limiting kernel. Finally, sampling an edge and one further point turns the fact that an edge has an integer number of vertices into a strict improvement in the coefficient.

## 1. Constants and statement

Write $`m`$ for the number of edges and $`D_c`$ for the degree of vertex $`c`$. Set

```math
 d=r-1,\quad h=r-2,\quad M=k-3,\quad B=\frac{M}{2h},
 \quad a=\frac{2h}{d},\quad C=1+a .
```

**Theorem.** Let $`U`$ be the unique positive solution of

```math
 (4-a)U=6+2(d-2)U(C-U). \tag{1}
```

Then

```math
 b(r,k)\le\frac{BU}{r^2d},
 \qquad \sum_c D_c^2\le\frac{BU}{d}mn+o_{r,k}(n^3). \tag{2}
```

We have $`U=C`$ for $`r=3`$ and $`U\lt C`$ for $`r\ge4`$. For $`r=4`$ the root is $`(1+\sqrt{13})/2`$. In this case one may replace $`U`$ in (2) by $`2667/1160`$, and in fact

```math
 b(4,k)<\frac{889(k-3)}{74240}. \tag{3}
```

For $`r=3`$, $`k=4`$, the conclusion $`b(3,4)\le1/18`$ is due to Wu and Peng. Their completion matchings suggest our use of two copies of a link. For larger $`r`$ the link consists of sets of size $`d`$. The key is to mark a single vertex in each such set and test against all but the marked vertex in the other set.

## 2. Rooted pairs and the triangle count

Put $`A(x,x)=0`$. For $`x\ne y`$ let $`A(x,y)`$ be the number of edges containing both vertices. We have $`A\le K=k-1`$, since $`k`$ edges through a pair span at most $`hk+2`$ vertices. Hence $`m=O_{r,k}(n^2)`$, each $`D_c=O_{r,k}(n)`$, and only $`O_{r,k}(1)`$ edges meet a given edge at least twice. All implicit constants below may depend on $`r,k`$.

A rooted pair consists of ordered edges $`E,F`$ and a point $`c\in E\cap F`$. Allow $`E=F`$. Apart from $`O(n^2)`$ rooted pairs we have

```math
 E\cap F=\{c\},
 \qquad\sum_{x\in E\setminus\{c\}}\sum_{y\in F\setminus\{c\}} A(x,y)\le M . \tag{4}
```

First discard the pairs with at least two common points. Also discard a pair if an edge covering one of the cross pairs $`x,y`$ meets either $`E`$ or $`F`$ at least twice. For example, choose $`E`$, an edge meeting $`E`$ twice or more, a point $`c`$ in $`E`$, and a point $`y`$ of that edge outside $`E`$. Then $`F`$ contains $`c,y`$ so has at most $`K`$ choices. Interchanging $`E`$ and $`F`$ gives the stated error count.

Each remaining witness to a cross pair is distinct from $`E,F`$ and covers just one cross pair. Several different witnesses to the same pair are counted separately. If the sum were at least $`k-2`$, we could adjoin $`k-2`$ distinct witnesses to $`E,F`$. The union would have size at most $`2r-1+(k-2)h=hk+3`$, a contradiction.

Summing over all rooted pairs, with the trivial bound $`d^2K`$ on the exceptional ones, gives

```math
 \sum_{c,x,y} A(c,x) A(c,y) A(x,y)
 \le M\sum_c D_c^2+O(n^2). \tag{5}
```

The left side is exact because for fixed $`c,x,y`$ the choices of the two rooted edges are independent.

## 3. Pair limits

Consider any sequence of these systems with $`n\to\infty`$. Turn $`A`$ into a kernel $`A_n`$ on the unit square by giving each vertex an atom of measure $`1/n`$. By graphon compactness applied to $`A_n/K`$, pass to a subsequence and relabel so that $`A_n`$ converges in cut norm to a symmetric kernel $`0\le W\le K`$. All integrals use Lebesgue measure. Put

```math
 p_n=\int A_n=\frac{rdm}{n^2},\qquad p=\int W.
```

If $`p=0`$ both conclusions follow on this subsequence from the maximum degree bound and $`\sum D_c=rm`$. Suppose $`p>0`$. Normalize by

```math
 T=W/B,\qquad v(x)=\int T(x,y)\,dy,\qquad q=\int v=p/B.
```

For a kernel $`J`$ write $`t_3(J)=\int J(x,y)J(y,z)J(z,x)\,dx\,dy\,dz`$. Triangle integrals converge by telescoping the product and fixing the third vertex in each difference. Indeed the cut norm controls integrals against a product of two nonnegative functions bounded by one, by integration over level sets. Row integrals converge in $`L^1`$ by testing positive and negative row differences separately, hence also in $`L^2`$ by boundedness. The row integral of $`A_n`$ at $`c`$ is $`dD_c/n`$. Dividing (5) by $`n^3`$ now gives

```math
 t_3(T)\le\frac{2h}{d^2}\int v^2 . \tag{6}
```

Take a uniformly chosen edge with a uniformly random ordering. Conditional on its ordered vertices, sample $`X_1,\ldots,X_r`$ independently and uniformly in their respective atoms. For $`i\ne j`$ the density of $`(X_i,X_j)`$ is $`A_n/p_n`$. Expectations against any **fixed** bounded measurable pair test converge to integrals against $`T/q`$. This follows by approximating the test in $`L^1`$ by linear combinations of rectangle indicators and using the uniform density bound. In particular each single coordinate has limiting density $`v/q`$ in this sense. No joint density bound on all $`r`$ coordinates is required.


## 4. A marked vertex in the link

For $`i\ne j`$ we claim

```math
 \mathbb E\left(\sum_{\ell\ne i,j}T(X_i,X_\ell)-h\right)_+\longrightarrow0,
 \qquad t_+=\max(t,0). \tag{7}
```

Here $`j`$ gives the center and $`i`$ the mark. Fix a dyadic interval $`I`$ of positive length, let $`w_I(y)`$ be the average of $`W(x,y)`$ over $`x\in I`$, and put

```math
 e_I=\int_{I\times[0,1]} |W(x,y)-w_I(y)|\,dx\,dy .
```

For each center vertex $`c`$, give mass $`1/n`$ to every choice of an edge through $`c`$ and a marked vertex on it distinct from $`c`$. Order the remaining $`h`$ vertices uniformly and sample the corresponding atom coordinates as before. Write $`x`$ for the marked coordinate and $`y_1,\ldots,y_h`$ for the others. For fixed $`\varepsilon>0`$, restrict this measure to

```math
 x\in I,\qquad \sum_{\ell=1}^h w_I(y_\ell)>M/2+\varepsilon .
```

Write $`\sigma_c`$ for its mass, $`U_c`$ for its $`x`$-density and $`V_c`$ for the sum of its $`h`$ other marginal densities. With a bar for the average over the $`n`$ possible centers, we have

```math
 U_c\le K\mathbf1_I,\qquad V_c\le hK,\qquad \overline{V_c}\le hK |I| . \tag{8}
```

Indeed the marked vertex occurs on at most $`K`$ edges through the center. A given unmarked vertex occurs with at most $`h`$ choices of mark on each such edge. For the last estimate, fix the unmarked vertex and sum over possible marks. Each pair lies on at most $`K`$ edges with $`h`$ choices of center per edge. Weight each mark by the fraction of its atom in $`I`$. Those fractions sum to $`n|I|`$, which proves (8) on dividing by $`n`$.

Take the product of two copies of this restricted measure at $`c`$. Compare the mark of the first copy with all $`h`$ unmarked vertices of the second and then reverse the roles. For every good rooted pair the two lists occupy disjoint positions in (4), so their combined weight is at most $`M`$. Each exceptional rooted pair costs $`O(1/n^2)`$ before averaging over centers because each edge has just $`d`$ choices of mark. Thus, writing $`\langle J,U,V\rangle=\int J(x,y)U(x)V(y)\,dx\,dy`$, we get

```math
 \overline{\langle A_n,U_c,V_c\rangle}
 \le \frac{M}{2}\overline{\sigma_c^2}+O(1/n),
 \qquad
 \langle w_I,U_c,V_c\rangle
 \ge (M/2+\varepsilon)\sigma_c^2 .
```

In the second integral $`w_I`$ depends only on $`y`$. The cost of replacing $`A_n`$ by $`W`$ is at most $`hK^2\|A_n-W\|_\square`$. By (8), the average absolute error from replacing $`W`$ by $`w_I`$ is at most $`hK^2|I|e_I`$. Consequently

```math
 \limsup_n\overline{\sigma_c}\le K\sqrt{h|I|e_I/\varepsilon}.
```

Sum over a fixed dyadic partition and apply Cauchy–Schwarz. The resulting upper bound is $`K\sqrt{h\sum_I e_I/\varepsilon}`$. Before restriction the measure averaged over centers has total mass $`p_n`$ and, on normalization, is the required edge sample with the center coordinate omitted. In that sample the expected absolute error in replacing the sum of $`W`$ values by the sum of row averages is at most $`hK\sum_I e_I/p_n`$, by the pair density bound.

Refine the partition after taking the limit superior. Dyadic approximation in $`L^1`$ gives $`\sum_I e_I\to0`$. The sums are bounded, so letting $`\varepsilon`$ decrease to zero and dividing by $`B`$ proves (7). This proof allows arbitrary measurable vertex atoms after relabelling.

## 5. A row inequality and an independent point

Fix $`i`$, set $`t_j=T(X_i,X_j)`$ for $`j\ne i`$ and let $`D=d-\sum_{j\ne i}t_j`$. Write $`e_j=(1-t_j-D)_+`$. By (7), $`\sum_j\mathbb E e_j=o(1)`$. Summing $`1-t_j\le D+e_j`$ yields $`(d-1)(-D)_+\le\sum_j e_j`$. If any $`t_j>1`$, at most $`d-1`$ of the deficits $`1-t_j`$ are positive. In all cases

```math
 \sum_j(t_j-1)_+
 =\sum_j(1-t_j)_+-D
 \le (d-2)D+(d-1)(-D)_++\sum_j e_j .
```

Multiply by any fixed bounded nonnegative function of $`X_i`$ and use the pair limits. For almost every $`x`$,

```math
 R(x)=v(x)-\int T(x,y)^2\,dy\ge0,
 \qquad\int T(x,y)(T(x,y)-1)_+\,dy\le(d-2)R(x). \tag{9}
```

Now take an independent uniform point $`Z`$ in the unit interval. Put

```math
 z_i=T(X_i,Z),\quad S=\sum_i z_i,\quad P=\sum_{i\ne j}z_i z_j,
 \quad A_\pm=\sum_i z_i\big(\pm(z_i-1)\big)_+ .
```

Define $`\mu=r\int v^2/q`$ and $`\delta=r\int vR/q`$. Both are nonnegative and $`\mu\ge rq`$. Integrating out $`Z`$ and using the one- and two-coordinate limits gives

```math
\begin{aligned}
 \mathbb E S&\longrightarrow\mu,
 & \mathbb E\sum_i z_i^2&\longrightarrow\mu-\delta,
 \\ \mathbb E P&\longrightarrow rd\,t_3(T)/q\le a\mu,
 &\limsup_n\mathbb E A_+&\le(d-2)\delta .
\end{aligned} \tag{10}
```

The two inequalities use (6) and (9). Also $`\mathbb E(A_--A_+)\to\delta`$. Jensen's inequality on $`S^2`$ now gives $`\delta\le\mu(C-\mu)`$.

For any nonnegative $`z_i`$ we have

```math
 6-4S+P+2A_+\ge0 . \tag{11}
```

Hold the entries above one fixed. The left side is affine in each remaining entry on $`[0,1]`$ separately, so it suffices to test endpoints. If the positive entries are $`1+u_i`$ for $`1\le i\le j`$, with $`u_i\ge0`$, then

```math
 6-4S+P=(j-2)(j-3)+2(j-3)\sum_i u_i+\sum_{i\ne\ell}u_i u_\ell .
```

This is nonnegative for $`j=0`$ or $`j\ge3`$. For $`j=2`$ the linear terms cancel on adding $`2A_+`$. For $`j=1`$ the result is $`2-2u_1+2u_1^2>0`$.

Taking expectations in (11) proves

```math
 (4-a)\mu\le6+2(d-2)\delta\le6+2(d-2)\mu(C-\mu).
```

Hence $`\mu\le U`$. Equation (1) is linear for $`d=2`$ and otherwise a quadratic with roots of opposite signs. Since $`(4-a)C-6=2(d-2)/d^2`$, we obtain the asserted comparison with $`C`$.

Finally $`rq\le\mu`$ gives the edge bound, and convergence of the row degrees gives

```math
 \frac{\sum_c D_c^2}{mn}
 =\frac{r}{dp_n}\int\left(\int A_n(x,y)\,dy\right)^2 dx
 \longrightarrow\frac{B\mu}{d}.
```

This proves (2) by subsequence extraction.


## 6. The four-uniform coefficient

When $`d=3`$, the two moment losses in (10) can be combined more efficiently. For $`x=S-2`$ we have the deterministic inequality

```math
 A_-+\frac23 A_++\frac83 x^2\ge2x-\frac3{20}. \tag{12}
```

Outside $`0\le x\le1`$ the square alone suffices. In this interval at most two entries exceed one. Put $`e=\sum_i(z_i-1)_+`$. Then $`A_+\ge e+e^2/2`$. When $`e\ge x`$, use $`A_-\ge0`$ and minimize the lower bound for $`A_+`$ at $`e=x`$. When $`0\le e\le x`$, the entries truncated at one sum to $`2+x-e`$. Their squared sum is at most $`2+(x-e)^2`$, by concentrating the mass up to the cap one. Therefore $`A_-\ge(x-e)(1-x+e)`$. The resulting lower bound on $`A_-+(2/3)A_+`$ is concave in $`e`$ on $`[0,x]`$. At the two endpoints, adding the square term and subtracting $`2x`$ gives respectively

```math
 \frac53 x^2-x\ge-\frac3{20},
 \qquad 3x^2-\frac43x\ge-\frac4{27}>-\frac3{20}.
```

This proves (12), with equality only at permutations of $`(1,1,3/10,0)`$.

By (10), $`\limsup_n \mathbb E[A_-+(2/3)A_+]\le(8/3)\delta`$. We also have $`\limsup_n\mathbb E(S-2)^2\le4-5\mu/3-\delta`$. Taking expectations in (12) cancels $`\delta`$ and gives

```math
 2(\mu-2)-\frac3{20}\le\frac83\left(4-\frac{5\mu}{3}\right),
 \qquad\mu\le\frac{2667}{1160}.
```

If equality held in the last bound, the nonnegative continuous slack in (12) would tend to zero in mean. The vectors lie in the fixed compact cube $`[0,K/B]^4`$, so their distance to the equality set would tend to zero in probability. This would give $`\mathbb E A_+\to0`$ and $`\mathbb E A_-\to21/100`$. But equality in the first moment estimate in this paragraph requires $`\mathbb E A_+\to\delta`$, since $`\mathbb E(A_--A_+)\to\delta`$. The two requirements contradict one another. Apply this argument to a subsequence attaining the limit superior of the densities, using $`B/(r^2d)=(k-3)/192`$, to get (3).

## 7. Scope and references

The classical [Brown–Erdős–Sós paper, Section 4](https://www.renyi.hu/~sos/1973_Some_Extremal_Problems_on_r_Graphs.pdf#page=7) places the conjectured threshold one point above a quadratic construction. We keep exactly the forbidden union size $`(r-2)k+3`$ throughout. The conclusion concerns the limit at fixed parameters. In [Keevash and Long, Theorem 3](https://arxiv.org/pdf/2007.14824#page=2), the uniformity can be chosen sufficiently large depending on a prescribed linear density.

For linear systems, [Gishboliner and Solymosi, Theorem 1.1](https://arxiv.org/pdf/2606.25931v1#page=2) give leading coefficient $`(k-2)/(r^2((r-2)(k-2)+1))`$. This has order $`r^{-3}`$ for fixed $`k`$. Our estimate has order $`r^{-4}`$ in that comparison and also applies to simple systems. For large $`k`$ relative to $`r`$ one should use the better of the available estimates. We do not assert a uniform finite error term for (2).

We use the shadow and completion-matching ideas of [Wu and Peng](https://doi.org/10.5281/zenodo.25067086). See their [triple-system bound](https://github.com/zxcipo753/brown-erdos-sos-seven-four-below-00673/blob/5b0f159bf46f070846a24cf0dec8495d79000a4c/paper/main.tex#L50-L89) and [rooted comparison](https://github.com/zxcipo753/brown-erdos-sos-seven-four-below-00673/blob/5b0f159bf46f070846a24cf0dec8495d79000a4c/paper/main.tex#L127-L281). Here the weights count actual completions. The mark controls a whole link of sets in place of a matching, and (9) controls entries above one after normalization. For compactness and cut convergence see [Zhao, Chapter 4](https://yufeizhao.com/gtac/).

**Verification.** Separate written AI reviews covered the counting, the marked estimate, the transition to simple systems, and the four-uniform inequality. The arguments have no Lean verification or external peer review. We claim neither optimality nor an exhaustive priority search.

<details>
<summary>Citation</summary>

Please credit OpenAI Codex and Cinna Davis and cite the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1178-densities/WEIGHTED.md) and [project](https://itsdavis.com/). Please credit the earlier results above separately.

</details>
