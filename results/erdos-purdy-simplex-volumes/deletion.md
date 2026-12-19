# Deleting two vertices and counting the remaining sets

We continue the [weighted reduction](triangles.md) and use its notation for the number $r$ of moving vertices. In the [lifted problem](links.md) the Gram determinant uses columns $`(x_i,h)`$ with fixed $`h\ge0`$. All edges may have different positive constants.

**Result.** The sharp upper bound $`r^{-r}`$ holds through $`r=6`$ at height zero, through $`r=7`$ at positive height, and through $`r=8`$ unpinned. Consequently the Erdős–Purdy leading term holds for simplices through dimension seven. For a prescribed vertex it holds through dimension six. There is no center restriction in these ranges.

The new steps are a second moment for blockers, a finite perturbation at height zero, and a count of sets obtained by deleting two vertices at positive height. The input through $`r=5`$ in the lifted problem is [the offset argument](offsets.md).

## Geometric facts

Restrict to a minimum support among the maximizers as before, so all pairs are covered. In particular no two distinct direction planes meet nontrivially. For an eligible vertex $i$, write $`B_i`$ for its blockers and $`K_i`$ for the blockers with direction plane perpendicular to $`U_i`$. In the unpinned case translate by its center $`c_i`$ throughout the argument for this vertex. In the lifted case the projection of $`c_i`$ onto $`U_i`$ is already zero.

For an edge, put $`N=|B_i\cap E|`$ and $`K=|K_i\cap E|`$.

1. At a sink $i$ we have $`N=0`$. If present as a nonsink then $`N\ge2`$ and $`K\ge1`$. If absent then $`N\ge2+K/2`$.
2. In the **positive-height and unpinned** problems a present nonsink $i$ has $`N\ge3`$.
3. In the lifted problem two distinct edges cannot share $`r-1`$ vertices.

For fact 1 use the [two-blocker rule](links.md#sinks-and-blockers) and the [offset restrictions](offsets.md#two-kinds-of-blockers). The latter also apply unpinned. In fact the proof for the added circle uses the zero weighted sum of the centered offsets, which holds directly here. To spell this out, multiply the matrix identity by the inverse basis on the left and a vector of $`U_i`$ on the right. If no center projects nontrivially to $`U_i`$, all other planes are perpendicular to $`U_i`$, so a present $i$ is a sink. Otherwise the last vertex with nonzero projected center has plane perpendicular to $`U_i`$, by the order on offsets. For an absent $i$ with just one nonperpendicular plane $`U_j`$, the projection of $`c_j`$ equals that of the mean because its predecessors have perpendicular planes. With at most one further projected center, the mean formula makes all center projections collinear with zero. The cross block in the matrix identity would then have rank at most one, impossible since the $`U_i`$ block of $`A_j`$ is invertible and its complementary block has rank two.

For fact 2 let $T_E$ be the matrix in the [dual basis identities](centers.md#the-dual-basis) before any change of metric. The circle at $i$ has $`A_i^TA_i`$ scalar, and $`A_i^T T_E^{-1} A_i`$ is scalar as well. Hence $`A_i^T(I-T_E^{-1})A_i`$ is a nonnegative scalar matrix. If zero, $`T_E^{-1}`$ fixes $`U_i`$ pointwise. Every centered offset is then perpendicular to $`U_i`$, as is every other plane by the dual identity. All centers project to zero there since $`c_i`$ does, so $i$ is a sink. Otherwise the projected centers span two dimensions. If only two centers project nontrivially, their projections are independent. The projected mean lies strictly inside the triangle on zero and these two projections. But the first vertex in the structure order whose plane is not perpendicular to $`U_i`$ has center projecting to the mean, since its centered offset is in the preceding planes. This is impossible. At positive height the extra origin has positive weight and its extra direction plane projects to zero, so this argument is unchanged.

For fact 3 suppose the edges differ in just one vertex. A sink of the first must be present and a sink of the second, which can contain at most one of its blockers. Remove this common sink by the [link projection](links.md#the-link-at-a-sink). The same injective affine map applies to both remainders, so their distinct direction planes still meet trivially. This is all that pair coverage was used for in the two-blocker rule. Repeat until only one vertex per edge remains. The two surviving planes would have to be disjoint except for zero in dimension two, a contradiction.

## The second moment of the offset count

Suppose the weighted maximum is $`\lambda>r^{-r}`$ and put $`t_j=r p_j`$, $`L=r^r\lambda`$. Give edge $E$ probability $`\prod_{j\in E}t_j/L`$. Write $`Z_j`$ for incidence. By the [first derivative test](links.md#the-weight-calculation), $`\mathbb E Z_j=t_j`$. Fix an eligible $i$ and abbreviate

```math
t=t_i,\quad x=\Pr(i\text{ is a sink}\mid Z_i=1),\quad
m=\mathbb E N,\quad k=\mathbb E K,\quad u=\mathbb E(K\mid Z_i=1),
\quad a=\frac{r}{2(r-1)} .
```

We have $`u\ge1-x`$. The [second derivative test](offsets.md#the-second-derivative-test) supplies unit vectors $`w_j`$ such that for distinct vertices

```math
\mathbb E[Z_jZ_l]=\frac{t_jt_l}{2a}(1-w_j^Tw_l).
```

Indeed normalize the positive semidefinite matrix there by its diagonal. Set $`w=\sum_{j\in K_i}t_jw_j`$. Then $`k\ge au`$, $`w_i^T w=k-2au`$, and

```math
\mathbb E\binom K2
=\frac{k^2-\lVert w\rVert^2}{4a}
\le ku-au^2 .
```

Write $`D=\mathbb E[(1-Z_i)(N-2)]`$. When $i$ is absent, $`N-2`$ is an integer at least $`K/2`$, hence at least $`K-\binom K2`$ too. Therefore

```math
2D\ge k-tu,\qquad D\ge k(1-u)-tu+au^2.
```

For $`u\le1`$ the second inequality gives $`D\ge(a-t)u`$. For $`u>1`$ add $`u-1`$ times the first to the second, getting $`(2u-1)D\ge(a-t)u^2`$. Since $`u^2\ge2u-1`$ and $`D\ge0`$, together these give

```math
D\ge (a-t)_+(1-x),\qquad y_+=\max(y,0).
```

## The link bound and height zero

Whenever we have the sharp lifted bound for the relevant links of order $`r-1`$, the [usual calculation](links.md#the-weight-calculation) gives

```math
x\lt\left(\frac{r-t-m}{r-1}\right)^{r-1},
\qquad x\lt \left(\frac{r-2}{r-1}\right)^{r-1}.
```

Indeed $`m\ge2(1-tx)`$. The second bound follows by first excluding $`x\ge1/2`$ as in that calculation. A link at positive height retains positive height, since the line through the removed column cannot meet the other columns' affine space. Its direction has nonzero component in the removed plane and the affine space has nonzero height. An unpinned sink gives positive height as well.

Take $`r=6`$ and height zero, so $`a=3/5`$ and $`x\lt1/3`$. We claim $`x\lt1/5`$. For $`t\le1/2`$ we have

```math
t+m-2\ge t(1-2x)+D\ge 3/5-11x/10 .
```

For $`t\ge1/2`$ use a finite perturbation. As $`k\ge au>2/5`$, decrease the weight $t$ by $`z=2/5`$ and multiply the weights on $`K_i`$ by $`1-z/k`$. The sum of weights is now $`6-2z`$. Maximality and homogeneity bound the new polynomial divided by the old one. Bernoulli's inequality bounds it below, giving

```math
1-2z+z^2 u/k
\le \mathbb E[(1-z Z_i/t)(1-z/k)^K]
\le (1-z/3)^6 .
```

Thus $`u/k\le637171/455625\lt10/7`$. It follows that

```math
t+m-2\ge t(1-2x)+\tfrac12(7/10-t)_+(1-x)\ge 3/5-11x/10,
```

where the middle expression is increasing in $t$ for $`x\lt1/3`$. In both cases the first link bound now requires $`5 x^{1/5}\lt 4-3/5+11x/10`$. This fails at $`x=1/5`$ by taking fifth powers, and the left side increases faster up to $`1/3`$. Hence $`x\lt1/5`$.

For clarity let $S$ and $T$ be the expected numbers of sinks and ineligible vertices. Each edge has at least one sink and at least two vertices which are sinks or ineligible by [the order restriction](links.md#sinks-and-blockers). Therefore $`S\ge1`$, $`S+T\ge2`$, while $`5S\lt6-T`$. This is impossible.

## Positive height

Fact 2 adds $`t(1-x)`$ to the previous lower bound on $m$. Thus

```math
t+m-2\ge t(1-2x)+\max(a,t)(1-x).
```

At $`r=6`$ this suffices for the preceding contradiction without the finite perturbation. Now take $`r=7`$. We prove

```math
x\lt d-g t,\qquad d=\frac{23}{125},\quad g=\frac{33}{200}.
```

In fact the link bound requires

```math
f(x,t)=6x^{1/6}-5+t(1-2x)+\max(a,t)(1-x)\lt0 .
```

For fixed $t$ this is concave in $x$ and is positive at $`x=1/2`$. It suffices to prove $`f(d-gt,t)>0`$. On both intervals cut at $`a=7/12`$ this function of $t$ has strictly negative third derivative and positive derivative at the left endpoint from the right. Its derivative is concave, so the minimum is at an endpoint. The endpoint signs at $`0,a,1`$ and the two derivative signs hold by sixth powers, with [exact arithmetic below](#arithmetic-checks).

## Counting five-sets

Call a vertex eligible if it is a sink somewhere, as before, and put $`U=7-T`$, the sum of the eligible weights $`t_i`$. The estimate just proved implies

```math
g\sum_{i\ \text{eligible}}t_i^2 \lt dU-S .
```

Call an edge good if it has precisely one sink and one ineligible vertex. Put $`s=S-1`$, $`q=S+T-2`$, $`z=s+q`$. Both $s,q$ are nonnegative. The probability of a good edge is at least $`1-z`$, since on any other edge the sum of the two integer excesses is at least one. Moreover

```math
U=6+2s-z,\qquad dU-S=6d-1-(1-2d)s-dz>0 ,
```

so $`0\le z\lt1`$.

On a good edge $E$ with sink $i$, delete $i$ and one of its five eligible nonsinks $j$. Sum $`1/t_j`$ over the five choices, defining the sum to be zero off the good event. Write $Y$ for its expectation. Cauchy–Schwarz over edges and choices of $j$ gives

```math
25(1-z)^2
\le Y\ \mathbb E\left[\mathbf{1}_{\text{good}}
\sum_{j\ \text{eligible nonsink in } E} t_j\right]
\le Y\sum_{j\ \text{eligible}} t_j^2 .
```

Here the last inequality uses $`\mathbb E Z_j=t_j`$.

For fixed $i$ the five remaining vertices determine $j$ uniquely by fact 3. Their weights thus enter $`L Y`$ through the product of those five weights times $`t_i`$, at most once per five-set. The five vertices lie outside $`B_i\cup\{i\}`$, a set of available weight

```math
7-t-m\le5-a(1-d)=R .
```

Exactly one is ineligible. If the actual available ineligible and eligible weights are $v,w$, the sum of these products of five weights is at most

```math
\frac{v w^4}{4!}\le\frac{R^5}{5!}(4/5)^4\lt\frac{79}{5}(4/5)^4=C .
```

Consequently $`Y\lt CU`$ since $`L>1`$. Combining the estimates yields

```math
25g(1-z)^2\lt CU(dU-S)
 \le C(6-z)(d(6-z)-1).
```

For the last step keep $z$ fixed and decrease $s$ to zero. The derivative of $`U(dU-S)`$ with respect to $s$ is $`2(dU-S)-(1-2d)U\lt0`$ throughout, since $`dU-S\le6d-1`$ and $`U>5`$. The last display is impossible. Subtracting its last expression from its first gives a quadratic with positive leading coefficient and negative discriminant. This proves the lifted result at order seven with positive height.

## Unpinned orders seven and eight

The positive-height link bound is now available in each case. Fact 2 again gives $`t+m-2\ge a(1-x)`$. At both orders $`x\lt1/2`$ and hence

```math
x\lt\left(\frac{r-2-a/2}{r-1}\right)^{r-1}\lt\frac{2}{r-1}.
```

Now $`S\ge2`$ and $`S+T\ge3`$, while $`(r-1)S\lt2(r-T)`$. These inequalities contradict one another. This finishes the proof by the weighted reduction and the orthogonal-circle examples.

## Arithmetic checks

The [exact checker](verify.py) tests the rational comparisons. For the positive-height derivative signs with $`y=d-gt`$, the derivative from the right is $`-g y^{-5/6}`$ plus $`1-2y+(2t+a)g`$ at zero or $`2-3y+3tg`$ at $a$. For the final quadratic the leading coefficient is $`9169409/3125000`$ and the discriminant is $`-8109824/9765625`$. These computations check just the endpoint arithmetic and polynomial signs. The geometric and counting arguments above are written proofs.
