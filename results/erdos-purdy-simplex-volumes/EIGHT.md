# Equal-volume eight-simplices in eighteen dimensions

OpenAI Codex and Cinna Davis · 26 December 2026

**Theorem.** Fix $`V>0`$. Among sets of $`n`$ distinct points of $`\mathbb R^{18}`$, the maximum number of unordered nine-element subsets whose convex hull is an eight-simplex of Euclidean eight-volume $`V`$ is

```math
g_{18}^{(8)}(n)=(1+o(1))\left(\frac n9\right)^9
\qquad (n\to\infty).
```

The maximum is the same for every positive $`V`$ at each $`n`$. Dilation by $`(V/\Delta)^{1/8}`$ carries the count at $`\Delta>0`$ to the count at $`V`$, and the inverse dilation gives the reverse inequality. Thus one can also maximize over the volume, even if it varies with $`n`$.

This is the case $`k=8`$ of the first conjectural display on p. 248 of P. Erdős and G. Purdy, *Some extremal problems in geometry*, J. Combinatorial Theory A **10** (1971), 246–252, <https://doi.org/10.1016/0097-3165(71)90028-8>. See the definitions on p. 247 at <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=2> and the conjecture at <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3>. The lowercase function has no prescribed vertex. The capital function with an extra fixed vertex, the general conjecture and the planar question at <https://www.erdosproblems.com/1086> remain outside the theorem.

**Lower bound.** Use Oppenheim's application of the Lenz construction. Divide the points as evenly as possible among nine unit circles centered at the origin in mutually orthogonal two-planes. Choose one point on each circle and take differences from the ninth point. Their Gram matrix is $`I_8+\mathbf 1\mathbf 1^T`$, of determinant $`9`$, so the volume is $`3/8!`$. Each transversal counts once. The product of the nine group sizes is asymptotic to $`(n/9)^9`$, and dilation gives the desired volume. With $`m`$ points per circle, the total in this construction is $`9m`$. The general count $`(k+1)m`$ also appears in P. Erdős, *Combinatorial problems in geometry and number theory* (1979), p. 158, <https://users.renyi.hu/~p_erdos/1979-04.pdf#page=10>.

**Upper bound.** A dense family of equal-volume simplices gives a finite family of products of arcs. The arcs on each product turn out to be ellipses. In an auxiliary problem with a common positive height, each product has a circle whose plane is perpendicular to the other factors. It also has a second ellipse with at least one such axis. We show how to remove this second ellipse even when it is noncircular. A single change of metric works for every product on which that axis is perpendicular. Counting both kinds of incidence closes the induction.

## 1. Two weighted problems

A pattern of order $`r`$ consists of a finite simple $`r`$-uniform hypergraph $`H`$ with a nonconstant real analytic arc $`y_i`$ in $`\mathbb R^{2r}`$ on an open interval for each vertex $`i`$. Parameters vary independently. Impose one of the following conditions on every edge $`E`$.

* In the **unpinned** problem the $`r`$ points have constant positive $`(r-1)`$-volume on the product of their arcs.
* At **positive height** there is one $`h>0`$ for the entire pattern. The columns $`(y_i,h)`$ for $`i\in E`$ have constant positive Gram determinant on their product.

In either problem the constants may differ from edge to edge. A Gram determinant of $`r`$ columns is the squared parallelotope volume, or $`(r!)^2`$ times the squared volume of the simplex with the origin adjoined. For $`r`$ unpinned points the Gram determinant of their $`r-1`$ differences from one of them is $`((r-1)!)^2`$ times the squared simplex volume.

For weights $`t_i\ge0`$ with sum $`w`$ put

```math
P_H(t)=\sum_{E\in H}\prod_{i\in E}t_i.
```

We prove $`P_H(t)\le(w/r)^r`$ at positive height for $`1\le r\le8`$, then in the unpinned problem at $`r=9`$. By homogeneity it suffices to take $`w=r`$. The case $`w=0`$ is immediate.

We use two earlier lemmas from the equal-volume work of OpenAI Codex and Cinna Davis. Appendices A and B give their proofs in the forms needed here. Precise source locations appear at the end.

**Lemma 1 (finite reduction).** If $`P_H(t)\le1`$ at total weight $`r`$ for all unpinned patterns in $`\mathbb R^{2r}`$ with one common positive volume, then the limsup of the maximum count for that volume divided by $`n^r`$ is at most $`r^{-r}`$.

**Lemma 2 (ellipse structure).** Suppose $`p\ge2`$ points vary independently on nonconstant real analytic arcs in $`\mathbb R^{2p}`$ and their $`(p-1)`$-volume is constant and positive. Locally, after separate changes of parameter, each arc has the form

```math
y_i=c_i+A_i\binom{\cos\theta_i}{\sin\theta_i}.
```

The $`2p`$ columns of the $`A_i`$ form a basis. There are positive numbers $`b_i`$ and an order of the vertices such that, with $`\mu`$ the $`b_i`$-weighted mean of the centers,

```math
\sum_i b_i A_i A_i^T
=I+\sum_i b_i(c_i-\mu)(c_i-\mu)^T,
\qquad
c_j-\mu\in\sum_{i\prec j}\mathop{\mathrm{im}} A_i .
```

For an unpinned edge apply Lemma 2 directly. For an edge at positive height place its $`r`$ arcs horizontally and add a circle of radius $`h`$ centered at zero in a new orthogonal two-plane. Taking a point of the circle as base gives differences with Gram entries $`y_i^T y_j+h^2`$. This is an unpinned product in dimension $`2(r+1)`$. All centers are horizontal, and the extra center is zero. Restricting the identity to the new plane gives the extra weight $`h^{-2}`$. Projection back to the horizontal space discards the new plane from the predecessor spans.

The ellipse of a vertex is intrinsic to its arc. The affine plane equations and the quadratic equation in that plane extend along the connected arc by analyticity. An infinite subset of a nondegenerate ellipse spans its plane. Substitution of one ellipse's parametrization into a second quadratic vanishing on the arc gives a trigonometric polynomial vanishing identically. Hence the ellipses coincide. Thus $`c_i`$, the plane $`U_i=\mathop{\mathrm{im}} A_i`$ and $`A_i A_i^T`$ are common to all edges containing $`i`$. A right orthogonal factor in $`A_i`$ is immaterial. The numbers $`b_i`$, mean and order may change with the edge.

On one edge put $`z_j=c_j-\mu`$. A star on a sum includes the extra center $`c_0=0`$ of weight $`b_0=h^{-2}`$ at positive height only. Use the same convention for $`\mu`$, so $`\sum_j^\ast b_j z_j=0`$. In the horizontal space we have

```math
T=\sum_{j\in E} b_j A_j A_j^T=I+\sum_j^* b_j z_j z_j^T,
\qquad
A_i^T T^{-1} A_j=\delta_{ij} b_i^{-1} I_2 .
\tag{1}
```

Indeed the blocks $`\sqrt{b_j}A_j`$ form a square basis matrix $`F`$ with $`FF^T=T`$. In the order on the moving vertices,

```math
z_j\in\sum_{\ell\prec j} U_\ell,
\qquad
A_i^T T^{-1} z_j=0\quad(j\preceq i).
\tag{2}
```

In particular, for projection onto any subspace, the first moving plane with nonzero projection has center projecting to the projection of $`\mu`$.

## 2. Incidences with a perpendicular axis

On an edge call a unit vector $`e\in U_i`$ **protected** if it is perpendicular to every other direction plane on the edge and to every $`z_j`$ in the starred sum. At positive height the last condition is equivalent to perpendicularity to all centers, since zero is included. In the unpinned case it is equivalent to perpendicularity to all $`c_j-c_i`$. Call a vertex a **sink** on the edge if its whole plane is protected.

The matrices $`T-I`$, $`I-T^{-1}`$ and $`T^{-1}(T-I)T^{-1}`$ are positive semidefinite with the same kernel, by diagonalizing $`T`$. Their compressions by $`A_i`$ also have the same kernel, since a positive semidefinite quadratic form vanishes exactly on its kernel. The middle compression is

```math
D_i=A_i^T A_i-b_i^{-1} I_2 .
```

If $`v\in\ker D_i`$, then $`T A_i v=A_i v`$. By (1) this vector is perpendicular to all the $`z_j`$ and, using the inverse identity, to all other planes. Conversely a protected vector is fixed by $`T`$ and so arises from this kernel. A circle with a protected axis is therefore a sink. A noncircular ellipse can have only its minor axis protected, since $`D_i`$ is positive semidefinite. Every sink is a circle.

The first and third compressions show that the rank of $`D_i`$ equals each of

```math
\dim\mathop{\mathrm{span}}\{A_i^T z_j\}_j,
\qquad
\dim\mathop{\mathrm{span}}\{A_i^T T^{-1} z_j\}_j ,
```

including the extra term when present. The weighted sum relation eliminates that extra term from either span. By (2) the last moving vertex has rank zero and the penultimate one has rank at most one. In the unpinned problem the weighted sum also kills the sole possible term at the penultimate vertex. We have proved the following facts for $`r\ge2`$.

* At positive height each edge has a sink and at least two distinct vertices with a protected axis.
* Each unpinned edge has at least two sinks.

At positive height we count all incidences with a protected axis. In the unpinned problem we count only sinks. For each vertex $`i`$ let $`H_i`$ be the link consisting of the sets $`E\setminus\lbrace i\rbrace`$ for its counted incidences.

## 3. Removing an ellipse from the whole link

**Lemma 3.** Each nonempty $`H_i`$ is realizable at a common strictly positive height in order $`r-1`$.

For an unpinned sink translate by $`c_i`$ and choose a single point of its circle as base for all its counted edges. All other arcs in the link lie in $`U_i^\perp`$. Every difference from that base has the same component in $`U_i`$, of length equal to the positive radius. Taking its direction as the height axis gives the result over $`\mathbb R^{2r-2}`$.

Now start at positive height. Choose a protected minor unit vector $`e`$ and a major semiaxis vector $`a`$ at $`i`$. For a circle take any orthogonal pair of axes. Both choices can be fixed throughout the link by Section 2. Regard horizontal vectors as having last coordinate zero. The lifted column is

```math
C+a\cos\theta+R e\sin\theta,\qquad C=(c_i,h),
```

where $`R>0`$ is the minor radius. For any counted edge let $`X`$ have the remaining lifted columns, $`G=X^T X`$, and $`Q=I-XG^{-1}X^T`$. The positive full Gram determinant implies that $`G`$ is invertible. We have $`e\perp C,a,\mathop{\mathrm{im}}X`$. The full determinant is

```math
\Delta=\det G\left(\|QC+Qa\cos\theta\|^2+R^2\sin^2\theta\right).
```

Keeping $`X`$ fixed, constancy on an arc makes the linear and quadratic coefficients in $`\cos\theta`$ vanish. Thus

```math
\|Qa\|^2=R^2,\qquad (QC)^T Qa=0,\qquad
\Delta=\det G\left(R^2+\|QC\|^2\right).
```

Let $`P`$ project orthogonally onto $`W=U_i^\perp`$ in the lifted space, with $`U_i`$ embedded horizontally. Put $`Y=PX`$ and $`d=PC`$. The matrix determinant lemma gives

```math
\frac{\det(Y^T Y)}{\det G}
=1-\frac{a^T XG^{-1}X^T a}{\|a\|^2}
=\frac{R^2}{\|a\|^2}>0 .
```

The residual of $`d`$ perpendicular to $`\mathop{\mathrm{im}}Y`$ is $`QC`$. Indeed $`QC`$ is perpendicular to $`a`$ by the mixed coefficient, and perpendicular to $`e`$ and $`X`$. Hence $`QC\in W`$ is perpendicular to $`Y`$, while $`d-QC=P(I-Q)C\in\mathop{\mathrm{im}}Y`$.

On $`W`$ define the positive definite matrix

```math
M=I_W-\frac{dd^T}{R^2+\|d\|^2}.
```

Its least eigenvalue is $`R^2/(R^2+\|d\|^2)`$. A second application of the determinant lemma gives

```math
\frac{\det(Y^T M Y)}{\det(Y^T Y)}
=1-\frac{\|d\|^2-\|QC\|^2}{R^2+\|d\|^2}
=\frac{R^2+\|QC\|^2}{R^2+\|d\|^2}.
```

Consequently

```math
\det(Y^T M Y)=
\frac{R^2}{\|a\|^2(R^2+\|d\|^2)}\,\Delta .
\tag{3}
```

This calculation includes $`QC=0`$ and equal axes. The map $`M^{1/2}P`$ depends only on $`i`$ and the common height. Projection removes exactly the horizontal $`U_i`$, so it is injective on each remaining direction plane in the link by the basis assertion on the corresponding edge. All transformed arcs are analytic and nonconstant.

Projection takes the original height hyperplane onto an affine hyperplane in $`W`$ of dimension $`2r-2`$ missing zero. The invertible map $`M^{1/2}`$ preserves those properties. Choose the unit normal pointing from zero to the nearest point of its image. In orthonormal coordinates the new height is the distance to this hyperplane, strictly positive and the same throughout the link. Equation (3) proves the lemma.

## 4. A maximizing support and its blockers

Suppose the desired bound fails at some order $`r\ge2`$. Take a maximum $`L>1`$ of $`P_H`$ at total weight $`r`$ with the fewest positive coordinates, and restrict the pattern to that support. Every pair occurs together on an edge. Otherwise the polynomial is affine in the split of their combined weight, and an endpoint would preserve the maximum with smaller support. In particular

```math
U_i\cap U_j=\{0\}\quad(i\ne j)
\tag{4}
```

by the basis assertion, even when we compare $`i`$ with a vertex on an edge omitting $`i`$.

Choose a random edge with probability $`\prod_{j\in E}t_j/L`$. Let $`Z_j`$ indicate membership. All first derivatives at the maximum on the support are equal. Euler's identity and $`\sum_j t_j=r`$ give their common value $`L`$. Hence

```math
\mathbb E Z_j=t_j,\qquad 0\lt t_j\le1 .
\tag{5}
```

Write $`x_i`$ for the conditional probability of a counted incidence given $`Z_i=1`$. Set $`x_i=0`$ if $`H_i`$ is empty. Fix a vertex with $`x_i>0`$, abbreviate $`x=x_i`$, $`t=t_i`$, and define its blockers as follows.

* For a noncircular vertex at positive height, let $`e`$ be its protected minor direction. A different vertex is a blocker if its center or plane projects nontrivially onto $`\mathbb R e`$. We have $`e^T c_i=0`$ from some counted edge.
* For a circle use projection onto the entire $`U_i`$. In the unpinned problem translate all centers by $`-c_i`$ first. In either problem the tested center projects to zero. A different vertex is a blocker if its center or plane has nonzero projection.

Here a plane has nonzero projection when its projection is a nonzero subspace. With $`N`$ the number of blockers on an edge, an incident edge is counted exactly when $`N=0`$. We next show that every other edge has $`N\ge2`$.

**Noncircular vertex.** An edge omitting $`i`$ with no blockers would fail to span. Suppose there is just one blocker $`j`$. Only $`c_j`$ can project nontrivially onto $`\mathbb R e`$. If it does, the positive weight of the extra origin puts the projected mean strictly between that projection and zero. But the first plane with nonzero projection has center projecting to the mean by (2). This is impossible, so all centers project to zero and $`Te=e`$.

If $`i`$ is absent, (1) now puts $`e`$ in $`U_j`$, contrary to (4). If $`i`$ is present, $`A_i A_i^T e=R^2 e`$ because $`e`$ is a principal direction. Thus $`b_j A_j A_j^T e`$ belongs to both $`U_i`$ and $`U_j`$, hence vanishes. This gives $`A_j^T e=0`$ and rules out $`j`$ as a blocker.

**Circle.** Among its blockers let $`\mathcal K`$ consist of those whose planes are perpendicular to $`U_i`$, and put $`K=|E\cap\mathcal K|`$. We prove the stronger assertions

```math
\begin{aligned}
Z_i=1,\ i\text{ not a sink}&\quad\Longrightarrow\quad N\ge3,\quad K\ge1,
\\ Z_i=0&\quad\Longrightarrow\quad N\ge2+K/2 .
\end{aligned}
\tag{6}
```

At a present nonsink the compression $`D_i`$ has rank two, so the projected offsets span $`U_i`$. The projected centers therefore span it too. If just two were nonzero they would be independent. The projected mean would lie strictly inside their triangle with zero, since $`i`$ supplies positive weight at zero. This contradicts (2) for the first projecting plane. Thus $`N\ge3`$.

Let $`j`$ be the last moving vertex whose center has nonzero projection. Let $`B_j`$ be the $`j`$th block row of the inverse of the matrix of unscaled blocks $`[A_\ell]_{\ell\in E}`$. Then $`j\ne i`$, so $`B_j v=0`$ for $`v\in U_i`$. Also $`B_j z_\ell=0`$ for moving $`\ell\preceq j`$ by (2). All later centers and any extra origin project to zero. Applying (1) gives

```math
b_j A_j^T v=B_j T v
=\sum_\ell^* b_\ell B_j z_\ell\, z_\ell^T v
=-\mu^T v\sum_\ell^* b_\ell B_j z_\ell=0 .
```

Hence $`j\in\mathcal K`$.

When $`i`$ is absent, some moving plane projects by spanning. If at least two project, $`N\ge2+K`$. Suppose only $`U_j`$ projects. Its center projects to the mean. If $`K\le1`$, at most one further center has nonzero projection. The mean equation expresses the projection of $`c_j`$ as the weighted average of the other projected centers, so all projected offsets lie in a space of dimension at most one. The cross block of $`T`$ relative to $`U_i\oplus U_i^\perp`$ then has rank at most one by the scatter sum in (1). Write $`A_j`$ in these coordinates with upper block $`F`$ and lower block $`G`$. The other expression for $`T`$ gives $`b_j FF^T\succeq I_2`$, and $`G`$ has rank two by (4). Thus the cross block $`b_j FG^T`$ has rank two, a contradiction. This proves $`K\ge2`$ in this case, so $`N=1+K\ge2+K/2`$. This finishes (6).

## 5. Bounds for the probability of a counted incidence

Set $`s=r-1`$ and assume the positive-height bound in order $`s`$. By (5), $`m=\mathbb E N`$ is the total weight of the blockers. Write $`t^{(i)}`$ for the weights inherited by the vertices of $`H_i`$. No blocker occurs in this link. Summing the probabilities of counted edges gives $`tP_{H_i}(t^{(i)})/L=tx`$. Lemma 3 therefore gives

```math
x\lt Lx=P_{H_i}(t^{(i)})\le
\left(\frac{r-t-m}{s}\right)^s .
```

The strict inequality uses $`x>0`$ and $`L>1`$. The link is nonempty, so its available mass is positive. Section 4 gives $`m\ge2(1-tx)`$, whence

```math
0\lt s x^{1/s}\lt r-t-m\le r-2+(2x-1)t .
\tag{7}
```

If $`1/2\le x\le1`$, (5) and (7) imply

```math
x\lt \left(1+\frac{2x-2}{s}\right)^s
\le \exp(2x-2)\le x .
```

The last inequality follows since $`\log x-2x+2`$ decreases to zero on this interval. Thus $`x\lt1/2`$ and the rightmost side of (7) is strictly below $`r-2`$. At $`r=2`$ this is already impossible. For $`r\ge3`$ we obtain

```math
x\lt q_r=\left(1-\frac1s\right)^s .
\tag{8}
```

**Improvement for a circle.** We prove

```math
t+m-2\ge a(1-x),\qquad a=\frac{r}{2s}.
\tag{9}
```

For real $`v_j`$ with $`\sum_j t_j v_j=0`$, vary the weights to $`t_j(1+\epsilon v_j)`$. Nonpositivity of the quadratic coefficient at the maximum gives

```math
\mathbb E\left(\sum_j v_j Z_j\right)^2\le\sum_j t_j v_j^2 .
```

Subtracting the weighted mean from an arbitrary $`v`$ and using $`\sum Z_j=r`$ gives a positive semidefinite matrix with entries

```math
t_j\delta_{j\ell}+\frac{s}{r}t_j t_\ell-\mathbb E[Z_j Z_\ell].
```

Its diagonal entries are $`(s/r)t_j^2>0`$. Scaling to unit diagonal gives the Gram matrix of unit vectors $`w_j`$ satisfying

```math
\mathbb E[Z_j Z_\ell]=\frac{t_j t_\ell}{2a}(1-w_j^T w_\ell)
\qquad(j\ne\ell).
```

Put $`k=\mathbb E K`$, $`u=\mathbb E[K\mid Z_i=1]`$ and $`w=\sum_{j\in\mathcal K}t_jw_j`$. By (6), $`u\ge1-x`$. The pair formula gives $`w_i^T w=k-2au`$. Since $`\|w\|\le k`$, we obtain $`k\ge au`$ and

```math
\mathbb E\binom K2
=\frac{k^2-\|w\|^2}{4a}
\le\frac{k^2-(k-2au)^2}{4a}=ku-au^2 .
```

Let $`D=\mathbb E[(1-Z_i)(N-2)]`$. On omitted edges $`N-2`$ is an integer at least $`K/2`$, so it is also at least $`K-\binom K2`$. Indeed the latter is one for $`K=1,2`$ and nonpositive otherwise. Thus $`D\ge0`$ and

```math
2D\ge k-tu,\qquad
D\ge k-tu-\mathbb E\binom K2\ge k(1-u)-tu+au^2 .
```

For $`u\le1`$ the second bound with $`k\ge au`$ yields $`D\ge(a-t)u`$. For $`u>1`$ add $`u-1`$ times the first bound to the second, obtaining $`(2u-1)D\ge(a-t)u^2`$. Since $`u^2\ge2u-1`$, both cases give $`D\ge\max(a-t,0)(1-x)`$. This argument includes $`t=1`$ without conditioning on absence.

On incident edges (6) gives $`\mathbb E[Z_i(N-2)]\ge t(3(1-x)-2)`$. Hence

```math
t+m-2\ge t(1-2x)+\max(a,t)(1-x)\ge a(1-x),
```

where $`x\lt1/2`$ was proved first. This proves (9). Combining it with (7) shows that every circle with $`x>0`$ satisfies

```math
f_r(x)=s x^{1/s}-(s-1)+\frac{r}{2s}(1-x)\lt0 .
\tag{10}
```

## 6. Closing the induction

At positive height the bound in order one follows by summing the weights. For each $`2\le r\le8`$ assume it in order $`r-1`$ and suppose a violating maximum exists. A sink exists by Section 2, so (7) already rules out $`r=2`$.

For $`3\le r\le8`$, AM–GM on $`s`$ copies of $`1-1/s`$ and one copy of $`1`$ gives $`q_r\le q_{r+1}`$. Consequently

```math
q_r\le(6/7)^7\lt17/50,
\qquad 50\cdot6^7=13996800\lt14000231=17\cdot7^7 .
```

For circles, AM–GM gives $`s x^{1/s}+1\ge(s+1)x^{1/(s+1)}`$, and $`r/(2s)`$ decreases with $`r`$. Thus $`f_r(x)\ge f_8(x)`$ on $`(0,1]`$ for these orders. Both $`f_8`$ and $`f_9`$ are strictly increasing there since $`x^{1/s-1}\ge1>r/(2s)`$ at those orders. To check the first endpoint, use

```math
(99/125)^7=(4/5)^7(99/100)^7
\lt(21/100)(14/15)=49/250 .
```

Indeed $`(4/5)^7\lt21/100`$ by multiplication and $`(99/100)^7\le1-7/100+21/10000\lt14/15`$ by the alternating binomial expansion. Thus

```math
f_8(49/250)>7(99/125)-6+\frac47(201/250)=\frac3{875}>0 .
```

It follows from (10) that $`x_i\lt49/250`$ for circles, while $`x_i\lt17/50`$ for noncircular vertices by (8). Both bounds include $`x_i=0`$.

Let $`S`$ be the expected number of sinks and $`T_0`$ the sum of the weights of noncircular vertices. By (5), vertex $`i`$ contributes $`t_i x_i`$ to the expected number of counted incidences. Every circle so counted is a sink. Section 2 gives

```math
1\le S\lt(49/250)(r-T_0),\qquad
2\le S+(17/50)T_0 .
```

The first inequality is strict on the right since there is positive circle weight. Eliminating $`T_0`$ gives

```math
2\le S+(17/50)T_0
\lt S+\frac{17}{50}\left(8-\frac{250}{49}S\right)
=\frac{136}{50}-\frac{36}{49}S
\le\frac{136}{50}-\frac{36}{49}\lt2 .
```

This contradiction proves the positive-height bound through order eight.

Finally suppose there is a violating unpinned pattern of order nine. Each counted link has positive height and order eight, so the calculation through (10) applies. Since $`(33/40)^2\lt681/1000`$ and $`(681/1000)^2\lt47/100`$, we have $`(33/40)^8\lt(47/100)^2\lt2/9`$. Thus

```math
f_9(2/9)>8(33/40)-7+\frac9{16}\left(1-\frac29\right)=\frac3{80}>0 .
```

Every vertex now has $`x_i\lt2/9`$, including those never counted. The expected number of sinks is $`\sum_i t_i x_i\lt9(2/9)=2`$, contradicting the two sinks on every edge. Lemma 1 gives the asserted upper bound and completes the proof of the theorem.

## Appendix A. From finite sets to products of arcs

We prove Lemma 1. Put $`d=2r`$ and let $`b_0`$ be the limsup in the lemma. If $`b_0=0`$ there is nothing to prove. Otherwise fix $`0\lt b\lt b_0`$. Choose a subsequence of maximizing sets with normalized counts tending to $`b_0`$. For fixed $`m\ge r`$ the expected count in a uniform $`m`$-subset, divided by $`m^r`$, tends to

```math
b_0\frac{(m)_r}{m^r},
\qquad (m)_r=m(m-1)\cdots(m-r+1),
```

since each edge is retained with probability $`(m)_r/(n)_r`$. Fix $`m`$ large enough that this limit exceeds $`b`$. The normalized count is bounded by one, so a positive fraction of the injections of $`m`$ labels have more than $`bm^r`$ edges. There are only finitely many labeled patterns. On a further subsequence one fixed such pattern occurs on at least $`\delta n^m`$ ordered injections for some $`\delta>0`$.

For any fixed $`s`$, a positive density of tuples in $`m`$ parts of size $`n`$ contains a product of $`s`$ choices per part for all sufficiently large $`n`$. To see this, induct on $`m`$, starting with one part. At density at least $`\delta`$, at least a $`\delta/2`$ fraction of prefixes have at least $`\delta n/2`$ last-coordinate extensions, by averaging. A uniformly chosen $`s`$-subset of the last part is contained in the extensions of each such prefix with probability at least

```math
\binom{\lfloor\delta n/2\rfloor}{s}\bigg/\binom ns ,
```

bounded below by a positive constant for large $`n`$. Some such subset therefore has a positive density of common prefixes, to which the induction applies. Use this with $`m`$ copies of the point set and $`s=3^d+1`$. Injectivity forces the resulting sets of choices to be pairwise disjoint.

For each set $`P`$ of choices, let $`Z(P)`$ be the common real zero set of all polynomials of degree at most two vanishing on $`P`$. We show that $`Z(P)`$ contains a nonconstant real analytic arc. Let $`F`$ be a sum of squares of a basis of those polynomials. If $`Z(P)`$ were finite, take disjoint small closed balls about all its points. The minimum of $`F`$ on the union of their boundaries is positive. For sufficiently small $`\epsilon>0`$ the polynomial

```math
F+\frac{\epsilon}{4}\sum_{j=1}^d x_j^4
```

therefore has a minimum in the interior of every ball, giving at least $`3^d+1`$ distinct critical points.

Put $`f_j=\partial_j F+\epsilon x_j^3`$. In the vector space of polynomials of degree at most $`2d+1`$, start with the monomial basis. For each monomial $`M`$ divisible by some $`x_j^3`$ choose one such $`j`$ and replace $`M`$ by $`(M/x_j^3)f_j`$. Each replacement has leading term $`\epsilon M`$ as a polynomial in $`\epsilon`$, so the determinant of the new coefficient matrix is monic in $`\epsilon`$. Choose $`\epsilon`$ small and positive with this determinant nonzero.

On the common zero set of the $`f_j`$, every polynomial of degree at most $`2d+1`$ now restricts to a linear combination of the $`3^d`$ unreplaced monomials. These have degree at most $`2d`$, so their restricted span is closed under multiplication by all coordinates. It therefore contains every polynomial restriction. On any finite list of distinct points one can interpolate arbitrary values by choosing a separating linear functional and interpolating in one variable. Thus there are at most $`3^d`$ critical points, a contradiction.

The infinite semialgebraic set $`Z(P)`$ is a finite union of Nash cells by Michel Coste, *Real algebraic sets*, Panoramas et Synthèses **24** (2007), Definition 1.2 and Theorem 1.3, printed p. 3, <https://smf.emath.fr/sites/default/files/2020-01/ilovepdf_merged-PS24__sample.pdf#page=14>. Some cell has positive dimension. Varying one coordinate in its open box and applying the Nash diffeomorphism gives the required arc.

The squared norm of the exterior product of the $`r-1`$ differences is separately of degree at most two in each vertex. This includes the base vertex, since exterior products with two copies of it vanish on expansion. Thus each volume equation, with other vertices fixed, extends from $`P`$ to $`Z(P)`$. Extend one label at a time, using the same zero set for every constraint involving that label. Taking an arc in each zero set realizes the selected pattern. Positive volume rules out coincidences on an edge. Uniform weights $`r/m`$ now give $`P_H>r^r b`$. By hypothesis $`b\lt r^{-r}`$, and letting $`b`$ tend to $`b_0`$ proves Lemma 1.

## Appendix B. The ellipse and its center

We prove Lemma 2 for an unpinned product of $`p`$ points. Use independent parameters $`u_i`$ with $`\partial_i=\partial/\partial u_i`$. Write $`X`$ for the matrix of positions $`x_i=x_i(u_i)`$ and $`X',X''`$ for their columnwise derivatives. Let $`Q`$ have orthonormal columns spanning $`\mathbf1^\perp\subset\mathbb R^p`$. Set

```math
L=XQ,\qquad M=L^T L,\qquad Y=LM^{-1}Q^T,\qquad B=Y^T Y=QM^{-1}Q^T .
```

The difference basis $`e_j-e_p`$ for $`j\lt p`$ has Gram determinant $`p`$ in coefficient space. The difference Gram determinant for the points is therefore $`p\det M`$. In particular $`\det M`$ is constant and positive. Each $`B_{ii}>0`$ since $`Q^T e_i\ne0`$, and $`B\mathbf1=0`$. The matrix $`XY^T=XBX^T`$ projects orthogonally onto $`\mathcal T=X\mathbf1^\perp`$. For the columns $`y_j`$ of $`Y`$ define

```math
w_{ij}=(x_i')^T y_j,\qquad n_i=x_i'-\sum_j w_{ij}x_j\in\mathcal T^\perp .
```

The matrix $`W=(w_{ij})`$ has zero row sums. Differentiating $`\log\det M`$ gives $`2w_{ii}=0`$. Using $`\partial_j L=x_j'e_j^T Q`$ and the inverse derivative rule gives

```math
\begin{aligned}
\partial_j y_i&=-w_{ji}y_j+B_{ji}n_j,
\\ \partial_j B_{ii}&=-2B_{ij}w_{ji},
\\ \partial_j w_{i\ell}&=-w_{ij}w_{j\ell}+B_{j\ell}n_i^T n_j\qquad(j\ne i).
\end{aligned}
\tag{11}
```

In the first line the derivative of $`L`$ supplies $`B_{ji}x_j'`$. The two inverse terms subtract $`B_{ji}XY^T x_j'`$ and $`w_{ji}y_j`$. The other lines follow by taking inner products.

### B.1. An order on the vertices

We first show $`w_{ij}w_{ji}=0`$ for $`i\ne j`$. For $`p=2`$ the row sums and diagonal already give $`W=0`$. Otherwise fix all other points, take one as base and project away the span of the differences between fixed points. The two moving differences project to $`u(s),v(t)`$. After division by the positive squared base factor the Gram determinant identity is

```math
A(s)C(t)-(u(s)^T v(t))^2=c>0,\qquad
A=\|u\|^2,\quad C=\|v\|^2 .
```

For just one fixed point the base factor is one. If both $`A`$ and $`C`$ vary, restrict to intervals where their derivatives and the inner product are nonzero. This is possible by analyticity and the identity. Use $`a=A(s)`$ and $`b=C(t)`$ as coordinates. Up to sign the inner product is $`\sqrt{ab-c}`$. It is also a sum of at most $`2p`$ products of a function of $`a`$ and a function of $`b`$. Hence all its $`a`$-derivatives at $`a_0`$ lie in one finite-dimensional space of functions of $`b`$. But the derivatives of orders $`m\ge0`$ are nonzero constant multiples of

```math
\sqrt{a_0 b-c}\left(\frac{b}{a_0 b-c}\right)^m .
```

These are linearly independent since the ratio is nonconstant. Thus at least one of $`A,C`$ is constant.

For $`h\in\mathbf1^\perp`$ we have $`Y^T Xh=h`$. Hence $`y_i\in\mathcal T`$ is perpendicular to differences among the other vertices and pairs to one with $`x_i`$ minus any of them. Its squared norm is the inverse squared altitude, so $`B_{ii}=C/c`$ and likewise $`B_{jj}=A/c`$. It follows that $`(\partial_j B_{ii})(\partial_i B_{jj})=0`$ at every tuple. By (11) this gives $`B_{ij}^2 w_{ij}w_{ji}=0`$. If $`B_{ij}`$ is not identically zero, analyticity on the connected parameter box gives the desired product identity. If $`B_{ij}`$ vanishes identically, differentiating it in $`i`$ and $`j`$ gives $`-B_{ii}w_{ij}=0`$ and $`-B_{jj}w_{ji}=0`$, respectively.

Now differentiate $`w_{ii}=0`$ in $`j`$ to get $`B_{ji} n_i^T n_j=0`$. If $`B_{ji}`$ vanishes identically differentiate $`w_{ij}=0`$ in $`j`$ instead, obtaining $`B_{jj} n_i^T n_j=0`$. Thus distinct normals are orthogonal in all cases. Equation (11) and the velocity decomposition give

```math
\partial_j w_{i\ell}=-w_{ij}w_{j\ell},\qquad
\partial_j n_i=-w_{ij}n_j\qquad(i\ne j).
\tag{12}
```

Draw $`i\to j`$ when $`w_{ij}`$ is not identically zero. Analyticity excludes opposite arrows. By (12) successive arrows force the arrow from the first vertex to the last. Take a linear order in which every arrow points forward. No normal is identically zero. At a vertex without successors the normal is the velocity of a nonconstant arc, and an identically zero normal would propagate along arrows by (12) to such a vertex.

Shrink the box so all normals are nonzero. For $`j\ne i`$ the derivative $`\partial_j\|n_i\|^2`$ vanishes by (12). Integrating the positive speed $`\|n_i\|`$ in its own variable gives separate analytic reparametrizations making all normals unit. The rows of $`W`$ scale by nonzero factors and the order is unchanged. Use the same notation for the new parameters.

### B.2. The remaining normal and a common translation

The orthogonal complement of $`\mathcal T`$ and the $`p`$ normals has dimension one. Choose an analytic unit vector $`e`$ there locally by projecting and normalizing a suitable fixed vector. Differentiating orthogonality with $`Xh`$ for $`h\in\mathbf1^\perp`$ and with the other frame vectors gives scalars $`\rho_i`$ with

```math
\partial_i n_i=-y_i+\sum_k w_{ki}n_k+\rho_i e,
\qquad \partial_i e=-\rho_i n_i .
```

For $`j\ne i`$ compare $`\partial_j\partial_i n_i`$ with $`\partial_i(-w_{ij}n_j)`$. The components along $`e`$ give $`\partial_j\rho_i=-w_{ji}\rho_j`$. Along $`n_j`$ the two components are

```math
-B_{ij}+\partial_j w_{ji}-\sum_k w_{ki}w_{kj}-\rho_i\rho_j,
\qquad -\partial_i w_{ij}.
```

With $`W'_{ij}=\partial_i w_{ij}`$, column vector $`\rho=(\rho_i)`$ and $`D_b=\mathop{\mathrm{diag}}(b_i)`$ this gives

```math
B+W^T W+\rho\rho^T=D_b+W'+(W')^T,
\qquad b_i=B_{ii}+\sum_k w_{ki}^2+\rho_i^2>0 .
\tag{13}
```

Write $`\sigma=\sum_i\rho_i`$. The row sums give $`\partial_i\sigma=\partial_i\rho_i`$. Choose a vertex $`i`$ with no predecessors. Column $`i`$ of $`W`$ vanishes. Summing row $`i`$ of (13) gives $`\rho_i\sigma=b_i`$, hence $`\rho_i(\sigma-\rho_i)=B_{ii}>0`$. By (11) this $`B_{ii}`$ is constant, and $`\partial_i(\sigma-\rho_i)=0`$, so $`\partial_i\rho_i=0`$. Its other derivatives vanish because column $`i`$ is zero. Thus $`\rho_i`$ and then $`\sigma`$ are nonzero constants, and $`\partial_j\rho_j=0`$ for every $`j`$.

The vector $`e+X\rho`$ is constant since its derivative in $`u_j`$ is

```math
-\rho_j n_j+\rho_j x_j'-\rho_j\sum_i w_{ji} x_i=0 .
```

Translate the origin to $`(e+X\rho)/\sigma`$. This leaves the frame and $`B,W`$ unchanged, as coefficients in $`\mathbf1^\perp`$ sum to zero. We now have $`e=-X\rho`$.

### B.3. The oscillator equations

Each $`b_i`$ in (13) is constant. Its own derivative vanishes term by term by (11), (12) and $`\partial_i\rho_i=0`$. For $`j\ne i`$ the same identities give

```math
\begin{aligned}
\partial_j b_i
&=-2w_{ji}\left(B_{ij}+(W^T W)_{ij}+\rho_i\rho_j-\partial_j w_{ji}\right)
\\ &=-2w_{ji}\partial_i w_{ij}=0
\end{aligned}
```

by (13) and the absence of opposite arrows. With $`N`$ the matrix of normals, $`Y=XB`$ and the frame equations give

```math
X'=N+XW^T,\qquad
X''=-XB+NW+e\rho^T+X(W')^T .
```

Substitute (13) and $`e=-X\rho`$ to obtain

```math
X''+XD_b=X'W-XW' .
\tag{14}
```

Column $`i`$ on the left depends only on $`u_i`$. The right column is independent of $`u_i`$, since $`\partial_i w_{ki}=0`$ for $`k\ne i`$ by (12), mixed derivatives commute and the diagonal vanishes. Both equal a constant $`b_i c_i`$. Solving gives

```math
x_i=c_i+A_i\binom{\cos(\sqrt{b_i}\,u_i)}{\sin(\sqrt{b_i}\,u_i)} .
```

In column $`i`$ on the right of (14) only strict predecessors contribute. Induction in the order thus puts $`c_i`$ in the span of the earlier direction planes. Summing the columns gives $`\sum b_i c_i=0`$ since $`W`$ and $`W'`$ have zero row sums.

Let $`C`$ have columns $`c_i`$. The oscillator formulas give the first equality below. Substituting $`CD_b=X'W-XW'`$ and $`X'=N+XW^T`$ cancels the mixed terms, and (13) gives the second.

```math
\begin{aligned}
\sum_i b_i(A_i A_i^T-c_i c_i^T)
&=X'(X')^T+XD_bX^T-CD_bX^T-XD_bC^T
\\ &=NN^T+XBX^T+X\rho\rho^T X^T
\\ &=I_{2p}.
\end{aligned}
```

The three summands are the orthogonal projections onto the normal span, $`\mathcal T`$ and the line of $`e`$. Hence $`\sum_i b_i A_i A_i^T`$ has full rank, and the $`2p`$ columns form a basis. In particular no ellipse degenerates. Undoing the translation identifies the translated origin with the weighted mean $`\mu`$, proving Lemma 2.

## Verification and scope

Two independent internal checks covered the incidence estimates and direct induction, then the finite-pattern and ellipse arguments on which they depend. These are written arguments. There is no Lean proof of this result here. The literature check found no prior proof of this eight-dimensional case in the sources examined. Priority remains provisional.

## Sources for the argument

OpenAI Codex developed the proof in this paper. The earlier equal-volume package by OpenAI Codex and Cinna Davis proves the unrestricted leading terms through simplex dimension seven and includes results under restrictions on centers. The present proof uses no restriction on centers and no lower-order counting theorem from that package. Its additional step is Lemma 3 for a noncircular ellipse, together with the blocker count for its minor axis and the induction using two protected incidences.

* The earlier statements and scope are at <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/README.md#L1-L36>. The research version is at <https://github.com/1337isnot1337/solved-conjectures/tree/4be7f131d18e05ff8735cf4bfd3c592e3d2a98e4/research/erdos-purdy-simplex-volumes>.
* Lemma 1 uses the upper direction of the weighted reduction and the separate quadratic closure argument at <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/triangles.md#L9-L23> and <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/finite.md#L13-L38>.
* Lemma 2 uses the reciprocal vectors and order at <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/dimension.md#L14-L89> and the equality argument at <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/structure.md#L5-L99>.
* The added circle, unpinned sink link and dual basis are from <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/links.md#L5-L42> and <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/centers.md#L12-L37>.
* The circle restrictions, second variation and moment estimate in Sections 4 and 5 adapt <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/offsets.md#L5-L38>, <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/deletion.md#L9-L70> and <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/deletion.md#L96-L102>.

Kenneth A. Mendoza gives separate Lean proofs for unpinned triangles in six dimensions and tetrahedra in eight dimensions, <https://github.com/MendozaLab/erdos-purdy-simplex-counts/blob/d2f5459ea32101c49261dd07381a2eb559f5ecbc/README.md>. Those cases have simplex dimensions two and three. We make no claim of priority for them.
