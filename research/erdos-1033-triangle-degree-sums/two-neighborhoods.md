# The sharp bound from two neighborhoods

**Partial theorem for [Erdős problem 1033](https://www.erdosproblems.com/1033), 12 December 2026.** In a graph with more than $`n^2/4`$ edges, suppose an edge $`ij`$ has these two properties.

1. Each endpoint has largest degree among the neighbors of the other. Ties are allowed.
2. Every vertex is adjacent to at least one endpoint.

Then some triangle has degree sum greater than $`yn`$, where $`y=1.463877226961\ldots`$ is the [optimized butterfly constant](optimization.md). For example, this applies if an edge of largest endpoint degree sum is a dominating edge. The common neighbors need not form an independent set. We make no assumption about [the aggregate test at one vertex](neighborhood.md).

The first condition always holds for an edge maximizing the sum. The second can fail. The theorem below isolates just which inequalities are needed from the covering condition. The unrestricted problem remains open here.

## A partition theorem

Give each vertex mass $`1/n`$, and divide degrees by $`n`$. Equivalently take any finite probability space of vertices with positive masses and symmetric pair weights in $`[0,1]`$. The degree $`d`$ is the integral of a row, and an edge means positive weight. The proof includes diagonal weights if the conditions on edges include them too.

Partition the vertices into $`A,B`$, with $`A`$ nonempty. Write
```math
p=|A|,\quad k=1-p,\quad D=\max_A d.
```
Suppose
```math
\begin{aligned}
d&\le p &&\text{on }B,
\\ d_i+d_j&\le y-p &&\text{on edges in }A,
\\ d_i+d_j&\le y-D &&\text{on edges in }B .
\end{aligned}
```
Then $`\int d\le1/2`$.

In the application, suppose all triangle degree sums are at most $`y`$ in these units. Use $`A=N(j)`$ and its complement $`B`$. Then $`p=d_j`$, $`D=d_i`$, and $`B\subseteq N(i)`$. All three inequalities follow. They are sharp for the [limiting construction](extremizers.md), taking the class of degree about $`0.498222`$ for $`j`$ and the maximum class for $`i`$.

## Two deficit distributions

Set
```math
\begin{aligned}
z&=D+p-1,\qquad t=1/2-p,\qquad \delta=3/2-y,
\\ u&=(2D+p-y)/2,\qquad g=(D+2p-y)/2,\qquad v=u-z,
\\ e_i&=D-d_i\quad(i\in A),\qquad f_j=p-d_j\quad(j\in B).
\end{aligned}
```
If $`\int d\gt1/2`$, then
```math
\int_A e+\int_B f\lt pz-2t^2 ,
```
so $`z\gt0`$. Along edges in $`A`$ the two deficits sum to at least $`2u`$, and in $`B`$ to at least $`2g`$. A vertex attaining $`D`$ in $`A`$ has neighbors of mass at least $`z`$ in $`A`$. Their deficits are at least $`2u`$. Consequently
```math
B_0=pz/2-t^2-uz\gt0 .
```
This forces $`u,g\gt0`$ by [the budget calculation](two-block-scalar.md#the-budget).

On $`A`$ clip the deficit to $`[0,2u]`$, and write it as $`u(1+q)`$. On $`B`$ clip to $`[0,2g]`$ and write it as $`g(1+q)`$. Thus $`-1\le q\le1`$ and $`q_i+q_j\ge0`$ on every internal edge. Put
```math
x=\int_A(1+q)/2,\qquad w=\int_B(1+q)/2,\qquad s=x-z .
```
We have mass at least $`z`$ at $`q=1`$ on $`A`$, so $`s\ge0`$, and
```math
us+gw\lt B_0. \tag{1}
```

## Edge counting with signs

For a threshold $`0\le l\lt1`$ on $`A`$ use the nondecreasing odd function
```math
\phi(q)=\mathop{\mathrm{sgn}}(q)\,\mathbf1_{\{|q|\gt l\}} .
```
Define
```math
 X=\int_A(1+\phi)/2,\qquad N=\int_A(1-|\phi|),\qquad L=\int_A(1-q\phi).
```
Choose a separate threshold on $`B`$ and use $`Y,W,J`$ for the corresponding three quantities. Then
```math
 X(Y-v)-gY+\frac{uL+gJ}{2}-\frac{NW}{4}\ \ge\ \frac{pz}{2}. \tag{2}
```

Indeed the sum of the signs on each internal edge is nonnegative. For $`i\in A`$ the internal degree is $`z-e_i`$ plus the missing weight from $`i`$ to $`B`$. For $`j\in B`$ it is $`-f_j`$ plus the missing weight to $`A`$. Multiply by the signs and integrate, adding both sides of the partition. Thus
```math
\int_A(e-z)\phi+\int_B f\phi
\le\int_{A\times B}(\phi_i+\phi_j)_+
=2XY-NW/2 .
```
For the equality, the masses with positive sign are $`X-N/2`$ and $`Y-W/2`$. Deficit clipping can only decrease the left side, since each altered term has positive sign. Its clipped value is $`pz+2vX-uL+2gY-gJ`$, proving (2). The inequality remains true for expected triples $`(X,N,L)`$ and $`(Y,W,J)`$ under any two independent random thresholds.

## Choosing a threshold

For $`m`$ real, $`u\gt0`$ and $`W\ge0`$ write
```math
 \Delta(m,u,W)=
 \min_{0\le a,b\le1}
 \left(ma^2+ub^2+\frac W2(1-a)(1-b)\right).
```
We claim there is a distribution on thresholds on $`A`$ with
```math
 4m(X-x)+2uL-WN\le4(x-z)(u-\Delta). \tag{3}
```
This applies on any finite space, with $`z`$ any guaranteed mass at $`q=1`$.

Here are the elementary facts about the minimum used below. We have $`\Delta\le\min(m,u,W/2)`$. For $`m\le0`$ the minimum equals $`m`$. If $`m\gt0`$ and $`W\ge4\min(m,u)`$, it equals $`\min(m,u)`$ by
```math
 a^2+b^2+2(1-a)(1-b)=1+(a+b-1)^2 .
```
In the remaining case the quadratic is strictly convex, and solving its two gradient equations gives
```math
 (a,b)=\frac{W}{16mu-W^2}(4u-W,4m-W),\qquad
 \Delta=\frac{8muW-(m+u)W^2}{16mu-W^2}.
```
In particular the minimizer is unique whenever $`\Delta\lt m`$. In the large $`W`$ case with $`u\lt m`$ it is $`(0,1)`$.

To prove (3), put $`r=|q|`$, $`\sigma=\mathop{\mathrm{sgn}}(q)`$, $`r_0=(W-2\Delta)/(2u)\ge0`$. Choose $`F(r)=\Pr(l\lt r)`$ by
```math
 1-F(r)=
 \begin{cases}
 1-r & r\le r_0,
 \\ \dfrac{(m-\Delta)(1-r)}{m+ur-W/2} & r\gt r_0.
 \end{cases}
```
The second denominator is positive there. This gives nondecreasing $`F`$ with $`F(0)=0,F(1)=1`$, including when $`m=\Delta`$. Only finitely many radii occur, so put the successive increments between distinct radii, including 0 and 1 in their sorted list.

The contribution of a vertex to the left side of (3) per unit mass is
```math
 2m\sigma(F-r)+2u(1-rF)-W(1-F).
```
It vanishes at $`q=1`$, allowing us to remove mass $`z`$ there. Everywhere it is at most $`2(u-\Delta)(1+\sigma r)`$. For $`r\le r_0`$ this follows from $`2ur-W\le-2\Delta`$. For larger $`r`$, the chosen fraction gives equality for $`\sigma=-1`$. For $`\sigma=1`$ and $`m=\Delta`$ the required inequality reduces to $`m\le ur`$, which holds since either $`m\le0`$ or $`W\ge4m`$. If $`\Delta=u`$ and $`m\gt u`$, then $`r_0\ge1`$. In the remaining case substitute the fraction and clear its denominator. The inequality is
```math
 m(2\Delta-W)+(m+u-\Delta)r(W-2ur)\le0 .
```
This holds by $`r(W-2ur)\le W^2/(8u)`$ and the displayed formula for $`\Delta`$. Integration proves (3).

## Applying both choices

First fix any probability mixture on $`B`$. Apply (3) on $`A`$ with $`m=Y-v`$. Equations (1) and (2) give
```math
 x(Y-v)-gY+gJ/2-s\Delta(Y-v,u,W)
 \gt zu+t^2+gw . \tag{4}
```
Take a mixture minimizing the left side on the compact convex hull of the finitely many possible triples $`(Y,W,J)`$. At this point $`\Delta\lt Y-v`$. Indeed $`w+Y-J/2\ge0`$, since for a pure threshold its integrand is $`(1+q)(1+\phi)/2`$. If $`\Delta=Y-v`$, the first and last terms of (4) combine to $`z\Delta\le zu`$, a contradiction.

Fix the unique minimizing pair $`(a,b)`$ at this triple. The same strict inequality (4) holds for every mixture when we keep this pair fixed in place of the minimum defining $`\Delta`$. To see this, the left side is a maximum of affine functions of the triple indexed by the compact square. Its directional derivative at the chosen triple equals the slope of the active affine function. Indeed the two difference-quotient bounds come from the maximizers at the two ends of a short segment, and any limit of the nearby maximizers must be active at the chosen triple. For $`s=0`$ all slopes agree anyway. Every feasible direction has nonnegative derivative at the minimum, as required.

Put $`A_0=x-sa^2`$ and $`c=s(1-a)(1-b)`$. The resulting inequality reads
```math
 (A_0-g)Y+gJ/2-cW/2\gt A_0 v+su b^2+zu+t^2+gw .
```
Now apply (3) to $`B`$ with its guaranteed atom set to zero and parameters $`(A_0-g,g,2c)`$. With $`(d,e)`$ a minimizing pair in this second $`\Delta`$, we get
```math
 w\big((A_0-g)(1-d^2)-ge^2-c(1-d)(1-e)\big)
 -A_0 v-su b^2-zu-t^2\gt0 . \tag{5}
```
The [scalar inequality and exact check](two-block-scalar.md) give the reverse weak inequality under (1). This proves the partition theorem.

**Scope.** This is a computer-assisted partial result. The finite arithmetic check concerns a real polynomial inequality over a continuum of parameters. No independent review or Lean verification is claimed. The outstanding step is to treat graphs for which every mutually largest pair of neighbors leaves some vertices uncovered and no other partition with these bounds is known.
