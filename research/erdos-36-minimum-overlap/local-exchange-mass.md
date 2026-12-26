# How much color must move to lower the peak in Erdős #36?

**Partial theorem, independent review pending.** On the 40-cell partition
```text
0000011010010111111011101110111000010000
```
let an ordinary exchange use any nonnegative mixture of real distances at most $`R`$, with final heights in the unit box. There are strict improvements moving arbitrarily little total color **if and only if**
```math
R>R_* =26+\frac{285942431}{1791152158}.
```
This also holds when measuring distance to the nearer of the initial word and its complement. Every cell of this word is a maximizing endpoint. A finite exchange through distance **5** already improves the peak.

The [earlier cutoff](real-exchange-cutoff.md) determined the same threshold for strict first-order descent. It also excluded improvements through 25 with sufficiently small **maximum height change**. Even a change of height one can have arbitrarily small integral by concentrating at the cell boundaries. We give a general necessary condition controlling that concentration, then a [quadratic certificate](local-exchange-mass.json) that handles equality at the cutoff. [Exact replay](check_local_exchange_mass.py)

These results concern local descent. They leave open whether some combination of distances at some feasible amplitude always improves a finite partition.

## Setup

Take a balanced binary word $`a`$ on $`L=2n`$ unit cells numbered from zero, with blue complement $`b`$ on the board. Extend both by zero. Use
```math
\begin{aligned}
[f,g]_k&=\int f(x)g(x+k)\,dx,\qquad C(k)=[a,b]_k,\qquad m=\max C,
\\ B_v(k)&=[v,b]_k-[a,v]_k,\qquad A_v(k)=[v,v]_k .
\end{aligned}
```
The overlap change from adding $`v`$ is $`B_v-A_v`$. Integer shifts on the original cells use the corresponding sums. The real maximizing set consists of the integer contacts $`K=\{k\in\mathbb Z:C(k)=m\}`$ and the intervals between consecutive contacts one unit apart, by affine interpolation. A balanced box-valued profile of peak below $`m`$ excludes attainment of the limiting ratio by this word. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

For $`0\le s\le R\le L`$, the direction $`V_s(x)`$ sums $`a(x\pm s)-a(x)`$ over neighbors on the board when $`x`$ is on the board, and vanishes otherwise. A move $`v=\int V_s\,d\nu(s)`$ uses a finite positive measure, with zero columns discarded. It preserves mass. Its size is
```math
X=\|v\|_1=\int \|V_s\|_1\,d\nu(s).
\tag{1}
```
This is twice the red mass transferred. All contributions point inward at each cell, proving the equality. A distance is null if $`V_s=0`$ almost everywhere. By taking cell means, $`\|V_s\|_1`$ interpolates its integer values. It vanishes at zero and possibly elsewhere.

## A necessary condition for arbitrarily small total change

Let $`\lambda`$ be a probability on contacts that each belong to at least one maximizing unit interval. For each supported $`k`$ choose $`e_k\in\{-1,1\}`$ with $`k+e_k\in K`$. Write
```math
g_k=B_{V_1}(k),\qquad D(s)=\sum_k\lambda_k B_{V_s}(k).
```
Assume the following conditions.

1. $`D(s)\ge0`$ on the allowed distances, and some supported $`g_k`$ is nonzero.
2. There are no nonzero null distances, or the [additional condition](#other-null-distances) below holds near them.

**Theorem.** If feasible moves with $`X\to0`$ strictly lower the real peak, there is a finite positive measure $`\rho`$ supported on the zeros of $`D`$ in $`[0,R]`$ such that $`u=\int V_s\,d\rho(s)`$ satisfies
```math
\|u\|_1=1,\qquad B_u\le0\ \text{on the entire real maximizing set},
\qquad \sum_k\lambda_k A_u(k)\ge0.
\tag{2}
```
In particular the supported contacts have $`B_u(k)=0`$. If every non-null column has strictly positive cost $`D`$, no such sequence exists. The theorem also allows whole intervals of zero-cost distances.

### Cancellation at cell boundaries

For $`0\lt s\le1/4`$, each internal cut $`i`$ contributes to $`V_s`$ the two opposite strips of width $`s`$ and heights $`a_i-a_{i-1}`$ on the left and $`a_{i-1}-a_i`$ on the right. For any integer $`k`$ and $`0\le h\le1/4`$,
```math
B_{V_s}(k\pm h)=g_k(s-h)_+.
\tag{3}
```
At zero offset this follows by cell averaging. At offsets at least $`s`$ the linear kernel is constant across each pair of strips and the contributions cancel. Up to $`s`$ the dependence is affine since the two shifted colors each cut a strip linearly.

Let $`w`$ be a mixture through $`H/2`$, with $`0\lt H\le1/8`$. Then for either sign
```math
\int_0^H A_w(k\pm h)\,dh=\int_H^{2H} A_w(k\pm h)\,dh=0.
\tag{4}
```
Indeed $`w`$ consists of translates of the same odd function multiplied by the signed jumps. In this offset range only cuts spaced by $`k`$ contribute. The autocorrelation of the common function is even, supported on $`[-H,H]`$, and its integral is the square of its zero integral. This proves the two cancellations separately.

### Other null distances

Here is a sufficient extra condition when zero is not the only null distance. Assume all other null distances are isolated integers. For each such $`j`$ and each available side $`s=j\pm y`$, $`y>0`$ small, require strict positivity of both numbers
```math
\frac{D(s)}{y},\qquad
\frac1y\sum_k\lambda_k B_{V_s}(k+e_k y).
\tag{5}
```
They are constant for sufficiently small $`y`$. Indeed, off the first and last strips of width $`y`$ in each cell the column agrees with the null column. Its values on the strips are fixed. Each summand at offset $`e_k h`$ is affine for $`0\le h\le y`$ and constant for $`y\le h\le1/4`$. Thus at any common such offset the weighted cost is at least a fixed positive multiple of $`\|V_s\|_1`$, which is proportional to $`y`$.

For example, on the full range of a word with no equal nonempty proper prefix and suffix, only $`L`$ needs to be treated. A null integer below $`L`$ and above zero would give such a prefix and suffix by equality at each paired position. If every chosen interval goes outward from zero, both expressions in (5) at $`L-y`$ equal $`D(L-1)`$ for small $`y`$. Only the two terminal strips are exchanged, and moving the lag outward by $`y`$ does not change the two sampled colors. So $`D(L-1)>0`$ suffices in this case.

### First scale in the proof of (2)

Fix disjoint small neighborhoods of the nonzero null distances as in (5). Pick $`s_0\le1/4`$ positive, below $`R`$ and below these neighborhoods. Denote by $`p`$ the part of the move from those neighborhoods. All remaining distances above $`s_0`$ have total weight $`O(X)`$, by (1) and compactness away from zeros. Constants below can depend on the fixed word, cap and probability.

Average the change at $`k+e_k h`$ using weights $`\lambda_k`$ and $`h`$ uniform on $`[0,H]`$. If $`\sum\lambda_k g_k=0`$, choose a supported $`k_0`$ with $`g_{k_0}\lt0`$. Shift a fixed small fraction of that contact's average to $`[H,2H]`$. Otherwise the sum is positive by (3) and we keep the original averages. Write $`\mathcal M_H`$ for the resulting operator. The shifted fraction can be chosen small enough to keep a uniform positive lower bound in (5) relative to $`\|V_s\|_1`$, since $`|B_{V_s}|\le\|V_s\|_1`$.

For a short distance $`s\le s_0`$ the averaged linear cost is bounded below by
```math
c\min(s^2/H,H),\qquad c>0.
\tag{6}
```
In the positive-sum case use (3) averaged on $`[0,H]`$. In the zero-sum case the gain is a positive constant times the difference of the averages of $`(s-h)_+`$ on $`[0,H]`$ and $`[H,2H]`$. This difference is $`s^2/(2H)`$ through $`s=H`$ and is nondecreasing thereafter. At the remaining distances away from the null neighborhoods the total averaged cost is at least $`-C X H`$. Indeed each column has a uniform Lipschitz bound in the lag for its first variation, by the bounded number of jumps of the original colors and $`\|V_s\|_\infty\le2`$. The cost at the native knots is nonnegative.

Split $`v=w+p+z`$, where $`w`$ uses $`s\le H/2`$ and $`z`$ is the remainder after removing $`w,p`$. Put $`M=\nu((H/2,s_0])`$. We have $`\|z\|_\infty\le2M+O(X)`$. In $`\mathcal M_H A_v`$ the pure $`w`$ term vanishes by (4). Terms involving $`z`$ are $`O(X(M+X))`$ by (1). The other terms involving $`p`$ are $`O(X\|p\|_1/H)`$, using
```math
\int_{\mathbb R}|[f,g]_t|\,dt\le\|f\|_1\|g\|_1 .
```
Since the full change is negative at all the tested lags, the preceding estimates give
```math
c'\left(H^{-1}\int_{s\le H/2}s^2\,d\nu(s)+HM+\|p\|_1\right)
\le C\left(XH+X(M+X)+X\|p\|_1/H\right).
```
Choose $`H=C_0 X`$ with $`C_0`$ sufficiently large and fixed. Absorb the two terms involving $`M,\|p\|_1`$ on the right to get
```math
M=O(X),\qquad \|p\|_1=O(X^2),\qquad
\int_{s\le H/2}s^2\,d\nu(s)=O(X^3).
\tag{7}
```
The weight of distances through $`s_0`$ is at most one. At any genuine jump, the columns with $`\delta\le s\le s_0`$ all have absolute value one on the same strip of width $`\delta`$ and the other columns cannot cancel them. Use feasibility and let $`\delta\downarrow0`$. Thus Cauchy–Schwarz and (1) give $`\|w\|_1=O(X^{3/2})`$.

### Second scale and passage to the limit

The measures giving $`z/X`$ now have bounded total mass. Along a subsequence they converge weakly on $`[0,R]`$ to a finite positive measure $`\rho`$. The map $`s\mapsto V_s`$ is continuous in $`L^2`$, since only finitely many strip boundaries move. Approximate this map uniformly in that norm by linear interpolation on a fine mesh. Weak convergence on the scalar interpolation coefficients then gives
```math
z/X\longrightarrow u=\int V_s\,d\rho(s)\quad\text{in }L^2,\qquad
v/X\longrightarrow u\quad\text{in }L^1 .
```
In particular $`\|u\|_1=1`$. The first variations converge uniformly after division by $`X`$ and $`\int |A_v|/X\le X`$. Integrating over any subinterval of maximizing lags and using continuity gives $`B_u\le0`$ on all closed maximizing intervals.

At an isolated contact $`k`$ the quadratic of $`w`$ is nonpositive. Indeed its sign at the knot is governed by the sum $`T_k`$ of products of internal jumps spaced by $`k`$, since the common shape has nonnegative squared norm. With $`\Delta a_i=a_i-a_{i-1}`$ including exterior jumps, and similarly for $`b`$,
```math
2\le 2C(k)-C(k-1)-C(k+1)=[\Delta a,\Delta b]_k\le 2-T_k.
```
Here the bracket is a sum. The first inequality uses integrality. The interior pairs contribute $`-T_k`$ and at most two boundary pairs occur, each contributing at most one. Terms involving $`z`$ are $`O(X^2)`$ by (7), and those involving $`p`$ have the same bound by feasibility, (1) and (7). Dividing the improvement inequality by $`X`$ proves $`B_u(k)\le0`$ here too. Thus $`\int D\,d\rho=0`$ by nonnegativity of $`D`$ and the signs of the slopes. This gives the support and equality claims.

It remains to control the weighted quadratic. Set $`\ell=X^{9/8}`$ and now average **every** supported lag on $`[0,2\ell]`$ in its chosen direction, with no displaced fraction. The averaged linear term is at least $`-O(X\ell)= -o(X^2)`$. On short distances use (3) and $`\sum\lambda_k g_k\ge0`$, near other null distances use (5), and elsewhere use the same Lipschitz estimate as before.

Split $`w=w_0+w_1`$ at distance $`\ell`$, with the shorter part $`w_0`$. By (7),
```math
\|w_1\|_\infty\le 2\ell^{-2}\int_{s\le H/2}s^2\,d\nu(s)=O(X^{3/4}).
```
The pure $`w_0`$ quadratic averages to zero by (4). The remaining terms within $`A_w`$ are $`O(X^{3/4} X^{3/2})`$. The terms pairing $`z`$ with $`w+p`$ are $`O(X^{5/2})`$. All terms involving $`p`$ alone or with $`w`$ have average bounded in absolute value by $`O(X^2 X^{3/2}/\ell)`$ using the integral estimate. Each error is $`o(X^2)`$. Finally $`A_z/X^2`$ converges uniformly to the continuous $`A_u`$ by the $`L^2`$ convergence and Cauchy–Schwarz. Average the improvement inequality, divide by $`X^2`$ and pass to the limit to obtain the last inequality of (2).

## Application at the exact cutoff

For the stated word $`m=8`$. Use the indices $`I`$, positive weights $`P`$, denominator $`D_0=3582304316`$, numerator $`U=571884862`$ and nine integers $`H_j`$ from the [first-order certificate](real-exchange-cutoff.md#sharp-first-order-cutoff). Write $`t=U/D_0`$, $`R_*=26+t`$. Take $`\lambda=P/\sum P`$ on
```math
I=(-5,-3,1,2,4,6,7,8,9,10).
```
Every member touches a maximizing interval and the corresponding $`g_k`$ are $`(1,0,-16,0,-1,-2,0,0,1,0)`$. Their weighted mean is zero. The old certificate gives $`D(s)\ge0`$ through $`R_*`$ with zero set
```math
\mathcal S=[0,9]\cup\{R_*\}.
```
The columns $`V_1,\ldots,V_{27}`$ and $`b-a`$ are independent on the original cells, as verified modulo 1009. Thus there is no nonzero null distance in the range. The cell means of any exchange in this range lie in the span of those 27 columns by interpolation. Since this space is closed and misses $`b-a`$, no sequence can approach the complement in integral norm either.

If arbitrarily small improvements were possible, take $`u,\rho`$ from (2). The ten equations $`B_u(k)=0`$ on $`I`$ imply
```math
\int_{\mathcal S} E_j(s)\,d\rho(s)=0,\quad
E_j(s)=(1-|j-s|)_+-\frac{H_j}{D_0}\mathbf1_{\{R_*\}}(s),
\quad 1\le j\le9 .
\tag{8}
```
Indeed, the first nine integer columns of the response matrix on $`I`$ have rank nine. The response of $`V_{R_*}`$ there is the negative of their combination with coefficients $`H_j/D_0`$. These are exact checks. The remaining responses on $`[0,9]`$ interpolate the integer columns.

### An inequality on pairs of real distances

Use the symmetric form
```math
Q(s,y)=\tfrac12\sum_{k\in I}\lambda_k
\left([V_s,V_y]_k+[V_y,V_s]_k\right).
```
Define $`F(y)`$ to be the column vector formed by the nine $`E_j(y)`$ followed by $`B_{V_y}(k+d)`$ for each $`k,k+1\in K`$ in increasing order of $`k`$, using $`d=t,1/2,1-t`$ in that order within each row. There are 72 entries. By (2) and (8) the first nine integrals against $`\rho`$ vanish and the rest are nonpositive.

The [rational certificate](local-exchange-mass.json) specifies a vector $`r(s)`$ on the grid
```math
\mathcal G=\{j+d:0\le j\le8,\ j\in\mathbb Z,\ d\in\{0,t,1/2,1-t\}\}
\cup\{9,R_*\}.
```
Read `fixed` in increasing grid order, filling unspecified entries with zero. Each pair gives a zero-based index and an integer numerator. Divide by `scale`, also used for `moving`. Interpolate $`r`$ affinely between grid nodes on $`[0,9]`$. Only its first nine coordinates may be negative.

For $`s\in[0,9]`$ let $`h(s)`$ be its distance to the nearest integer, and put $`h(R_*)=0`$. Use the three nonnegative coefficients $`c_k`$ in `moving` in the order $`k=1,2,6`$. Put
```math
W(s,y)=\sum_{k\in\{1,2,6\}} c_k
\left(B_{V_y}(k+h(s))-B_{V_y}(k)\right).
```
All these $`k`$ belong to $`I`$ and $`k+1`$ maximizes. Thus for **each** $`s`$ the integral of $`W(s,y)`$ against $`d\rho(y)`$ is nonpositive. These moving lags are useful close to zero distance, where the two strips can line up for an arbitrarily small positive fraction of a cell.

Write $`\omega(s)=\min(1,s)`$. The certified inequality on $`\mathcal S^2`$ is $`Y(s,y)\le Z(s,y)`$, where
```math
\begin{aligned}
Y(s,y)&=Q(s,y)-\tfrac12(W(s,y)+W(y,s)),
\\ Z(s,y)&=\tfrac12\left(r(s)\cdot F(y)+r(y)\cdot F(s)\right)
-\tfrac1{1000}\omega(s)\omega(y).
\end{aligned}
\tag{9}
```
Integrate (9) against the product measure. We get
```math
\sum_{k\in I}\lambda_k A_u(k)
\le -\frac1{1000}\left(\int \omega\,d\rho\right)^2\lt0.
```
Strictness follows from $`\|u\|_1=1`$. This contradicts (2) and proves the exclusion through $`R_*`$, including equality. Above $`R_*`$, the earlier [strict first-order construction](real-exchange-cutoff.md#sharp-first-order-cutoff) gives improvements at arbitrarily small amplitudes. Its [finite move of range five](real-exchange-cutoff.md#finite-amplitude-on-the-40-cell-partition) has peak $`3871/484\lt8`$.

### Why the finite check covers the continuum

On each rectangle from the grid, $`Z`$ is affine separately in both variables. The same holds for $`Y`$ except for a possible change of formula at $`h(s)=h(y)`$ on $`[0,9]^2`$. In fact, a shifted neighbor changes index within a cell only at the fractional part of its distance or the reflection of that part. Order the cuts for both factors. Products in the correlation integrals are constant on the pieces, and the lengths are affine in $`s,y`$ while the order stays fixed. The same reasoning works for the two terms in $`W`$, since the cuts of the lag kernel have coordinates $`h(s),1-h(s)`$. When one distance is $`R_*`$, its actual column has cuts $`t,1-t`$, already in the grid. Only one-variable interpolation is needed on such segments.

The 36 short grid segments each map under $`h`$ bijectively to one of $`[0,t]`$ and $`[t,1/2]`$. For segments mapping to the same interval the extra cut is one diagonal. The function $`Z-Y`$ is continuous and bilinear plus affine terms on each resulting triangle, so its minimum is on the boundary. For example, slice horizontally and minimize an affine function on each slice. The outer sides are affine. Along the diagonal $`Y`$ is affine, by the cut-length argument, whereas $`Z`$ can be quadratic.

For diagonal endpoints $`(s_0,y_0),(s_1,y_1)`$ the checker requires
```math
Z(s_0,y_1)+Z(s_1,y_0)\ge Y(s_0,y_0)+Y(s_1,y_1).
```
Together with the corner inequalities this gives nonnegative coefficients of $`(1-x)^2,x(1-x),x^2`$ for the gap along the diagonal parametrized by $`0\le x\le1`$. Symmetry leaves 741 unordered grid pairs with repetition and $`2\cdot18\cdot19/2=342`$ diagonal checks. All use integer arithmetic after scaling.

## Reproduction and scope

Run `python3 -I -O -B check_local_exchange_mass.py` here. The [verifier](check_local_exchange_mass.py) imports the [earlier checker](check_real_exchange_cutoff.py) for the word and the first-order threshold. It verifies the ranks, signs, null vector, multiplier data and all the inequalities above. It also cross-checks (3) and the first interval in (4) on 2,636 signed lag and orientation cases for words through eight cells. The rational multipliers were found by a linear program imposing the corner and diagonal inequalities on the indicated grid. The replay needs only the Python standard library. The limiting argument is a written proof. No Lean verification is claimed.

**Comparison.** The published [moment reconstruction](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-36-minimum-overlap) estimates the unrestricted constant. [Fang](https://hexagonmath.org/pdf/2612.00872v1) treats mean-preserving subdivisions. [Ercan, sections 5–6](https://hexagonmath.org/pdf/2612.07534v1#page=11) distinguishes integral and supremum norms when repairing jumps in dilation arguments. The [successive tests](successive-moves.md) study changes small in supremum norm up to complement. Here two averaging scales give a bounded limiting direction from small total change, and the pair inequality tests that direction against a continuum of distances. The general exchange question, finite attainment and the limiting constant remain open. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
