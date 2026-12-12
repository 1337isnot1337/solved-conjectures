# Sharp cost of finitely many gaps

Use the [single-coordinate notation](chain.md). We allow the positions of the knots to vary. Write $`E=\sum_k w_k q(t_k)`$, $`P=\sum_k w_k`$, and let $`s\ge1`$ bound the number of interior knots. The following bound requires only (2) of that note.

## The sharp span inequality

For every $`0\lt d\lt1`$, put $`\lambda=(1-d^2)/4`$. Then
```math
 E\le \lambda P+s d\tanh\left(\frac{\mathop{\mathrm{arctanh}} d}{s}\right).
\tag{6}
```
Here $`d`$ is a real parameter, independent of the dimension. For each $`s,d`$, equality is possible with some choice of knots and nonnegative weights satisfying (2). This sharpness is for the single-coordinate inequality. It does not assert membership in an equilateral family.

In the limit as $`s`$ tends to infinity the second term becomes $`d\mathop{\mathrm{arctanh}}d`$, the term in Gallinger's span bound. There is a strict loss for each finite $`s`$.

### Chord identity

Write $`F(t)=\sqrt{t(1-t)-\lambda}`$ where the radicand is positive. Use
```math
 t(u)=\frac{1+d\tanh u}{2},\qquad
 F(t(u))=\frac d{2\cosh u},\qquad F'(t(u))=-\sinh u .
```
For $`u\lt v`$ the difference between the derivative energy on the arc and that on its chord is
```math
\int_{t(u)}^{t(v)}F'(t)^2\,dt-
\frac{(F(t(v))-F(t(u)))^2}{t(v)-t(u)}
=d\left(\frac{v-u}{2}-\tanh\frac{v-u}{2}\right).
\tag{7}
```
Indeed the integral is $`d(v-u-\tanh v+\tanh u)/2`$ and the chord slope is $`-\sinh((u+v)/2)/\cosh((v-u)/2)`$. The loss depends only on the difference of parameters.

### Proof of (6)

A single knot gives $`E\le1`$ by (2), and $`E\le P/4`$. Hence $`E-\lambda P\le d^2`$, as needed for $`s=1`$. For larger $`s`$ the bound only increases, by concavity of the hyperbolic tangent on the nonnegative axis. Empty coordinates are immediate.

Suppose there are at least two interior knots. Clamp each one to $`[2\lambda,1-2\lambda]`$. Write the first and last clamped positions as $`c`$ and $`1-e`$. On this closed interval use the function $`F`$ above and extend by affine functions to zero at 0 and 1. This test dominates the required obstacle at every original knot. For example, if an original knot lies below $`c`$, then $`c=2\lambda`$ and the line there is tangent. When the two clamped extremes coincide we use the two lines meeting at that knot.

Interpolate linearly between the distinct clamped knots. The resulting function agrees with the test at the original knots. Its energy is therefore an upper bound for $`E-\lambda P`$ by (2) and Cauchy–Schwarz. Put
```math
 S(x)=\mathop{\mathrm{arctanh}}\frac{1-2x}{d},\qquad
 n=s-1.
```
Before interpolation, the energy is $`1-\lambda/c-\lambda/e+d(S(c)+S(e))/2`$ by integration as in [the joint bound](chain.md). There are at most $`n`$ chord intervals and their parameter lengths sum to $`S(c)+S(e)`$. Applying (7), padding with zero lengths and using concavity gives
```math
 E-\lambda P\le
 1-\frac{\lambda}{c}-\frac{\lambda}{e}
 +nd\tanh\left(\frac{S(c)+S(e)}{2n}\right).
\tag{8}
```

Put $`y=(\mathop{\mathrm{arctanh}}d)/s`$, $`v=\tanh y`$ and $`k=1-v^2`$. Use the tangent upper bound $`\tanh x\le v+k(x-y)`$ for $`x\ge0`$. The dependence of the resulting right side on each of $`x=c,e`$ is through
```math
 B(x)=-\lambda/x+(dk/2) S(x).
```
Its derivative has the sign of
```math
 4\lambda(q(x)-\lambda)-d^2 k x^2
 =d^2 v^2 x^2-(x-2\lambda)^2.
```
Thus the maximum on $`[2\lambda,1-2\lambda]`$ is at $`x_*=2\lambda/(1-dv)`$. Indeed $`S(x_*)=(s-1)y`$ by the subtraction formula for the hyperbolic tangent, so this point lies in the stated interval. At $`c=e=x_*`$ the tangent inequality is exact and (8) becomes $`sdv`$.

For equality take the $`s`$ knots with parameters $`-(s-1)y,-(s-3)y,\ldots,(s-1)y`$. The two terminal lines and all chords form a concave interpolant. The first line has slope at least the derivative at its right endpoint since $`x_*\ge 2\lambda`$, and the last line works by reflection. All knots are contacts. The slope-drop construction in the [proof of (3)](chain.md) now supplies the weights and equality. For $`s=1`$ take the knot $`1/2`$ with weight 4.

## A consequence using the number of levels

In the original unit-distance problem with $`m`$ points in dimension $`D`$, the sum of the unscaled coordinate spans is at most $`m/2`$. To see this, take any cyclic tour through the points. Its length is $`m`$, and each coordinate contributes at least twice its span. Here $`T=2m`$, so one may use $`\sum_j P_j\le m^2`$. A stronger unconditional consequence uses the endpoint condition directly.

For a coordinate with at most $`s`$ positive gaps, $`s\ge2`$, both positive extreme groups in the original problem have probability at least $`1/m`$. Taking $`\lambda=0`$ in the chord argument with the actual first and last knots gives
```math
 E\le 1+(s-1)\tanh\left(\frac{\log(m-1)}{2(s-1)}\right).
\tag{9}
```
The same statement with 1 on the right applies for at most one positive gap. For general probabilities and $`s\ge2`$ the logarithm in (9) can be replaced by
```math
 \frac12\log\frac{(1-a)(1-b)}{ab}
```
if the extreme group probabilities are at least $`a,b>0`$, with $`a+b\le1`$. This follows because $`S(x)=\tfrac12\log((1-x)/x)`$ when $`d=1`$. Constants contribute zero. Summing these estimates has to give at least $`m-1`$.

## A common restriction from labels of small radius

Use the clipped configuration from Gallinger's Proposition 2.2 as described on the [source page](README.md). The property used here is $`|y_{ij}-y_{hj}|\le\min(r_i,r_h)`$ for every pair of labels and every coordinate. It follows immediately if both extremes are repeated and the distances are $`r_i+r_h`$. For example, take two labels at the maximum and apply the triangle excess identity to a label below it. That coordinate alone accounts for twice the distance to the maximum.

Let $`G`$ be any nonempty group of labels with $`\mu_i\ge M`$ for $`i\in G`$. In one coordinate write $`P_G`$ for $`T`$ times the span of those labels. Every member of $`G`$ is within $`1/M`$ of both extremes, so
```math
 P+P_G\le 2T/M.
\tag{10}
```
This also holds for a singleton. The following way to use (10) takes account of the positions of the groups.

Take the test in the [joint bound (4)](chain.md), with arc from $`c(a)`$ to $`1-c(b)`$. Let $`l`$ be the probability of labels strictly below the first level meeting $`G`$ and $`r`$ the probability up to and including the last level meeting it. A knot strictly in $`(l,r)`$ separates $`G`$. Choose any nonoverlapping subintervals of the arc inside $`[l,r]`$. Write their parameter lengths as $`2z_i`$. Then
```math
 E\le \lambda P+J_\lambda(a)+J_\lambda(b)
 -d\sum_i(z_i-\tanh z_i)+
 \frac{d^2}{4}\left(\max_i\tanh^2 z_i\right)P_G .
\tag{11}
```
For no intervals the correction terms vanish.

Indeed replace the arc by chords on those intervals. Formula (7) gives the savings in derivative energy. On an interval $`[x,y]`$ of chord slope $`b_0`$, the difference of the squared arc and squared chord is exactly $`(1+b_0^2)(t-x)(y-t)`$. Its maximum is one quarter of the squared Euclidean chord length. For parameter endpoints $`u,v`$ with $`v-u=2z`$ this maximum is
```math
 \frac{d^2\sinh^2 z}{4\cosh u\cosh v}\le
 \frac{d^2}{4}\tanh^2 z .
```
All knots affected by this error separate $`G`$ and their total weight is at most $`P_G`$. The modified test in (2) proves (11).

When $`d^2\tanh^2 z_i\le4\lambda`$ for all intervals, (10) bounds the two span terms together by $`2\lambda T/M`$. This retains a strict gain from each positive length interval even when the group span is unknown. The restriction is useful when several labels have small radii. It provides no uniform contradiction for arbitrary dimensions on its own.
