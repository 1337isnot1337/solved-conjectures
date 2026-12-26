# How many short exchanges does descent need in Erdős #36?

**Partial theorem.** For integer caps a single linear test gives a necessary condition for a drop proportional to total change when zero is the only null distance in range. It is also sufficient under a condition on the neighboring deficits of isolated maxima and the ends of maximizing intervals. It permits runs of any length. With extra columns the necessary test covers every word at full range. For words without an equal proper prefix and suffix, an endpoint condition lets us absorb the extra column and recover the equivalence under the same deficit conditions. Even without that endpoint condition, in the absence of isolated maxima on these words, a positive rate is equivalent to strict native first-order descent. The new estimate compares the worst quadratic cost of a decreasing strip profile to its mass below a chosen height.

For a partition of 42 cells passing the endpoint test, the minimum number of distances needed to improve the peak with arbitrarily small total change is **four** at range $`2+66/79`$. Three distances actually raise the peak at least proportionally to the change near the initial coloring. This holds with unrestricted weights and real distances varying with the size of the move. We also find the exact range thresholds for a proportional drop with two or three distances. The example illustrates the general comparison and does not restrict what larger moves can do.

## Statement and notation

The red indicator $`a`$ has mass $`n`$ on $`L=2n`$ unit cells, with blue indicator $`b`$ complementary on the board. Extend both by zero. Use
```math
[g,h]_x=\int g(t)h(t+x)\,dt,\quad C(x)=[a,b]_x,\quad m=\max C,\quad K=\{k\in\mathbb Z:C(k)=m\}.
```
Write $`V_s(t)`$ for the sum of the differences $`a(t\pm s)-a(t)`$ over on-board neighbors of an on-board point, zero off board. Take ordinary changes $`v=\int_{[0,R]} V_s\,d\nu(s)`$ with finite nonnegative weights and $`0\le a+v\le1`$. They preserve balance. With $`X=\|v\|_1`$, put
```math
B_v(x)=[v,b]_x-[a,v]_x,\qquad
P(v)=\max_x\big(C(x)+B_v(x)-[v,v]_x\big).
```
A **positive rate** means $`m-P(v)\ge cX`$ with one $`c>0`$ along moves with $`X\downarrow0`$, $`X>0`$. Strict improvement at any size excludes finite attainment by that word via the continuous formulation. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

For each $`k\in K`$ write $`D_k`$ for the **sum** of the two deficits $`m-C(k\pm1)`$ and $`d_k`$ for their **minimum**. Write $`T_k=\sum_i r_i r_{i+k}`$ for the autocorrelation of the internal jumps $`r_i=a_i-a_{i-1}`$ at $`1\le i\lt L`$, with all other entries zero. Then
```math
B_{V_1}(k)=T_k-D_k,\qquad |T_k+D_k|\le2 .
\tag{1}
```
Indeed $`D_k`$ is the correlation of the two full jump vectors at $`k`$, by second differencing. Internal pairs contribute $`-T_k`$ and at most two pairs meet an endpoint since $`0\lt |k|\lt L`$. For the slope, summation by parts against $`b_{i+k}-a_{i-k}`$ gives minus the correlation of internal red jumps with all blue jumps, plus the correlation of all red jumps with internal red jumps. This counts the internal contribution twice and each endpoint term once, giving (1).

### A linear test for arbitrary mixtures

Take a positive **integer** cap $`R`$ with no null distance other than zero, that is, $`V_s\ne0`$ for $`0\lt s\le R`$. In particular this holds through $`L-1`$ for a word with no equal nonempty proper prefix and suffix. For $`d_k>0`$ put $`p_k=\sqrt{b_k^2+b_k}-b_k`$, where $`b_k=d_k/D_k`$. Define an extra column
```math
W_k=
\begin{cases}
\max(T_k,0), &D_k=0,
\\ 0,&d_k=0\lt D_k,
\\ T_k-D_k/(1-2p_k),&d_k>0 .
\end{cases}
\tag{2}
```
A positive rate requires nonnegative $`x_1,\ldots,x_R,w`$ satisfying
```math
\sum_{j=1}^R x_j B_{V_j}(k)+w W_k\lt0\qquad(k\in K).
\tag{3}
```
If (3) fails even with weak signs and a nonzero coefficient vector, there is a constant $`c>0`$ such that $`P(v)\ge m+cX`$ for all sufficiently small moves.

If both of the following conditions hold, (3) is equivalent to a positive rate.

* At each isolated maximum, one neighboring deficit is twice the other.
* At each end of a nonsingleton maximizing run, $`T_k\le0`$.

In the sufficient direction the restriction on null distances is unnecessary. Use the fixed combination with weights $`t x_j`$ and, if $`w>0`$, just one additional distance $`9tw`$ with weight $`1/3`$. A real cap with other null distances can permit further changes. The condition in (3) is not claimed necessary in that setting.

### Sharp thresholds for a word passing the endpoint test

Consider the [42-cell partition](shrinking-strips.md#the-42-cell-example)
```text
111110001000000001100111101011101001001110
```
All cells occur in maximizing pairs. Set
```math
R(c)=2+\frac{2c+2}{3c-2},\qquad
c_1=7,\quad c_2=3+3\sqrt2,\quad c_\infty=5+2\sqrt3.
```

| Distances allowed in each move | A positive rate is possible |
| --- | --- |
| At most two | Exactly for $`R>R(c_1)`$ |
| At most three | Exactly for $`R>R(c_2)`$ |
| Any mixture | For $`R\ge2+66/79`$, impossible for $`R\le R(c_\infty)`$ |

In each row strictly below the exclusion threshold the peak **increases** by at least a positive multiple of $`X`$ for every sufficiently small move. At equality the first two rows have limiting best rate zero. The last row leaves a gap. Since $`2+66/79=R(29/4)\lt R(c_2)`$, at this cap any improving sequence needs at least four distances eventually. Four suffice by the explicit construction below.

## A comparison for all short distances

Take a nonincreasing bounded profile $`0\le F\le1`$ supported in $`[0,Y]`$. For offsets $`u\ge0`$ define
```math
\begin{aligned}
Z(u)&=\int_u^\infty F(t)\,dt,
\\ Q(u)&=2\int_0^\infty F(t)F(t+u)\,dt-\int_0^u F(t)F(u-t)\,dt,
\\ M(u)&=Z(u)-Q(u),\qquad H=\max_{u\ge0}M(u).
\end{aligned}
```
The maximum exists by continuity and vanishing after $`2Y`$. For any $`0\lt p\lt1`$, choose $`h`$ so $`F\ge p`$ before $`h`$ and $`F\le p`$ after $`h`$, allowing $`h=0`$. Then
```math
H\ge M(h)\ge p^2h+(1-2p)Z(h).
\tag{4}
```
On $`[0,h]`$ the product $`F(t)F(h-t)`$ is at least $`p(F(t)+F(h-t))-p^2`$. In the first integral of $`Q(h)`$ split $`F(t)=p+(F(t)-p)`$. The remainder for $`t\ge h`$ is nonpositive and on $`[0,h]`$ its product with $`F(t+h)`$ is at most $`p(F(t)-p)`$. Subtraction gives (4).

At $`p=1/3`$ this gives
```math
3H\ge \int_0^\infty\min(F,1/3)\ge Z(0)/3 .
\tag{5}
```
The first inequality is sharp for a rectangle of height one third. With $`0\lt b\le1/2`$ and $`p=\sqrt{b^2+b}-b`$, use $`p^2=b(1-2p)`$ to obtain
```math
\min_{u\ge0}(Z(u)+bu)\le H/(1-2p).
\tag{6}
```
The witness $`h`$ is at most $`Y`$. For $`b=1/2`$ the multiplier is $`2+\sqrt3`$.

### Applying the bound to the peak

Let $`v_s`$ denote the short part of a move, through distance $`Y\lt1/8`$, and take $`F(t)`$ to be the total short weight at widths exceeding $`t`$. At each internal jump $`i`$ the change is $`r_i F(t)`$ at depth $`t`$ on the left and its negative on the right. This gives the height cap by feasibility, since all columns point inward. The size is $`2JZ(0)`$ with $`J`$ the number of jumps. At lags $`k\pm u`$ for $`0\le u\le2Y`$ the worse change in overlap relative to $`m`$ is
```math
T_k M(u)-D_k Z(u)-d_k u .
\tag{7}
```
In fact the linear term is $`B_{V_1}(k)Z(u)`$ by [strip cancellation](local-exchange-mass.md#cancellation-at-cell-boundaries). Only jumps separated by $`k`$ pair in the quadratic, with common odd shape of autocorrelation $`Q(u)`$. The original overlap is affine on each side. This proves (7).

Its maximum is at least $`H W_k`$. For $`D_k=0`$ use the maximizer of $`M`$ or its zero tail, and for $`d_k=0\lt D_k`$ use the tail. At an isolated maximum $`T_k\le0`$ by (1), so $`T_k M(u)\ge T_kH`$ and (6) applies. If $`F=1/3`$ through $`9w`$ and zero thereafter, in rescaled strip units $`M`$ equals $`w`$ up to $`9w`$, then falls linearly to zero at $`18w`$. The maximum of (7) in these units is
```math
w\max(T_k-3D_k,\ T_k-9d_k,\ -18d_k).
```
Under the two sufficient conditions this equals $`wW_k`$. At an isolated maximum $`D_k=3d_k`$, $`p_k=1/3`$ and $`-T_k\le D_k+2\le3D_k`$. The [shrinking-strip construction](shrinking-strips.md#the-rate-theorem) with scale $`t`$ now proves sufficiency of (3). There are no additional interior grid nodes for an integer cap. If $`w=0`$, strict native slopes suffice directly.

### Why the inequalities are necessary even for varying distances

For any fixed real cap with only zero null, $`\|V_s\|_1\ge c_0s`$ throughout the range for some $`c_0>0`$. This follows from continuity away from zero and the strip formula near zero. Along a sequence $`X\downarrow0`$ choose $`Y`$ between $`\sqrt X`$ and $`X^{1/4}`$ so
```math
Y\nu((Y,R])=o(X).
```
Indeed integration of the left side against $`dY/Y`$ over that range is bounded by $`\int s\,d\nu(s)\le X/c_0`$ by additivity of size, and the logarithmic length tends to infinity.

Write $`v=v_s+z`$ with $`z`$ the rest. The total weight in $`z`$ is $`o(X/Y)=o(1)`$, so all quadratic terms involving $`z`$ are uniformly $`o(X)`$. In the same neighborhoods of radius $`2Y`$, $`B_z(k\pm u)=B_z(k)+o(X)`$ by translation of the two original step functions, whose integral changes under a shift $`u`$ are $`O(u)`$. Consequently
```math
P(v)-m\ge B_z(k)+H W_k-o(X)\qquad(k\in K).
\tag{8}
```
At an integer cap, projection of $`z`$ onto neighboring integer distances preserves the slopes at $`K`$ and the total size. This is the [cell mean identity](exchange-distances.md#all-real-distances-in-the-first-order-test). Use its coefficients in (3) and $`w=H`$. A proportional drop makes all the inequalities strict. For the stronger assertion about weak signs, the sum of the coefficients including $`H`$ is at least a fixed multiple of $`X`$ by (5) and the bounded sizes of the native columns. If (3) has no nonzero weak solution, on the coefficient simplex the maximum of its left sides has strictly positive minimum by compactness. Now (8) rules out any sequence contradicting the claimed linear increase.

## The sharp comparison for two widths

For any nonzero strip profile let
```math
U=\min_{u\ge0}\big(2Z(u)+u+M(u)\big).
```
The minimum may be taken through $`2Y`$. The slope comparison at two particular contacts of the 42-cell word will use
```math
U\le c_i H .
\tag{9}
```
for a mixture of at most $`i=1,2`$ widths, or any mixture for $`i=\infty`$. For a zero profile (9) holds with both sides zero. The last case follows from (6) with $`b=1/2`$. For one rectangle of width one and height $`a`$, $`H=\max(a-2a^2,a^2)\ge a/3`$. Thus $`U\le 2Z(0)+M(0)\le7H`$. A rectangle of height one third attains equality. Scaling widths multiplies both sides by the same factor.

**Two widths.** Normalize the shorter width to one. Let $`F`$ have height $`a>0`$ up to one and $`aq`$ for a further length $`s`$, where $`0\le q\le1`$ and $`s\ge0`$. Write $`h=\min(1,s)`$ and
```math
A=1+sq,\quad B=1+sq^2,\quad C_*=B-h(1-q)^2,\quad D=1-2q(sq+h(1-q)).
```
Direct integration gives
```math
Z(0)/a=A,\qquad
\frac1a\big(M(0),M(1),M(1+s)\big)
=(A-2aB,\ qs+aD,\ a C_*).
```
Indeed at one the last integral of $`Q`$ is $`a^2`$, and at $`1+s`$ it pairs the profile with its reversal.

Put $`c=3+3\sqrt2`$. We prove the stronger inequality $`2Z(0)+M(0)\le cH`$. If it failed, comparison at zero and $`1+s`$ would give
```math
a_0=\frac{(c-3)A}{2(c-1)B}\lt a\lt\frac{3A}{2B+cC_*}=a_1 .
```
Thus $`C_*/B\lt4/(c-3)=2\sqrt2/3`$. The ratio $`h/B`$ is largest at $`s=1`$, so $`C_*/B\ge2q/(1+q^2)`$. This forces $`q\lt1/\sqrt2`$.

At one we need $`c(qs+aD)\ge3A-2aB`$ for a contradiction. The inequality is affine in $`a`$. Substituting $`a_0,a_1`$ and clearing positive factors reduces it respectively to nonnegativity of
```math
\begin{aligned}
E&=2B((c-1)qs-2A)+(c-3)AD,
\\ G&=2Bqs+(cqs-3A)C_*+3AD .
\end{aligned}
```
At $`s=1`$ they factor as
```math
\begin{aligned}
E_1&=6\sqrt2(q-1/\sqrt2)
\big(q^2+(\sqrt2/6-1)q+2/3-1/\sqrt2\big),
\\ G_1&=2(q-1/\sqrt2)
\big(q^2+(7/\sqrt2-3)q-3/\sqrt2\big).
\end{aligned}
```
Each quadratic is negative throughout $`[0,1/\sqrt2]`$ by convexity and its endpoint values. For $`0\le s\le1`$,
```math
\begin{aligned}
E&=(1-s)(c-7)+s E_1+2(c-3)q^2(1-q)s(1-s),
\\ G&=s\big((1-s)(3+(c-10)q)+sG_1\big).
\end{aligned}
```
For $`s=1+t`$, $`t\ge0`$,
```math
\begin{aligned}
E&=E_1+tq\big((c-3)(2(q-1)^2+1)-4q\big),
\\ G&=G_1+tq\big((c-5)q^2+(2c-21)q+5\big)+t^2(c-7)q^3 .
\end{aligned}
```
All terms are nonnegative since $`c>7`$ and $`7/\sqrt2\lt5`$. This proves the contradiction.

Equality in (9) occurs at $`s=1`$, $`q=1/\sqrt2`$ and $`a=a_0=a_1\lt1/2`$. Indeed the three displayed samples of $`M`$ coincide. At three $`M=a^2q^2`$ and at four it vanishes, with affine interpolation. Thus $`M`$ is nonnegative and never exceeds the common value. Up to offset two, $`2Z(u)+u`$ is nondecreasing since $`F\le1/2`$. Beyond two, $`u+M(u)`$ is increasing since the maximum height of $`M`$ is $`2a^2q\lt1`$ and successive knots are one apart. Hence the minimum defining $`U`$ occurs at zero, proving sharpness.

## Applying the sharp comparisons

The [earlier example](shrinking-strips.md#the-42-cell-example) gives $`m=10`$. At the contacts in increasing order the data are
```math
\begin{array}{c|rrrrrrrrrrr}
k&-13&-12&2&3&5&7&8&9&10&11&12
\\ D_k&2&1&1&1&2&1&0&0&0&0&1
\\ T_k&-2&-1&-1&-1&-1&-2&-1&2&-1&1&-1
\end{array}
```
Only $`d_5=1`$ is nonzero. In particular the worst short costs in (7) at 5 and 9 are $`-U`$ and $`2H`$. For the fixed directions we have
```math
\begin{array}{c|rrr}
 &V_1&V_2&V_3
\\  B(5)&-3&1&2
\\  B(9)& 2&2&-1
\end{array}
```
and linear interpolation in distance. All three columns have positive size so the short decomposition above works through distance three.

### Lower bounds on the necessary ranges

Let $`R\le R(c_i)`$. Apply the decomposition leading to (8) to any sequence of changes of size tending to zero, now keeping the exact two short costs. If $`i=1,2`$ and the move has at most $`i+1`$ distances, then either all are short or at most $`i`$ are short. In the first case the cost at 9 alone is at least $`2H\ge X/(9J)`$. Otherwise (9) applies, including for arbitrary mixtures in the last row. Set $`U=H=0`$ for an empty short part.

Take $`\beta=c_i/2`$. At cap $`R(c_i)`$ the combined slope
```math
B_{V_s}(5)+\beta B_{V_s}(9)
```
is nonnegative throughout the allowed range. At $`s=1,2`$ it is strictly positive. At $`s=2+y`$ it equals $`1+y+\beta(2-3y)`$, zero at the cap. Thus the weighted sum of the changes at the two chosen offsets is at least
```math
B_z(5)+\beta B_z(9)+2\beta H-U-o(X)\ge-o(X).
```
This excludes a positive rate. Strictly below the threshold increase $`\beta`$ slightly so the combined slope is bounded below by a positive multiple of column size throughout the smaller range. This follows by interpolation and proportionality on $`[0,1]`$. Now $`2\beta H-U`$ is bounded below by a positive multiple of the short size by (5). Dividing the weighted sum by $`1+\beta`$ proves the asserted linear increase for all sufficiently small moves.

### Constructions at and above the thresholds

For $`i=1,2`$ take the equality shape for (9). Shrink all its widths by a factor $`t`$, with weights given by its downward jumps. Add the fixed distance $`2+y`$ with weight $`t\alpha`$. For $`4/5\lt y\le1`$ the slopes of $`V_{2+y}`$ are strictly negative at all maximizing integer knots other than 5 and at all interior grid nodes on maximizing intervals. At 9 and 11 they are $`2-3y`$ and $`-2-4y`$. To verify these signs use the two interior phases $`1-y,y`$ on each maximizing interval. Each slope evaluated there is affine in $`y`$ over $`[4/5,1]`$ because the only cuts are at these ordered phases in every cell. The [checker](check_strip_widths.py) verifies both endpoints, including the interior zeros at $`y=4/5`$ which become strict above it.

In the [rate formula](shrinking-strips.md#the-rate-theorem), all short costs apart from those at 5, 9 and 11 are nonpositive because $`M\ge0`$. The cost at 11 is $`H`$, so it suffices to have
```math
\frac{2H}{3y-2}\lt\alpha\lt\frac{U}{1+y}.
\tag{10}
```
This is possible exactly when $`2+y>R(c_i)`$ for these shapes. One may always take $`2+y\le3`$ and within range. At equality of the two bounds take their common value. All leading costs are then nonpositive and the two indicated maxima have leading cost zero. To see directly that the peak is $`m+o(t)`$, compare lags within twice the largest shrunk width of the integer knots by (7), with error $`O(t^2)`$ from the fixed term. Outside these neighborhoods the short linear and quadratic terms vanish. The fixed linear term interpolates between its grid values, and the inactive parts are controlled by the original affine deficit. The size is a positive multiple of $`t`$, proving the zero-rate statement at equality.

For $`y=66/79`$ use instead
```math
v_t=(83 V_t+81 V_{2t}+246 V_{3t})/1000
       +\frac{1238t}{1000}V_{2+66/79}.
```
The unscaled strip heights on three unit pieces are $`(410,327,246)/1000`$. At offsets zero through six the values of $`10^6 M`$ are
```math
311910,\ 312076,\ 312420,\ 308649,\ 160884,\ 60516,\ 0 .
```
Interpolation gives $`10^6 H=312420`$ and $`10^6 U=2277910`$. Thus (10) holds at $`\alpha=1238/1000`$. Every sufficiently small positive $`t`$ gives the required four-distance improvement. For a direct check, at $`t=1/79000`$ the peak occurs at $`9+2t`$ and the exact drop is
```math
\frac{97453177259}{3851867187500000000}.
```

## A necessary linear test with all distances allowed

Here $`R=L`$ and the word is arbitrary. A null integer $`j>0`$ can give extra strips. In particular $`L`$ is always null. Keep the columns of (3) for the non-null integers and write $`B(k)=\sum_j x_j B_{V_j}(k)`$. Use the following finite additional columns.

Take all pairs $`p=(j,e)`$ with $`j>0`$ null, $`e=\pm1`$, $`j+e`$ in range and non-null. For each cut $`i=0,\ldots,L`$ and side $`l=-,+`$ let $`r_p(i,l)`$ be the value of $`V_{j+e/4}`$ immediately on that side of the cut. It is zero off board. At distance $`j+e y`$ for small $`y>0`$ the same entries occur on strips of width $`y`$ and the rest vanishes. This is the [null-column formula](shrinking-strips.md#two-kinds-of-terms), which also treats null intervals.

For either color $`f=a,b`$ write $`f_i^- = f_{i-1}`$ and $`f_i^+ = f_i`$ for its two traces, including zero off board. At every integer cut form an interval $`I_f(i)`$ as the convex hull of its two traces. Enlarge it to $`[0,1]`$ if any of the extra entries $`r_p(i,l)`$ is nonzero there. Define
```math
\begin{aligned}
L_p(k)&=\sum_{i,l}\min_{\xi\in I_b(i+k),\ \zeta\in I_a(i-k)}
              r_p(i,l)(\xi-\zeta),
\\ E_p(k,h)&=\sum_{i,l} r_p(i,l)(b_{i+k}^h-a_{i-k}^{-h}),\qquad h=\pm1 .
\end{aligned}
```
Here the superscript denotes the indicated side. The following inequalities with nonnegative coefficients are **necessary for a positive rate**, even for arbitrary distance measures.
```math
\begin{aligned}
B(k)+w W_k+\sum_p z_p L_p(k)&\lt0 &&(k\in K),
\\ B(k)+\sum_p z_p E_p(k,h)&\lt0 &&(k,k+h\in K,\ h=\pm1).
\end{aligned}
\tag{11}
```
As in (3), if even the weak inequalities have no nonzero solution, all sufficiently small moves raise the peak at least proportionally to their size.

To prove this, apply the [rate formula](shrinking-strips.md#the-rate-theorem) on the integer grid. Work in its rescaled strip coordinates. Take the native coefficients for the fixed part, $`w=H`$ from the strips approaching zero, and $`z_p=\int y\,d\mu_p(y)`$ for the other strip families. Their common maximum width is $`Y`$. The extra change $`v_e`$ after the short change $`v_s`$ contributes, at lag $`x`$,
```math
[v_e,b-v_s-v_e/2]_x-[a+v_s+v_e/2,v_e]_x .
```
The two intermediate colors lie in the box by the common inward signs. For $`x=k+t u`$ with $`|u|\le2Y`$, every translated sample of either intermediate color from an extra strip lies within $`3tY`$ of the corresponding integer cut. It belongs to the interval just specified, since the short change alone mixes only the two adjacent values. Dividing by $`t`$ bounds the extra contribution below by $`\sum_p z_p L_p(k)`$. Use the offset for (7) giving at least $`H W_k`$ to obtain the first row. At $`u=2hY`$ into a maximizing interval every strip product vanishes and the short linear contribution is zero. The traces there give the second row exactly. One may take $`Y>0`$ even if there are no strips. Fixed terms in the formula contribute $`B(k)`$ in both cases. Finally the sum of the coefficients is at least a fixed positive multiple of the strip formula's total size by (5) and the finite column sizes. The compact simplex argument therefore gives the linear increase as well.

### When the extra column reduces to a native one

Suppose there is no equal nonempty proper prefix and suffix. Reflect to put red first and blue last. The only extra pair is $`p=(L,-1)`$. Put $`v_i=a_i-a_{L-1-i}`$ on the cells. At $`k=\epsilon j\in K`$, $`j>0`$, $`\epsilon=\pm1`$, direct substitution for the tails and a joint estimate at the interior cuts give
```math
\begin{aligned}
L_p^{\mathrm{joint}}(k)&=\min(v_{j-1},v_j)-\epsilon,
\\ E_p(k,\epsilon)&=v_j-\epsilon=B_{V_{L-1}}(k),\qquad
E_p(k,-\epsilon)=v_{j-1}-\epsilon .
\end{aligned}
```
In the first row of (11) we can replace the separate lower bound $`L_p(k)`$ by the displayed joint bound. Indeed the terminal strips have opposite equal changes at equal depth. For each depth the two on-board partners at the interior cuts $`j,L-j`$ are reflected positions. The short exchange mixes the two colors there with the same coefficient at reflected depths. Thus their difference is between $`v_{j-1}`$ and $`v_j`$, and the remaining terms give $`-\epsilon`$. This uses $`1\le j\le L-1`$ and the fact that extra strips occur only at the terminals.

In particular assume
```math
v_{j-1}\ge v_j\quad\text{whenever } k=\epsilon j\in K,\ k+\epsilon\notin K .
\tag{12}
```
Then (3) is necessary with **all distances allowed**. For a knot without an outward neighbor use the joint bound and absorb $`z_p`$ into the coefficient of $`V_{L-1}`$. If the outward neighbor maximizes, the second row already gives the desired inequality unless $`W_k>0`$. In this exception $`D_k=0`$ and $`T_k>0`$. The two boundary products in (1) give $`T_k+D_k=v_{j-1}-v_j`$ on the positive side and zero on the negative side, so the joint bound again works. Thus under (12) and the two sufficient conditions stated after (3), that test is exact at full range. Under (12) alone, if no maximum is isolated, a positive rate is equivalent to strict native first-order descent, since every $`W_k`$ is then nonnegative.

### When every maximizing knot has a maximizing neighbor

Still assume there is no matching nonempty proper prefix and suffix. Drop (12). If no maximum is isolated, a positive rate at full range is equivalent to strict first-order descent using integer distances. More generally the equivalence holds unless there are **both** an isolated maximum and a knot with $`D_k=0`$ and $`T_k>0`$.

To prove this, put $`\delta=v_{j-1}-v_j`$ at the knot $`k=\epsilon j`$ and $`g_k=B_{V_1}(k)`$. We have
```math
g_k=\begin{cases}\delta-2D_k,&k>0,
\\ -2D_k,&k\lt0 .
\end{cases}
```
If $`D_k>0`$ this is at most $`\min(0,\delta)`$ since $`D_k\ge1`$ and $`|\delta|\le2`$. At these knots the joint bound in the first row of (11) therefore dominates the slope of $`V_{L-1}+V_1`$. At $`D_k=0`$ both tails are available in the second row. Their larger value dominates the same slope because $`g_k\le\max(0,\delta)`$. Thus, for the native combination
```math
d=\sum_j x_j V_j+z_p(V_{L-1}+V_1)
```
we have $`B_d(k)\lt0`$ except possibly at isolated maxima where $`W_k`$ is negative. If there are no isolated maxima we are done. Otherwise, by hypothesis $`g_k\le0`$ everywhere on $`K`$, strictly at isolated maxima since there $`D_k\ge2`$. Adding a sufficiently large multiple of $`V_1`$ to $`d`$ proves strict descent. Conversely the strict native inequalities give a positive rate by interpolation and scaling. This extends the [earlier no-isolated case](shrinking-strips.md#what-changes-at-isolated-maxima) to include the terminal null distance.

## Reproduction and scope

Run `python3 -I -O -B check_strip_widths.py` here. The [checker](check_strip_widths.py) verifies the original word, the slopes and the displayed strip data. It compares (4) to direct odd correlations on a small height grid and checks the polynomial expansions by interpolation. For the four-distance witness it reconstructs the step profile and sweeps all differences of cuts, using the slope changes given by minus the cross-correlation of the red and blue jumps. It also checks the full-range lower bounds and exact tails with simultaneous null strips on all balanced words through eight cells. It checks the terminal replacement on all balanced words without a matching proper prefix and suffix through fourteen cells, up to reflection. The inequalities for arbitrary real weights and widths are written arguments. No Lean verification is claimed.

A [separate internal review](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8084407522) checked the height estimate, the sharp two-width comparison, the simultaneous null strips and the terminal replacement. A second exact computation of the four-distance example checked all 2,117 distinct differences of knots. The review was conducted in a separate Codex session under the same account. No external refereeing is claimed.

The [integral size bound](local-exchange-mass.md), [variable-width formula](shrinking-strips.md) and its 42-cell example are earlier work in this campaign. [Fang](https://hexagonmath.org/pdf/2612.00872v1) treats refinement at fixed means. [Ercan, sections 5–6](https://hexagonmath.org/pdf/2612.07534v1#page=11) studies variations and repair near jumps. The height comparison, sharp one- and two-width bounds and resulting range distinctions concern exchanges of the original word. The comparison covered those sources, both repository branches and the [tracking thread](https://github.com/1337isnot1337/solved-conjectures/issues/1278). The example starts above the known upper bound for the limiting constant. These results leave open universal exchange descent at unrestricted distances and amplitudes, finite attainment and the value of the constant.
