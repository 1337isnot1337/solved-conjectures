# Which exchanges through half a cell lower the peak?

**Partial theorem for Erdős #36. Independent review pending.** For every balanced binary word, two tests on the internal jumps decide whether any nonnegative mixture of exchange distances at most half a cell can strictly lower the full peak. Whenever one works, **one distance of exactly half a cell works**. In particular, five consecutive maximizing shifts force the use of a longer distance.

We also find the sharp smaller ranges in a large subclass. For opposite end colors we can use the test on just **one sign** and get a sharp range extending through the two solid ends. This includes arbitrarily long runs on the other sign. [An example](#seven-consecutive-maxima) has every cell in a maximizing pair and needs a distance strictly greater than $`3/2`$. The general existence of an improving exchange, finite attainment and the value of the limiting constant remain open.

## The half-cell test

Let $`a`$ be a red indicator on $`L=2n`$ unit cells indexed from zero, with mass $`n`$. Extend it and its on-board complement $`b`$ separately by zero. Write
```math
C(x)=\int a(t)b(t+x)\,dt,\qquad m=\max C,\qquad K=\{k\in\mathbb Z:C(k)=m\}.
```
The overlap interpolates linearly between integers. A balanced profile in the unit box with smaller peak rules out attainment of the limiting ratio by this partition. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://arxiv.org/abs/1609.08000) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

An ordinary exchange adds to $`a`$ a nonnegative combination of the $`V_s`$. At a board point $`t`$ this column sums $`a(t\pm s)-a(t)`$ over on-board neighbors. Each column preserves mass, and we require the resulting profile to stay in the unit box. A range $`r`$ allows all real distances in $`(0,r]`$. The obstructions below allow arbitrary finite nonnegative measures of distances. The constructions use finitely many distances. We always test the maximum over **all real lags**.

For $`1\le i\lt L`$ put $`J_i=a_i-a_{i-1}`$, with $`J_i=0`$ elsewhere. Define
```math
T_k=\sum_i J_iJ_{i+k},\qquad
D_k=2C(k)-C(k-1)-C(k+1)\quad(|k|\lt L).
```
An edge is a pair $`k,k+1\in K`$. An interior knot is $`k\in K`$ with $`k-1,k+1\in K`$, equivalently a contact with $`D_k=0`$.

**Theorem 1.** An ordinary exchange of range $`1/2`$ lowers the peak if and only if

1. $`T_k+T_{k+1}\lt0`$ at every edge,
2. the interior values $`T_k`$ are either all strictly negative or all strictly positive.

An empty list passes. Use $`a+pV_{1/2}`$ with $`p=1/2`$ if there are no interiors. Otherwise take $`p`$ sufficiently close to $`1/2`$, below it for negative interior values and above it for positive ones.

## Two neighboring jumps at a real lag

We use the [strip calculation](strip-widths.md#applying-the-bound-to-the-peak) over an entire unit interval. Both neighboring lags can now contribute. For a measure of exchanges through $`r\le1/2`$, let $`F(t)`$ be the weight of distances strictly greater than $`t\ge0`$. At distance $`t`$ to the left and right of an internal jump $`J_i`$ the changes are $`J_iF(t)`$ and $`-J_iF(t)`$ respectively. The strips do not overlap except at endpoints. Thus feasibility is exactly total weight at most one, since at least one jump occurs. Write
```math
\begin{aligned}
 Z(x)&=\int_x^\infty F(t)\,dt,
\\ Q(x)&=2\int_0^\infty F(t)F(t+x)\,dt-\int_0^x F(t)F(x-t)\,dt,\qquad M=Z-Q .
\end{aligned}
```
For the moved overlap $`C'`$, with $`0\le x\le1`$ and $`-L\le k\lt L`$,
```math
\begin{aligned}
 C'(k+x)-C(k+x)
 &=T_kM(x)-D_kZ(x)
\\ &\quad+T_{k+1}M(1-x)-D_{k+1}Z(1-x).
\end{aligned}
\tag{1}
```
Use **$`D_{-L}=D_L=0`$** here, since at the last two exterior lags the linear coefficient is zero.

In detail, write $`A_i=a_i-a_{i-1}`$, $`B_i=b_i-b_{i-1}`$ for the full jumps including the endpoints. Use $`[u,v]_k=\sum_i u_i v_{i+k}`$. Against a translated original step, the odd strip at a jump integrates to zero unless a translated cut crosses it. At offset $`x`$ the two linear terms have combined coefficient $`-[J,B]_k+[A,J]_k`$ on $`Z(x)`$, by integrating the two strips up to that cut. The cut on the other side gives the same formula with $`k+1,1-x`$. Now $`[A,B]_k=2C(k)-C(k-1)-C(k+1)`$. In this sum the internal-internal term is $`-T_k`$, and the exterior-exterior term is zero for $`|k|\lt L`$, including at zero by disjoint colors. Thus the linear coefficient equals $`T_k-D_k`$. At $`\pm L`$ neither internal jump can contribute. The autocorrelation of one odd strip with its translate is $`Q`$, with opposite halves giving the subtracted term. Its support through distance $`2r`$ allows only the two indicated jump separations, giving (1).

Put $`\rho_k=T_k+D_k`$. For $`1\le k\lt L`$,
```math
 \rho_k=P_k-P_{k-1},\qquad P_i=a_0 b_i+b_{L-1}a_{L-1-i}.
\tag{2}
```
These are the two terms with one exterior jump. For negative lags swap the colors and use the magnitude. Also $`\rho_0=\rho_{\pm L}=0`$. Hence the sum of $`\rho`$ over any consecutive block on one sign is at most two in absolute value, since $`0\le P_i\le2`$.

## Proof of Theorem 1

At an edge midpoint, $`Z(1/2)=0`$ and $`M(1/2)\ge0`$ by the convolution integral. Strict decrease requires condition 1. At an interior knot the change is just $`T_kM(0)`$, with the same scalar at every knot. This requires condition 2.

For sufficiency, first take weight $`1/2`$ at a single distance $`0\lt r\le1/2`$. Then
```math
 4M(x)=w(x)=\min\{x,(2r-x)_+\},\qquad 2Z(x)=(r-x)_+ .
\tag{3}
```
At integers $`C'(k)=C(k)-rD_k/2`$. Inside the difference range this is a convex average with positive coefficients at $`k-1,k,k+1`$, so only interior knots retain $`m`$.

We check inactive intervals once for all these radii. Put $`d_i=m-C(i)`$. For $`0\lt x\le1/2`$ write $`w=w(x)`$, $`w'=w(1-x)`$ and $`U=(2r-x)_+`$. Thus $`0\le w'\le w\le x`$ and $`w\le U\le1-x`$. Equations (1)–(3) give
```math
\begin{aligned}
4(C'(k+x)-m)
&\le 2w-(4(1-x)-2U+w')d_k
\\ &\quad -(4x+U-2w')d_{k+1}.
\end{aligned}
\tag{4}
```
Indeed $`w\rho_k+w'\rho_{k+1}\le2w`$ by the bounds on single and adjacent terms. The other contributions beyond the original loss are $`-UD_k-w'D_{k+1}`$. Use $`D_i\ge d_{i-1}+d_{i+1}-2d_i`$, with the inequality covering the outer convention. Both coefficients of the subtracted deficits exceed $`2w`$. The second is at least $`3x`$. The first is at least $`2(1-x)+w'`$, and equality with $`2w`$ would require $`x=w=1/2`$, when $`w'=1/2`$. Each nonzero deficit is an integer at least one. Reversing the two endpoints proves strictness throughout every open interval with an inactive endpoint.

At $`r=1/2`$, the midpoint of each edge strictly falls by (1) and condition 1. The moved profile has a half-cell grid. All its knots are now strict except the old interiors. Changing the weight to $`p`$ gives $`M(0)=r p(1-2p)`$. Condition 2 permits a common arbitrarily small weight change that lowers every interior. The other finitely many strict inequalities persist. Interpolation proves the theorem.

**Long runs.** Three consecutive interior knots cannot pass. The positive option fails on adjacent interiors by condition 1. The negative option would give a sum at most minus three in (2), since $`D_k=0`$ on the interiors. Thus five or more consecutive maximizing shifts forbid every ordinary exchange in this range. If each original cell is repeated $`q`$ times, the same obstruction holds through range $`q/2`$ in the new units, by scaling the whole problem.

## Sharp smaller ranges

**Theorem 2.** Suppose the half-cell test passes and every interior $`T_k`$ is negative. This includes the case of no interior knots. For $`0\lt r\le1/2`$ the exact condition for strict improvement is $`r>r_*`$. Start $`r_*`$ at zero and take the maximum of all applicable entries below. Inspect both orders $`i,j`$ of every edge.

| Condition | Contribution |
| --- | --- |
| Any edge | $`1/4`$ |
| $`T_i=0`$ | $`1/3`$ |
| $`T_i=1,\ T_j\le-3`$ | $`3/8`$ |
| $`T_i=1,\ T_j=-2`$ | $`2/5`$ |

Indeed $`T_i>0`$ on an edge requires $`D_i\ge1`$ by hypothesis. Equation (2) then forces $`T_i=D_i=1`$. The other value is at most minus two. This theorem and Theorem 1 decide **every** range through half a cell on words with at least four consecutive maximizing shifts. The smaller-range question for positive interiors is left open.

Measure $`x`$ from $`i`$ toward $`j`$, so (1) uses $`x`$ at $`i`$. At $`r\le1/4`$ the midpoint cannot change. For $`T_i=0`$ and $`r\le1/3`$, use $`x=r`$. Both linear terms vanish and the other strip correlation has already ended.

For $`T_i=D_i=1`$ and $`1/4\lt r\le3/8`$ take $`x=1-2r`$. The change is $`-Q(x)\ge0`$. To see the sign, expand the two copies of $`F`$ as integrals of indicators of intervals of lengths $`s,t\le r`$. Symmetrizing the two lengths gives the integrand of $`-Q(x)`$
```math
 (s+t-x)_+ + (s-t-x)_+ +(t-s-x)_+ -2(s-x)_+-2(t-x)_+ .
```
If $`t\le x`$ this is nonnegative by convexity of the positive part, and likewise for $`s\le x`$. If both exceed $`x`$ it is at least $`3x-s-t\ge0`$.

For $`T_j=-2`$ and $`3/8\lt r\le2/5`$, take $`x=r`$. The change is $`M(r)-2M(1-r)`$. At $`y\ge r`$ the integrand of $`M(y)`$ is $`(s+t-y)_+`$. Since $`s+t\le2r\le2-3r`$, the first term dominates twice the second pointwise. This proves necessity even for measures.

Conversely take weight $`1/2`$ at $`r>r_*`$. In the half-edge $`0\lt x\le1/2`$ we have $`w(x)>0`$. When $`T_i\lt0`$, its contribution dominates any positive one from $`j`$ by the strict sum condition and $`w(x)\ge w(1-x)`$. When $`T_i=0`$, we have $`D_i>0`$, so either $`x\lt r`$ gives strict loss or $`1-x\lt2r`$ gives it through $`T_j\lt0`$.

For $`T_i=1`$ put $`b_*=-T_j\ge2`$. Four times the change on $`[0,r]`$ is
```math
 3x-2r-b_*(2r-1+x)_+ .
```
At its endpoints and possible corner the values are $`-2r`$, $`r-b_*(3r-1)`$ and $`3-8r`$, all negative under the table. On $`[r,1/2]`$ it equals $`2r-x-b_*(2r-1+x)`$, decreasing. This proves strictness on the open edges. Equation (4) handles the remaining open intervals. Only the interior knots need a slightly smaller weight. With one distance the profile has finitely many cuts and the possible lag breakpoints are their pairwise differences, independent of the weight. Include all old integers in this finite list. The strict signs persist there and (1) makes the interior signs strict as well.

## Opposite end colors and longer ranges

**Theorem 3.** Suppose the first $`h`$ cells are red and the last $`h`$ blue, $`h\ge1`$. Apply the two conditions of Theorem 1 **only to positive edges and positive interior knots**. If they pass, then for every $`1/2\le r\le h`$ an ordinary range-$`r`$ exchange lowers the full peak exactly when
```math
 4r>W ,
```
where $`W`$ is the largest width of a negative maximizing interval, zero if there is none. Width counts the gaps between knots. No matching assumption on the two signs is needed.

Use the [opposite-end convolution identity](opposite-end-exchanges.md#two-convolution-identities). Continue red constantly by one on the left and zero on the right, and blue by its complement. Write $`R(t)`$ for their overlap at shift $`-t`$. Then $`R(t)=C(-t)`$ for $`t\ge0`$ and $`R(t)\le m`$ for $`t\ge-h`$. Every negative maximizing magnitude exceeds $`h`$, since $`C(t)-C(-t)=t`$ through $`h`$. For a symmetric exchange kernel $`K_0`$ of mass one supported in $`[-r,r]`$, with nonnegative off-center weights, the new negative overlap at magnitude $`t`$ is $`(K_0*K_0*R)(t)`$. Each positive-distance atom and its reflection have weight equal to the exchange coefficient. The central weight may be negative. Necessity follows at once at the midpoint of a plateau of width at least $`4r`$.

For sufficiency take
```math
 K_0=(1-2p)\delta_0+p(\delta_{-1/2}+\delta_{1/2})
```
from Theorem 1 on the positive side. At negative lags $`\rho_k=0`$ by (2) with swapped colors. Thus $`T_k=-D_k`$ there. At $`p=1/2`$ no negative half-grid knot exceeds $`m`$ by (1), (3) and (4). Equality at an integer requires an interior, and equality at a midpoint requires two consecutive interiors. At all such knots both relevant coefficients vanish in (1) wherever the strip terms contribute. These equalities therefore persist as $`p`$ changes slightly. The strict inequalities persist by continuity. By interpolation every negative equality is at an original maximizing lag.

Choose an even subdivision factor $`q`$ with $`s=\lfloor qr\rfloor/q\ge1/2`$ and $`4s>W`$. Let $`U`$ be the uniform probability on the grid through $`[-s,s]`$ of step $`1/q`$. **The mixed kernel $`K_0*U`$ is nonnegative** even for $`p>1/2`$. At each site of $`U`$, at least one translate by a half unit covers the site. Hence its coefficient is at least $`(1-p)U(\{0\})`$. Outside the support only positive terms can occur.

Use $`(1-\epsilon)K_0+\epsilon U`$ for sufficiently small $`\epsilon>0`$. This is a convex combination of two feasible ordinary moves. At every negative grid equality of the first profile, the mixed kernel samples only arguments above $`-h`$, so its average of $`R`$ is at most $`m`$. The same holds for $`U*U`$ with **strict** inequality. Indeed every grid point through radius $`2s`$ receives positive weight. A window meeting zero samples $`R(0)=0`$. Otherwise equality at all those points would give a negative maximizing interval of width $`4s`$ by interpolation. Thus the term with coefficient $`\epsilon^2`$ in the convolution square enforces strict decrease even when both other terms tie. Strict inequalities at the other finitely many grid lags persist. This proves the result over all real shifts.

### Seven consecutive maxima

On `110000001001101111110101101000` every cell occurs in a maximizing pair. The peak is seven and the contacts are
```math
 -14,-13,-12,-11,-10,-9,-8,-6,\quad 1,2,4,5,6 .
```
On the positive contacts the jump correlations in order are $`-7,0,-2,1,-3`$. The only positive interior knot is 5. Here $`h=2`$ and $`W=6`$, so the allowed range must exceed $`3/2`$ and any larger cap works. The ordinary exchange
```math
 a+\frac{97V_{1/2}+16V_1+16V_{3/2}+16V_2}{288}
```
give peak $`565/81\lt7`$ at $`-11`$. This is the equal mixture of the weight $`9/16`$ half-cell move and the uniform kernel on nine half-grid sites. Repeating cells gives arbitrarily long runs with the same scaled threshold.

## Checks and scope

Run the [standard-library replay](check_half_cell_range.py) from this directory.

```sh
python3 -I -O -B check_half_cell_range.py
```

The checker takes one representative per color swap through 18 cells. Of 33,098 words, 30,267 pass Theorem 1. Direct profiles at half-cell weights $`7/16,1/2,9/16`$ give exactly these decisions. Among the passing words 664 have longest run three and four have longest run four. The checker samples each cutoff and a distance just above it, compares (1) at every refined lag on 1,911 profiles, and verifies the endpoint examples. The proofs handle arbitrary lengths and the continuum of distances.

The [earlier strip estimate](strip-widths.md) concerned small changes. The [real-distance test](real-exchange-cutoff.md) concerns integer lags for its finite-amplitude assertion. The [opposite-end theorem](opposite-end-exchanges.md) gives the negative-side obstruction and full-peak sufficiency for matched contacts and some additional configurations. Here we combine the two neighboring strip contributions at every real lag and use a mixed convolution to handle independent negative runs. The bounded comparison for [#1278](https://github.com/1337isnot1337/solved-conjectures/issues/1278) also covered both branch catalogues and the [earlier source review](review.md). These are author checks of partial research. No full resolution or Lean verification is claimed.
