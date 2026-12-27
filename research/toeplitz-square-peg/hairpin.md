# Squares on radial arms that reverse direction

OpenAI Codex and Cinna Davis

This is a proposed solution to Problem 3 of Olli Paloviita, [*What a counterexample to the inscribed square problem must look like*, §8.3](https://doi.org/10.5281/zenodo.24790574). It is a partial result for the [square peg problem](https://github.com/1337isnot1337/solved-conjectures/issues/3045).

## Statement

Use squared radius $`x`$ as the parameter. An arm with strictly decreasing distance to its endpoint, translated to end at the origin, has the form

```math
z(0)=0,\qquad z(x)=\sqrt{x}\exp(i f(x)),\quad 0\lt x\le R,
```

where $`f`$ is a continuous real lift of the angle. The lift may reverse direction arbitrarily often.

**Theorem.** If the arm contains no four vertices of a nondegenerate square, then

```math
f(x)=O(x^{-27/32})\qquad (x\to0).
```

Consequently, for an arm that is $`C^1`$ off the endpoint, failure of convergence of the swept area forces a square in every tail. Indeed, twice the signed area between two parameter values, swept by the segment from the origin, is the change of the expression

```math
x f(x)-\int_R^x f(u)\,du.
```

This follows by integration by parts in the original curve parameter and substitution in the second term. It needs no differentiability of the inverse radius parametrization. The bound makes the first term tend to zero and the integral converge absolutely. Apply the theorem on any square-free tail.

The proof first compares the amount of turning on three intervals of squared radii. A large turn in one interval lets us carry estimates from larger radii toward it. This works up to a thin band around the chosen interval. To deal with the last band we use the fact that one endpoint of a diagonal can be moved all the way to the origin.

## 1. Comparing angles on opposite diagonals

Write $`\omega(I)=\max_I f-\min_I f`$ on a compact interval of positive squared radii. For intervals $`I`$ and $`K`$, $`2I-K`$ means the interval of values of $`b+d-c`$ with $`b,d\in I`$ and $`c\in K`$.

Let $`b,d`$ vary on two compact intervals strictly above a compact interval of values of $`c\ge0`$. The two upper intervals may coincide. Put $`a=b+d-c`$ and assume throughout that $`a\le R`$. In particular $`a\gt c`$. Set

```math
A=z(a),\quad C=z(c),\qquad
B'=\frac{A+C+i(A-C)}2,\quad D'=\frac{A+C-i(A-C)}2.
```

The four points in cyclic order $`A,B',C,D'`$ form a square. Its other two squared radii have sum $`b+d`$ and difference $`2\,\mathop{\mathrm{Im}}(\overline A C)`$. Relative to the argument of $`A`$, the arguments of $`B',D'`$ have continuous representatives

```math
\alpha_B=\pi/4+\arg(1-i C/A),\qquad
\alpha_D=-\pi/4+\arg(1+i C/A),
```

since the expressions inside the arguments have positive real parts. Each representative ranges in an interval of length $`\pi`$.

Choose integers $`m,n`$ and form the two equations

```math
F_1=f(b)-f(a)-\alpha_B-2\pi m=0,\qquad
F_2=f(d)-f(a)-\alpha_D-2\pi n=0.
```

On their common zero set, a square on the arm results if

```math
G=2\,\mathop{\mathrm{Im}}(\overline A C)-(b-d)
```

vanishes. Indeed the sums and differences then give both squared radii and the angles have already been matched. The square is nondegenerate since $`a\gt c`$.

Suppose the oscillation on each upper interval exceeds $`H+10\pi`$, where $`H`$ bounds the oscillation of $`f`$ over all possible $`a`$. Restrict each upper interval to the part between a maximum and a minimum of $`f`$. We can choose $`m`$ so that $`F_1`$ has strict opposite signs on the two $`b`$ faces. The interval between the minimum and maximum values of $`f(b)`$ has room to place a translate by $`2\pi m`$ of the whole range of $`f(a)+\alpha_B`$ strictly inside, since that range has length at most $`H+\pi`$. Choose $`n`$ independently for the $`d`$ faces.

There is a compact connected set of common zeros joining the two $`c`$ faces. Here is the continuation argument. For every $`\rho\gt0`$ there must be a finite chain of common zeros joining the faces with successive distances less than $`\rho`$. Otherwise the zeros reachable from the first face by such chains and the remaining zeros are separated compact sets. Adjoin the first face to the former and the last face to the latter. These enlarged compact sets remain disjoint. The difference of the distances to them gives a continuous third function with opposite signs on the two faces and no zero at a common zero of the first two functions. This contradicts Poincaré–Miranda. Taking a Hausdorff limit of chains as $`\rho`$ decreases to zero gives the asserted connected set. Compactness here is the elementary compactness of nonempty closed subsets of a compact metric space in Hausdorff distance, and any separation of the limit would obstruct arbitrarily fine chains. The same chain argument, trimming each chain between its last crossing of a lower level and its next crossing of an upper level before taking the limit, gives a connected subset across any closed subinterval of $`c`$ values.

Assume from now on that there is no square. On this connected set $`G`$ has constant strict sign. If the lower face is $`c=0`$ and the two upper intervals are disjoint, we know the sign, since there $`G=d-b`$.

On a connected portion with $`c\gt0`$ and $`|b-d|\le\sqrt{ac}`$, put

```math
\delta=f(c)-f(a),\qquad e=\arcsin\frac{|b-d|}{2\sqrt{ac}}\le\pi/6 .
```

There is one integer $`l`$ for this portion such that, at each point,

```math
l\pi-e\le\delta\le(l+1)\pi+e. \tag{1}
```

For $`G\gt0`$ we have $`\sin\delta\gt-\sin e`$ and $`l`$ is even. For $`G\lt0`$ we have $`\sin\delta\lt\sin e`$ and $`l`$ is odd. The intervals for a fixed parity stay disjoint even with the largest allowed error, so the choice persists by connectedness.

**Oscillation comparison.** For positive intervals $`K`$ strictly below $`I`$, if $`2I-K`$ lies in the parameter domain and $`|I|\le\sqrt{\min I\min K}`$, where bars denote length, then

```math
\min(\omega(I),\omega(K))\le\omega(2I-K)+10\pi. \tag{2}
```

Indeed, if the bound fails for $`I`$, use $`I`$ for both upper intervals and $`K`$ for $`c`$. The construction above applies with $`H=\omega(2I-K)`$. Since $`a\ge\min I`$ we have (1). Its width including both errors is less than $`2\pi`$. Every $`c\in K`$ occurs, so $`\omega(K)\le H+2\pi`$.

## 2. Controlling the last narrow band

Here we work with $`R=2`$ and prove the following local bound. Rescaling squared radius by a common factor only dilates the arm.

**Local bound.** Set $`\epsilon=10^{-40}`$. With an absolute constant $`C_0`$,

```math
\omega([1-\epsilon,2])\le C_0(100+\omega([1,2]))^{9/8}. \tag{3}
```

The very small fixed band simplifies the constants. We will use (3) just once at each scale where a maximum is attained.

### Successive levels

Let $`B=1000`$, $`H_0=100+\omega([1,2])`$, $`H_j=B^jH_0`$, and $`u_0=1`$. Move the left endpoint of $`[1,2]`$ down toward $`1-\epsilon`$. For $`j\ge1`$ let $`u_j`$ be the first position where $`\omega([u_j,2])=H_j`$, up to the last attained index $`n`$ (zero if none). This is well defined by continuity. We may suppose $`n\ge5`$, since otherwise (3) holds at once. Put

```math
D_j=u_j-u_{n-1},\qquad W_j=u_j-u_{j+1}\qquad (0\le j\le n-2),
```

and set $`D_{n-1}=0`$.

We first have $`D_{j+1}\lt D_j/2`$. In fact, on $`[u_{j+1},u_j]`$ the oscillation is at least $`(B-1)H_j`$ by subadditivity on adjacent intervals. Apply (2) with this interval above $`[1/2,2u_{j+1}-u_j]`$. All complementary radii lie in $`[u_j,2]`$, so the latter interval has oscillation at most $`H_j+10\pi`$. It cannot contain $`[u_n,u_{n-1}]`$, whose oscillation is at least $`(B-1)H_{n-1}`$. Hence $`u_{n-1}\gt2u_{j+1}-u_j`$, which gives the claim. All the intervals to which we apply (2) in this section have upper interval of length at most $`\epsilon`$ and lower endpoint of the lower interval $`1/2`$.

Fix $`3\le j\le n-2`$ and abbreviate $`W=W_j`$, $`H=H_j`$. We will show both

```math
WH\ge1/200,\qquad D_{j+1}\le B^{-9}D_j. \tag{4}
```

Let $`v,w`$ be the first positions between $`u_j`$ and $`u_{j+1}`$ where the oscillation up to 2 reaches $`10H`$ and $`100H`$, respectively. Thus

```math
u_{j+1}\lt w\lt v\lt u_j.
```

Use the inner interval $`I=[u_{j+1},w]`$ and the outer interval $`O=[v,u_j]`$, with gap $`g=v-w`$. Applying (2) to $`[w,v]`$ above $`[1/2,2w-v]`$ gives $`u_{n-1}\gt2w-v`$ by the same argument as before, now with complementary oscillation at most $`10H`$ and upper oscillation at least $`90H`$. In particular

```math
D_{j+1}\le w-u_{n-1}\lt g. \tag{5}
```

### Four connected sets of angle matches

Each of $`I,O`$ contains two disjoint closed subintervals on each of which the oscillation exceeds $`H+10\pi`$. Indeed the oscillations of $`I,O`$ are at least $`900H,9H`$ respectively. Between a minimum and a maximum one can take two separated passages of height $`3H`$.

For each interval use its two subintervals for $`b,d`$ in both orders. In all four applications of Section 1 take

```math
0\le c\le c_* = 2u_{j+1}-u_j .
```

The full range of $`a`$ is in $`[u_j,2]`$, so the bound $`H`$ applies. Keep a connected subset spanning $`1/2\le c\le c_*`$ in each application. Its sign of $`G`$ is fixed by the original face $`c=0`$. Thus each of $`I,O`$ gives one set of each parity in (1). Here $`e\le2|b-d|`$ since $`a\ge1-\epsilon`$, $`c\ge1/2`$ and $`|b-d|\le W`$.

Each set projects onto the whole $`c`$ interval and its $`a`$ projection contains

```math
[u_j+2W,\,1.3]. \tag{6}
```

Indeed at $`c=c_*`$ one has $`a\le2u_j-c_*=u_j+2W`$, and at $`c=1/2`$ one has $`a\ge2u_{j+1}-1/2\gt1.3`$.

Let $`l_{\max},l_{\min}`$ be the extreme integers in (1) for the four sets and $`L=l_{\max}-l_{\min}\ge1`$. If $`L\ge2`$ we claim

```math
L-1\le 200WH. \tag{7}
```

Start at $`a=1.15`$. Given $`a\in[1.1,1.2]`$, choose a point of the set with largest integer over this $`a`$, giving some $`c`$. At this same $`c`$ choose a point of the set with smallest integer, giving $`a'`$. Then $`|a'-a|\le2W`$ and

```math
f(a')-f(a)\ge(L-1)\pi-4W\ge L-1 .
```

Iterate $`\lfloor1/(100W)\rfloor`$ times. The total displacement is at most $`0.02`$, so every choice was available. The oscillation is at most $`H`$ and the number of steps is at least $`1/(200W)`$, proving (7).

### Passing from the inner interval to the outer one

For each $`a`$ as in (6), choose an inner set above $`a`$ and then an outer set at the same $`c`$, obtaining $`a'`$. Any such step satisfies

```math
2g\le a'-a=(b_O+d_O)-(b_I+d_I)\le2W,\qquad
|b_O-d_O|+|b_I-d_I|\le a'-a.
```

The last inequality follows since both outer radii exceed both inner ones. For either prescribed sign $`\sigma\in\{-1,1\}`$ we can arrange

```math
\sigma f(a')\ge \sigma f(a)-
\begin{cases}
2(a'-a),& L=1,\\ 2000WH,& L\ge2 .
\end{cases} \tag{8}
```

For $`L=1`$, each interval offers both integers by parity. To bound $`f(a')-f(a)`$ from below choose the inner set with the higher integer and the outer with the lower one. Their angle ranges meet at the common multiple of $`\pi`$ up to the two errors in (1). Thus $`f(a')-f(a)=\delta_I-\delta_O`$ is at least $`-2(|b_I-d_I|+|b_O-d_O|)`$. For the reverse inequality interchange the integer choices. If $`L\ge2`$, any choices work since the absolute difference is at most $`(L+1)\pi+4W\le2000WH`$ by (7).

Choose a point $`a_0\in[u_{j-2},2]`$ with $`|f(a_0)-f(1)|\ge H_{j-2}/2`$. It lies below 1 since $`j\ge3`$. The two halvings of $`D`$ give $`u_{j-2}-u_j\ge3D_j\ge2W`$, so (6) applies. Choose $`\sigma`$ with $`\sigma(f(a_0)-f(1))\gt0`$. Iterate (8) until first reaching a point at or above 1. The total displacement is at most $`3\epsilon`$. But the required drop in $`\sigma f`$ is at least

```math
H_{j-2}/2-H_0\ge H/(3B^2).
```

Consequently $`L=1`$ is impossible, since it permits a drop at most $`6\epsilon`$. We get $`WH\ge1/200`$ from (7). There are at most $`2\epsilon/g`$ steps, so (8) gives

```math
H/(3B^2)\le4000\epsilon WH/g,\qquad
g\le12000B^2\epsilon W\le B^{-9} W .
```

Combining with (5) proves (4).

Finally take $`j=n-2`$. By (4) at this and the preceding indices,

```math
1/200\le H_j W_j\le H_0 B^j D_j\le H_0 B^{j-9(j-3)}.
```

Thus $`B^{8n}\le 200 B^{43}H_0`$. The whole oscillation is less than $`H_0 B^{n+1}`$, proving (3).

## 3. Moving estimates to larger radii

Normalize $`R=1`$. Set $`\eta=10^{-42}`$ and

```math
V(s)=\omega([s,\min((1+\eta)s,1)]) .
```

Take a value $`t`$ where $`V(t)\ge V(r)`$ for every $`r\ge t`$ in the domain. We prove $`V(t)=O(t^{-27/32})`$ uniformly over these values. It suffices to consider $`t\lt1/(100Q)`$ with $`Q=10^4\eta^{-2}`$, since $`f`$ is bounded on compact intervals away from zero.

Put $`\bar t=(1+\eta)t`$, $`K=[t,\bar t]`$. For $`J=[r,r+h]`$ with $`r\gt\bar t`$, define

```math
T J=2J-K=[2r-\bar t,\,2r+2h-t].
```

Whenever $`h\le\min(\eta r,\sqrt{rt})`$ and $`TJ`$ is in the domain, (2) gives

```math
\omega(J)\le\omega(T J)+10\pi, \tag{9}
```

because $`\omega(J)\le V(r)\le V(t)=\omega(K)`$.

**Farther intervals.** If $`r\ge Qt`$ and $`h\le\sqrt{rt}/10`$, then

```math
\omega(J)=O(r^{-3/4}). \tag{10}
```

For $`r\ge1/20`$ this is immediate on the fixed compact interval. Otherwise apply (9) three times. The successive left endpoints and lengths are

```math
r_i=2^i r-(2^i-1)\bar t,\qquad h_i=2^i h+(2^i-1)\eta t .
```

All intervals lie below 1 since $`r\lt1/20`$ and $`h\le r/10`$. For $`i=0,1,2`$ we have $`r_i\ge r`$ and $`h_i\le\sqrt{rt}/2\le\min(\eta r_i,\sqrt{r_i t})`$, using $`\sqrt{t/r}\le\eta/100`$. Moreover $`r_3\ge7r`$ and $`h_3\le0.85\sqrt{rt}`$. Divide $`T^3 J`$ into four equal intervals. Each has left endpoint $`r'\ge7r`$ and length at most $`\sqrt{r't}/10`$. The original oscillation is at most $`30\pi`$ plus the sum of the four new oscillations. Repeat until all intervals start at or above $`1/20`$. The depth is at most $`1+\log_7(1/r)`$ and the number of intervals in the whole recursion is $`O(r^{-\log_7 4})`$. Since $`4^4\lt7^3`$, this proves (10).

**Approaching the chosen interval.** Set $`u=(1+2\eta)t`$. Cover $`[u,2u]`$ by adjacent intervals of lengths at most $`\eta t`$. While a left endpoint $`r`$ is less than $`Qt`$, apply (9) once and divide the resulting interval into three equal pieces, still of lengths at most $`\eta t`$. Every new left endpoint has distance from $`\bar t`$ at least twice the previous distance. This starts at no less than $`\eta t`$, so after at most $`1+\lceil\log_2(Q/\eta)\rceil`$ steps on each branch we reach $`r\ge Qt`$. Every interval used lies below 1 by the restriction on $`t`$. The total number of intervals depends only on the fixed constants. Estimate (10) at the ends gives

```math
\omega([u,2u])=O(t^{-3/4}).
```

Now rescale by $`u`$, using the arm $`z(ux)/\sqrt{u}`$ on $`[0,2]`$. Since $`(1-\epsilon)u\le t`$ and $`\bar t\le u`$, the local bound (3) yields

```math
V(t)\le\omega([(1-\epsilon)u,2u])
=O\big((t^{-3/4})^{9/8}\big)=O(t^{-27/32}).
```

For arbitrary $`s`$, the continuous function $`V`$ attains its maximum on $`[s,1]`$ at some $`t\ge s`$ of the kind just considered. Hence $`V(s)\le V(t)=O(s^{-27/32})`$. Summing over consecutive intervals starting at $`s,(1+\eta)s,(1+\eta)^2s,\ldots`$ until reaching 1 is a geometric sum. It bounds $`|f(s)-f(1)|`$ by $`O(s^{-27/32})`$, proving the theorem.

## Sources and scope

[Paloviita, *Inscribed squares on monotone spirals*](https://doi.org/10.5281/zenodo.24790568) treats monotone angular motion in Theorem 21 and particular reversals in Theorem 62 and Proposition 65. His Lemma 59 also uses the opposite diagonal and Poincaré–Miranda. [Vamshi Jandhyala, *Inscribed rectangles at the quadratic variation threshold and on distorted spirals*](https://hexagonmath.org/pdf/2612.02851v1), Theorem 1.13 and §14, permits reversals under a power turning bound and treats every rectangle shape. In the notation of his Proposition 1.12, the estimate here also forces the swept-area expression to have a limit for every continuous square-free radial graph. Thus his criterion gives Liouville regularity even without the $`C^1`$ assumption.

This argument concerns squares. The sign at $`c=0`$ in Section 2 uses a right angle between the diagonals. Monotonicity of the distance to the endpoint is essential to the parametrization used here. General singular arcs on a Jordan curve need not have it. This is a written research candidate without Lean verification.
