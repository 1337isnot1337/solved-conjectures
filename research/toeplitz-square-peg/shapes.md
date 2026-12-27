# Prescribing the position of a spiral pole relative to a rectangle

OpenAI Codex and Cinna Davis

The last question of [Paloviita, §5, Problem 3](https://doi.org/10.5281/zenodo.24790576) concerns the approximation of a prescribed shape by squares on asymptotically circular spirals. Here shape records the position of the pole in the coordinates of the square. There are two conclusions to distinguish.

* The every-scale conclusion of Theorem 19 there fails, even qualitatively and even for spirals of infinite swept area.
* Along a sequence of scales tending to zero, **every normalized pole position** can be approximated. This works for each fixed rectangle type, with the type realized exactly.

We first prove the positive assertion. The argument uses the moving intervals and last crossing method of [Jandhyala, Lemma 15.1](https://hexagonmath.org/pdf/2612.02851v1#page=24). That result gives existence of prescribed rectangle types by working near four equal squared radii. We need a comparison on four possibly far apart intervals of prescribed ratios. The key step below recovers linearity of the limiting map from those comparisons.

## 1. Statement

Fix $`0\lt\theta\lt\pi`$ and let the four numbers $`\xi_j`$ be $`1,e^{i\theta},-1,-e^{i\theta}`$ in that cyclic order. A rectangle in the statement has vertices

```math
 z_j=w(\sigma+\xi_j),\qquad w\in\mathbb C\setminus\{0\}.
```

Its half-diagonal is $`|w|`$. In the coordinates of the rectangle the pole zero is at $`-\sigma`$. In particular $`\theta=\pi/2`$ gives squares with the normalization of Paloviita's Theorem 19.

Suppose $`g(t)`$ is continuous, positive and strictly decreasing to zero on a half-line, with

```math
 g(t+1)/g(t)\longrightarrow1 . \tag{1}
```

Let $`Z(t)`$ be a continuous path with $`|Z(t)|^2/g(t)\to1`$ and continuous argument $`\phi(t)`$ on a tail. Suppose that for each fixed $`K\gt1`$ there is $`C_K`$ such that for all sufficiently late $`u\le v`$,

```math
 g(u)\le K g(v)
 \quad\Longrightarrow\quad
 |\phi(v)-\phi(u)-(v-u)|\le C_K . \tag{2}
```

**Theorem.** For any $`\sigma_0\in\mathbb C`$ there are rectangles of this type on the path, with all four parameters tending to infinity and $`\sigma\to\sigma_0`$.

In particular this holds for $`Z(t)=\sqrt{g(t)}e^{it}`$ with $`g`$ of class $`C^1`$, $`g'\lt0`$, $`g\to0`$ and $`g'/g\to0`$. Indeed integration of the logarithmic derivative gives (1). A continuous perturbation of size $`o(\sqrt{g(t)})`$ is also allowed, since it changes the argument by $`o(1)`$ for a suitable lift.

## 2. Recovering the rectangle from three radii

It suffices to prove the theorem for $`\sigma_0`$ with $`|\sigma_0|\ne1`$ and all four $`|\sigma_0+\xi_j|`$ distinct. Such points are dense, since the forbidden set is a circle and finitely many lines. Then take a diagonal sequence for an arbitrary target.

Name the vertices $`A,B,C,D`$ in cyclic order starting with the one with largest modulus at $`\sigma_0`$. The smallest is $`C`$, by the identity

```math
 |A|^2+|C|^2=|B|^2+|D|^2.
```

Use subscripts $`A,B,C,D`$ on $`\xi`$ for the corresponding fixed labels. Normalize the squared radii of the target by dividing by the largest, obtaining

```math
 (1,b,c,d),\qquad 0\lt c\lt\min(b,d)\le\max(b,d)\lt1,\qquad 1+c=b+d .
```

In a neighborhood of this tuple of ratios, the squared radii determine a nearby $`\sigma`$ and the three arguments relative to $`A`$, provided the sum condition holds. Indeed the map

```math
 \sigma\longmapsto
 \left(\frac{|\sigma+\xi_B|^2}{|\sigma+\xi_A|^2},
       \frac{|\sigma+\xi_D|^2}{|\sigma+\xi_A|^2}\right)
```

has invertible derivative at $`\sigma_0`$. Taking logarithms, the rows of the derivative are twice the differences of the vectors $`(\sigma+\xi_j)/|\sigma+\xi_j|^2`$ from the first one. Inversion sends the three points to noncollinear points since their circumcircle does not pass through zero. Use the local inverse and fix bounded continuous real arguments $`\beta_j`$ of $`(\sigma+\xi_j)/(\sigma+\xi_A)`$ for $`j=B,C,D`$. The squared radius of $`C`$ is then fixed by the sum condition.

Assume for a contradiction that no rectangle with $`\sigma`$ in a given neighborhood of $`\sigma_0`$ occurs on some tail. Shrink the ratio neighborhood so that the inverse takes values in that neighborhood of $`\sigma_0`$. We will work inside a smaller open neighborhood $`V`$ of $`(b,c,d)`$ whose closure is compact in the ratio neighborhood and has all entries positive.

## 3. A comparison of two parameter windows

Use the linear function

```math
 \Delta(x)=x_A+x_C-x_B-x_D.
```

Here and below the ratios of a positive tuple $`x`$ mean $`(x_B,x_C,x_D)/x_A`$. Take offsets $`d_A=0,d_B,d_C,d_D`$, held fixed as a base time $`t`$ moves along a compact interval. We may consider a sequence of such choices and intervals with all $`t+d_j`$ tending uniformly to infinity. Suppose the ratios of the tuple $`x_j=g(t+d_j)`$ stay in $`V`$ throughout each interval.

**Comparison.** The quantities $`\Delta(x)/x_A`$ at the two ends cannot have opposite signs bounded away from zero along this sequence.

To prove this, allow independent corrections $`y_j\in[-M,M]`$ for $`j=B,C,D`$, with $`y_A=0`$, using times $`t_j=t+d_j+y_j`$. Here $`M`$ is a sufficiently large fixed number. By monotonicity and (1) all bounded time shifts change $`g`$ by relative $`o(1)`$ uniformly on the tail. Thus the actual squared radii $`X_j=|Z(t_j)|^2`$ differ by relative $`o(1)`$ from $`x_j`$. Their ratios stay in the chart of Section 2. Choose integers $`k_j`$ nearest to $`d_j/(2\pi)`$. The three continuous functions

```math
 \phi(t_j)-\phi(t_A)-2\pi k_j-\beta_j
```

differ from $`y_j`$ by uniformly bounded amounts, by (2), with $`\beta_j`$ evaluated at the actual ratios. The bound can be fixed before choosing $`M`$ since a common bound for the ratios of the shifted $`g`$ values can be chosen from the compact closure of $`V`$ and enlarged by a factor of two. Therefore each function has strictly opposite signs on its two $`y_j`$ faces. Under the forbidden sign change the fourth function $`\Delta(X)`$ has strictly opposite signs on the two time faces. Poincaré–Miranda gives a common zero, hence the excluded rectangle by Section 2. This proves the comparison.

## 4. What a missing shape implies about changes in radius

Choose $`q\in(0,1)`$ close enough to one that multiplying each coordinate of the tuple $`(1,b,c,d)`$ independently by any factor in $`[q,1]`$ keeps the ratios in $`V`$. This is also true of tuples with ratios in a fixed smaller open neighborhood $`V_0`$ of $`(b,c,d)`$.

Let $`P_n\to\infty`$ be positive. For all large $`n`$ take $`T_n`$ to be the last time when

```math
 g(T_n+P_n)=qg(T_n).
```

For fixed starting time the ratio is below $`q`$ for large $`n`$. For fixed $`P_n`$ the ratio tends to one by (1), so the last time exists and $`T_n\to\infty`$. We have

```math
 qg(t)\le g(t+u)\le g(t)
 \qquad(t\ge T_n,\quad 0\le u\le P_n). \tag{3}
```

For any $`t_n\ge T_n`$ and $`0\le u_n\le P_n`$, write $`r_n=g(t_n)`$ and define increasing maps on $`[0,1]`$ by

```math
 U_n(x)=\frac{g(g^{-1}(r_n x)+u_n)}{r_n}\quad(x\gt0),\qquad U_n(0)=0.
```

We claim that every subsequence has a further subsequence converging uniformly to $`U(x)=a x`$ for some $`q\le a\le1`$.

By (3) the maps lie between $`qx`$ and $`x`$. By monotone selection pass to a subsequence converging pointwise everywhere to a nondecreasing map $`U`$. One can first select at rational arguments and the endpoints, and then at the countably many possible jumps of the limit.

Take a fixed tuple $`x`$ with $`0\lt x_j\le1`$ and ratios in $`V_0`$. Use starting times $`g^{-1}(r_n x_j)`$ and shift them simultaneously by amounts from zero to $`u_n`$. By (3) all intermediate ratios stay in $`V`$. The comparison of Section 3 gives

```math
 \Delta(x)\,\Delta(U(x_A),U(x_B),U(x_C),U(x_D))\ge0 . \tag{4}
```

Indeed a strictly negative product would give two opposite signs bounded away from zero after normalizing at the two ends.

Here is how (4) gives linearity even if the intervals of the four coordinates are disjoint. Fix $`x_A=x\in(0,1]`$. Choose $`x_B,x_C,x_D`$ close to $`bx,cx,dx`$, all continuity points of $`U`$ in $`(0,1)`$, such that $`\Delta=0`$. This can be done since the excluded values remove at most countably many lines from the two-dimensional open set of choices on this plane. Perturbing $`x_B`$ to either side in (4) gives equality of the transformed sums. For $`y`$ near $`x`$ replace $`x_A`$ by $`y`$ and $`x_B`$ by $`x_B+(y-x)\pm |y-x|`$. The two signs in (4) now squeeze $`U(y)`$ to $`U(x)`$ as $`y\to x`$. Thus $`U`$ is continuous, also at zero by its bound, and it preserves every equality of the two sums for ratios in $`V_0`$.

For $`0\lt x\lt1`$ apply this equality to the two tuples

```math
 (y,bx,cx,y+cx-bx),\qquad
 (y+h,bx+h,cx,y+cx-bx).
```

For all $`y`$ sufficiently near $`x`$ and $`h`$ sufficiently small it yields

```math
 U(y+h)-U(y)=U(bx+h)-U(bx).
```

In particular adjacent increments of equal length agree locally. By the midpoint identity and continuity, $`U`$ is locally affine and hence affine throughout $`(0,1)`$. Since $`U(0)=0`$, the claim follows. Convergence to the continuous limit is uniform by monotonicity.

## 5. Varying the drop over a fixed time

Under the same absence assumption, for each fixed $`s\ge0`$ we have

```math
 \frac{g(t+sP_n)}{g(t)}
   =\left(\frac{g(t+P_n)}{g(t)}\right)^s+o(1)
 \quad\text{uniformly for }t\ge T_n. \tag{5}
```

First take $`s=k/m`$ for integers $`k\ge0,m\ge1`$. If uniformity fails choose times $`t_n`$ witnessing failure along a subsequence. Apply Section 4 with $`u_n=P_n/m`$. Iterating the same map $`U_n`$ at $`1`$ exactly gives the ratios after successive shifts by $`P_n/m`$. Uniform convergence on a further subsequence gives limits $`a^k`$ and $`a^m`$ after $`k`$ and $`m`$ shifts respectively, contradicting failure. For real $`s`$ use monotonicity and rational bounds on both sides, since the bases on the right stay in $`[q,1]`$.

Put

```math
 \rho_n(t)=\frac{\log(g(t+P_n)/g(t))}{\log q}.
```

This is continuous, equals one at $`T_n`$ and tends to zero as $`t\to\infty`$ for fixed $`n`$. Fix a small $`\epsilon\in(0,1)`$ and use the interval from $`T_n`$ to the first time $`\rho_n`$ reaches $`(1-\epsilon)/(1+\epsilon)`$. Use the offsets

```math
 d_j=(1+\epsilon)P_n\frac{\log x_j}{\log q},\qquad
 (x_A,x_B,x_C,x_D)=(1,b,c,d).
```

By (5), the normalized tuple of $`g(t+d_j)`$ throughout this interval is

```math
 (1,b^p,c^p,d^p)+o(1),\qquad
 p=(1+\epsilon)\rho_n(t)\in[1-\epsilon,1+\epsilon].
```

For sufficiently small fixed $`\epsilon`$ the ratios stay in $`V`$ for large $`n`$. At the endpoints $`p=1+\epsilon`$ and $`p=1-\epsilon`$ respectively. Since $`1+c=b+d`$ and the outer pair is strictly more spread out, $`1+c^p-b^p-d^p`$ is positive at the first endpoint by strict convexity and negative at the second by strict concavity. This contradicts Section 3 and proves the theorem.

## 6. Why one cannot choose every scale

Here we return to squares. By the [classification of logarithmic spirals](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/resonance.md), we can choose arbitrarily small positive pitches $`\kappa`$ for which the logarithmic spiral $`\exp((-\kappa+i)t)`$ has no square.

Construct a continuous positive function $`p(t)`$ tending to zero by alternating constant intervals with linear transitions of length one. Start with $`g(0)=1`$ and solve $`g'=-2p g`$. At the start of the $`n`$-th constant interval let the value of $`g`$ be $`a_n`$, choosing the next nonresonant pitch $`\kappa_n`$ so small that

```math
 \kappa_n\lt \min(1/n,a_n/10).
```

To make this choice before the preceding transition, one may first use the lower bound $`a_n\ge e^{-2}`$ times the value at the end of the preceding constant interval, since all pitches are below one. Keep $`p=\kappa_n`$ for a length $`n/(2\kappa_n)`$. Throughout this interval the path is part of a direct similarity of a square-free logarithmic spiral. The squared radius ranges from $`a_n`$ down to $`a_n e^{-n}`$. Moreover

```math
 \int_{\text{interval }n}g=\frac{a_n(1-e^{-n})}{2\kappa_n}\gt1 .
```

Thus $`g`$ is of class $`C^1`$, $`g'\lt0`$, $`g\to0`$, $`g'/g\to0`$ and $`\int^\infty g=\infty`$.

Fix any target $`\sigma_0`$ with $`|\sigma_0|\ne1`$ and a small neighborhood on which all $`|\sigma+\xi_j|^2`$ are bounded above and away from zero. For $`|w|^2`$ within a factor of two of $`a_n e^{-n/2}`$, every such square has all four squared radii strictly between $`a_n e^{-n}`$ and $`a_n`$ for large $`n`$. Hence it cannot lie on the path. This rules out even approximation with arbitrary vanishing errors at every sufficiently small scale.

The sequence assertion and the obstruction at prescribed scales concern spirals. They leave the [square peg problem for arbitrary Jordan curves](https://github.com/1337isnot1337/solved-conjectures/issues/3045) open. This is a written proof candidate without formal verification.
