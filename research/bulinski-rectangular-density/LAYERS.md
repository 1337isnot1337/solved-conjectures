# Density ranges for Bulinski’s geometric mean

Write $`d_R`$ for the minimum density on anchored subrectangles of a finite box in $`\mathbb N^2`$, or the lower rectangular density on the whole quadrant. Here $`\mathbb N`$ starts at zero. Use $`d_T`$ for the corresponding tableau density, which also tests finite unions of anchored rectangles. In the infinite case the number of rectangles in a sequence is bounded and every side tends to infinity. See the [definitions and density comparison](PROOF.md).

Take integers $`0\lt r\lt k`$ and put $`q=r/k`$. Assume $`0\in B`$ in the finite problem and just $`B\ne\varnothing`$ in the infinite one. Write

```math
 \alpha=d_R(A),\quad \beta=d_R(kB),\quad \delta=d_R(A+rB),
 \quad s=d_T(A),\quad t=d_T(A+rB),\quad
 \eta=\alpha^{1-q}\beta^q.
```

[Bulinski, Questions 1.6 and 7.1–7.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=28) asks whether $`\delta\ge\eta`$. We obtain this bound in the following ranges.

**Theorem.** Each of the following conditions suffices.

1. $`\alpha\ge17/25`$, in both the finite and infinite problems.
2. In a finite box with two rows, $`(\beta/\alpha)^{1-q}\le2`$ for $`\alpha\gt0`$. In particular for $`r=1,k=2`$, it suffices that $`\beta\le4\alpha`$. For three rows, $`(\beta/\alpha)^{1-q}\le6/5`$ suffices. Rows can also be replaced by columns.
3. In either problem, for $`0\lt\alpha\lt\beta`$, it suffices that

```math
 \frac{s}{\alpha}+\frac{t}{\beta}\ge1.
```

In condition 3 one can replace $`t`$ by $`H^{-1}(\eta)`$, where
$`H(u)=1-(1-u)u^{u/(1-u)}`$ on $`(0,1)`$ with $`H(0)=0`$ and $`H(1)=1`$. Also $`s`$ can be replaced by $`H^{-1}(\alpha)`$. This gives a test using only the input densities. The constants here need not be optimal.

A [fixed-box estimate](AREA.md) lowers the cutoff in part 1 to $`5/8`$. The [row argument](ROWS.md) treats other cases, in particular every two-row box covered by $`kB`$. The general questions remain open here.

## 1. An inequality for the points added

We start in any abelian group. Let $`P,F,Z`$ be finite sets with $`0\in F`$, and write $`S_i=P+iF`$ for $`0\le i\le k`$, including $`S_0=P`$. Suppose $`Z`$ is disjoint from $`S_r`$. For $`x\gt0`$ put

```math
 M(x)=\min_{L\subseteq P}
 \left\{x|P\setminus L|+|(L+kF)\cap Z|\right\},\qquad
 f(x)=\frac{x^q-1}{x-x^q},\quad f(1)=\frac{r}{k-r}.
```

We claim

```math
 |S_r\setminus P|\ \ge\ f(x)M(x).                       \qquad (1)
```

In fact on the left one need only count points occurring on some path from $`P`$ to $`Z`$ in $`k`$ steps from $`F`$.

Use the addition graph with layers $`S_0,\ldots,S_k`$ and retain only paths ending in $`Z`$. Each layer is a separate copy. The graph is commutative in Plünnecke’s sense. For an edge of increment $`b`$, every continuation by $`c`$ can be matched to a first step $`c`$ by interchanging the two increments, with different continuations giving different first steps. Interchanging an incoming step with $`b`$ gives the reverse matching. All these paths still have the same two ends.

Give layer $`i`$ weight $`C^{k-i}`$ per vertex for $`C=x^{1/k}`$. By [Petridis, Lemma 3.3, p. 6](https://arxiv.org/pdf/1101.2532v3#page=6), after multiplying his weights by $`C^k`$, a minimum weight set meeting every path can be taken in the two end layers. Its weight is $`M(x)`$. Indeed, leaving $`L`$ of the starting points uncut requires cutting all their reachable ends and these suffice. Starts on no path may be left uncut for free. If there are no paths the claim is immediate.

To construct other separating sets, give a point $`y`$ on a path the label
$`j(y)=\min\{j:y\in S_j\}`$. The label starts at zero, can increase by at most one per step, and ends above $`r`$. For each residue $`a`$ modulo $`r`$ take the following set of vertices. In layers $`i\equiv a\pmod r`$ use just the vertices whose labels $`j`$ satisfy

```math
 1\le j\le r,\qquad j\le i\le j+k-r-1.                 \qquad (2)
```

This set meets every path. Look at the first positive label along the chosen residue class of times in $`1,\ldots,k-1`$. Such a label exists because the last such time is at most $`r`$ steps from the end. The first positive label there is at most $`r`$ since either the time is at most $`r`$ or the preceding time in the class has label zero. The bounds on $`i`$ follow from reaching $`j`$ from zero and then at least $`r+1`$ from $`j`$.

Put $`m=k-r`$, $`h=r/\gcd(m,r)`$. Average these separating sets with probabilities

```math
 p_{\ell m\bmod r}\ \propto\ C^{(\ell-1)m},
 \qquad 1\le\ell\le h,
```

using zero on the remaining residues and extending $`p`$ periodically. For each $`1\le j\le r`$, one point of label $`j`$ costs at most

```math
 K_j=\sum_{i=j}^{j+m-1} C^{k-i}p_i
```

in the average. These costs are equal. For $`1\le j\lt r`$ we have $`p_{j+m}=C^m p_j`$, including when both sides vanish, since the sole wrap in the list of weights is from residue zero. Thus the terms removed and added in passing from $`K_j`$ to $`K_{j+1}`$ cancel. To evaluate the common cost $`K`$, sum with weights $`C^j`$ to obtain

```math
 K\sum_{j=1}^r C^j
 =\sum_{b=0}^{m-1} C^{k-b}\sum_{j=1}^r p_{j+b}
 =\sum_{b=0}^{m-1} C^{k-b}.
```

Consequently $`K=(C^k-C^r)/(C^r-1)=1/f(x)`$ with the continuous value $`m/r`$ at $`C=1`$. The average cost is at least $`M(x)`$ and charges only points in $`S_r\setminus P`$. This proves (1).

For $`k=2,r=1`$ there is just one intermediate layer. All its vertices on the retained paths are new, since otherwise one more step would put the endpoint in $`S_1`$. The residue weights implement this observation for general $`r,k`$, including when $`r`$ does not divide $`k`$.

## 2. Endpoint cuts in a rectangle

Assume $`0\lt\alpha\lt\beta`$ and $`\delta\lt\beta`$. We claim that

```math
 z=\frac{\beta-t}{s},\qquad
 \boxed{\ \delta-\alpha\ \ge\ (\beta-\delta)f(z)\ }.     \qquad (3)
```

Here $`s\gt0`$ by the [density comparison](PROOF.md) and $`t\le\delta`$. Equivalently
$`\delta\ge\alpha+(\beta-\alpha)\phi(z)`$ where $`\phi(z)=(z^q-1)/(z-1)`$, with $`\phi(1)=q`$. This strictly improves Theorem 1 of [the first proof](PROOF.md) in this range. That bound has $`\beta/s`$ in place of $`z`$, while $`t\ge s\gt0`$ by a translate and $`\phi`$ is strictly decreasing.

In the finite case take an anchored rectangle $`Q`$ of volume $`V`$ attaining $`\delta`$. Use $`P=A\cap Q`$, $`F=B\cap Q`$, $`S_i=P+iF`$ and $`Z=Q\setminus S_r`$. Nonnegativity keeps all paths from $`P`$ to $`Z`$ inside $`Q`$. For a cut leaving $`L\subseteq P`$ define

```math
 U=(L+\mathbb N^2)\cap Q,\qquad D=Q\setminus U.
```

The lower set $`D`$ gives $`|P\setminus L|\ge s|D|`$. Translates of $`kB`$ from $`L`$ cover at least $`\beta |U|`$ points of $`U`$. To see this, partition $`U`$ into vertical strips starting at its minimal points in order of increasing first coordinate, each extending up to the top and right to the next strip or the edge. Each is a rectangle anchored at a point of $`L`$.

To count reachable ends in $`Z`$ we remove at most $`|S_r\cap U|\le\delta V-t|D|`$ points. Hence

```math
 z|P\setminus L|+|(L+kF)\cap Z|
 \ge (\beta-\delta)V+(zs+t-\beta)|D|=(\beta-\delta)V.
```

Apply (1) to points on paths. At most $`(\delta-\alpha)V`$ new points in $`Q`$ are available, giving (3).

For the infinite case take $`Q=[0,n)\times[0,u)`$ with both sides tending to infinity and density $`\delta+o(1)`$ for $`A+rB`$. Write $`V=nu`$. The estimates on $`D`$ and $`U`$ just used hold up to $`o(V)`$ uniformly in $`L`$ by [Section 3 of the first proof](PROOF.md#3-geometric-bounds-for-the-cuts), applied to both $`A`$ and $`A+rB`$ on $`D`$ and to the translates of $`kB`$ on $`U`$. Specifically one rounds the boundary down on a fixed number of column blocks for the lower set, and uses one starting point of least height per nonempty block for the upper set. The lost proportions tend to zero as the number of blocks increases after taking the limit in the side lengths.

Choose $`b\in B`$ and use $`F=(B\cap Q)-b`$ for large $`Q`$. Take $`P=A\cap Q`$, $`S_i=P+iF`$, $`Z=Q\setminus S_r`$ as before. Inside $`Q`$, $`S_r`$ and the translate by $`-rb`$ of $`(A+rB)\cap Q`$ agree except within fixed-width boundary strips. For the cut estimate start with all of $`(L+kB)\cap Q`$ and translate by $`-kb`$. These translated ends belong to $`L+kF`$ and lie in $`U-kb`$. Discard those outside $`Q`$, at a cost of $`O_{k,b}(n+u+1)`$, and subtract at most $`|S_r\cap(U-kb)|`$ others. This last count differs from the count of $`A+rB`$ in $`U`$ by $`O_{k,b}(n+u+1)`$ since each row and column of $`U`$ is an interval or empty. All vertices on the retained paths stay within fixed distance of $`Q`$, because each increment is at least $`-b`$ coordinatewise and both ends are in $`Q`$. Thus only $`o(V)`$ additional points can contribute on the left of (1). Dividing by $`V`$ and taking limits gives (3).

## 3. When this gives the geometric mean

The case $`\alpha=0`$ is immediate, and $`\beta\le\alpha`$ follows by a single translate. For $`0\lt\alpha\lt\beta`$ suppose $`\delta\lt\eta`$. Define $`w=\beta/\alpha`$. Then

```math
 (\beta-\eta)f(w)=\eta-\alpha.
```

The function $`f=\phi/(1-\phi)`$ is positive and decreasing by strict concavity of $`z^q`$. Also $`zf(z)=f(1/z)`$ is increasing. If $`s/\alpha+t/\beta\ge1`$, then $`z\le w`$, and (3) contradicts $`\delta\lt\eta`$.

More generally let $`g`$ be a nondecreasing convex function on $`[\alpha,\beta]`$ with $`g(v)\le v`$ and $`g(\delta)\le t`$. Write $`z_v=(\beta-g(v))/s`$ for $`v\lt\beta`$. Then

```math
 \delta-\alpha
 \ge(\beta-\delta)f(z_\delta)
 \ge(\beta-\eta)f(z_\eta).
```

Indeed $`z_\delta\ge z_\eta`$ and convexity with $`g(\beta)\le\beta`$ gives
$`(\beta-\delta)/z_\delta\ge(\beta-\eta)/z_\eta`$. Use the monotonicity of $`zf(z)`$. This proves the criterion with $`g(\eta)`$ in place of $`t`$.

The [sharp comparison](PROOF.md#1-comparing-rectangles-and-tableaux) allows $`g=H^{-1}`$. It is convex since
$`H'(v)=v^{v/(1-v)}(-\log v)/(1-v)`$ is a product of two positive decreasing functions on $`(0,1)`$. For example, differentiating the first factor uses $`\log v+1-v\le0`$, and the second uses $`\log(1/v)\le1/v-1`$.

For the uniform cutoff it even suffices that $`s\ge\alpha/(1+\alpha)`$ since $`t\ge s`$ and $`\beta\le1`$. Now $`H^{-1}(v)/v`$ is nondecreasing by convexity, while $`1/(1+v)`$ decreases. At $`v=17/25`$ we have $`H(17/42)\lt17/25`$, equivalent to the integer comparison
$`17^{17}625^{25}\gt42^{17}336^{25}`$. This proves part 1.

Finally suppose the box has $`b`$ rows and let $`J_b=\sum_{i=1}^b 1/i`$. In a tableau of row lengths $`x_1\ge\cdots\ge x_b`$, the largest rectangle has area $`M=\max_i i x_i`$ and the tableau has area at most $`J_b M`$. Consequently $`s\ge\alpha/J_b`$ and $`t\ge\delta/J_b`$. Apply the criterion with $`g(v)=v/J_b`$. It suffices that $`1+\eta/\beta\ge J_b`$. For two and three rows this gives exactly part 2.

[Checks and sources](REVIEW.md) · [Exact tests](check_layers.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)
