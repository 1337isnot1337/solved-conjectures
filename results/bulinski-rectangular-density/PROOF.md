# Strict growth for rectangular density

## Problem and results

[Kamil Bulinski, Question 1.6, p. 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=5) asks about the Plünnecke inequality for lower rectangular density. We use $`\mathbb N=\{0,1,\ldots\}`$. Write $`Q(n,m)=[0,n)\times[0,m)`$ on the lattice, with both side lengths positive. The lower rectangular density $`d_R`$ is the liminf of the fraction occupied in these rectangles as **both** lengths tend to infinity independently. The lower tableau density $`d_T`$ takes the infimum of the analogous liminfs over sequences of unions of a fixed finite number of these rectangles, each with both side lengths tending to infinity. In the finite version, inside a fixed $`Q(N+1,M+1)`$, take minima over nonempty anchored subrectangles and their nonempty unions, respectively. Such a union is exactly a finite lower set for the coordinatewise order.

Let $`0\lt r\lt k`$ be integers, $`q=r/k`$, $`A,B\subseteq\mathbb N^2`$ and $`0\in B`$. Write $`jB`$ for the sum of $`j`$ copies, with repetition. Put

```math
 \alpha=d_R(A),\qquad s=d_T(A),\qquad \beta=d_R(kB).
```

Bulinski asks whether $`d_R(A+rB)\ge\alpha^{1-q}\beta^q`$. His Theorem 1.10 proves the bound $`s^{1-q}\beta^q`$ in the infinite case. The gap matters since even the leading example on p. 7 has $`s=1/3`$ and $`\alpha=1/2`$. The finite question is [Question 7.2, p. 28](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=28), with Question 7.3 asking about two rows.

**Theorem 1 (growth).** For both versions, if $`0\lt\alpha\lt\beta`$, then

```math
 \boxed{\displaystyle
 d_R(A+rB)\ \ge
 \alpha+\frac{\beta-\alpha}{\beta-s}
       \big(s^{1-q}\beta^q-s\big)\ \gt\ \alpha .}
```

In fact the infinite result holds for nonempty $`B`$ without requiring $`0\in B`$, as in Question 7.1. When $`\beta\le\alpha`$ the original bound follows from a single translate in the infinite case and from $`0\in B`$ in the finite case.

**Theorem 2 (sharp comparison).** In both versions,

```math
 \alpha\le H(s),\qquad
 H(t)=1-(1-t)t^{t/(1-t)}\quad(0\lt t\lt1),
 \qquad H(0)=0,\quad H(1)=1.
```

This is sharp. For each $`0\lt a\lt1`$, the infimum of $`d_T(A)`$ subject to $`d_R(A)\ge a`$ is $`H^{-1}(a)`$, allowing all finite boxes in the finite version. Thus Theorem 1 gives a bound in terms of the two rectangular densities alone.

The right side of Theorem 1 is the value at $`\alpha`$ of the chord from $`s`$ to $`\beta`$ of $`t\mapsto t^{1-q}\beta^q`$. It increases with $`s`$ by concavity, so $`s`$ may be replaced by $`H^{-1}(\alpha)`$. It exceeds $`s^{1-q}\beta^q`$ if $`s\lt\alpha`$. Strict concavity leaves a gap to the proposed geometric mean in that case. Sharpness in Theorem 2 concerns the change of density, with no sumset involved.

## 1. Comparing rectangles and tableaux

We prove Theorem 2 first. Begin with a finite box. Replace each lattice point by its half-open unit square. Regard $`A`$ as filled everywhere in the positive quadrant outside the box. The fraction of holes in **every** real anchored rectangle is then at most $`1-\alpha`$. For integer endpoints, clip to the original box. For real endpoints use bilinear interpolation of both the hole area and the rectangle area between consecutive integer endpoints in both coordinates.

Let $`D`$ be any nonempty finite tableau inside the box, now a union of unit squares. Denote its height at $`x`$ by $`Y(x)`$ and row length at $`y`$ by $`X(y)`$. Write $`t=|A\cap D|/|D|`$ using area. Fix $`c\ge1`$. Test the rectangles

```math
 [0,x)\times[0,Y(x/c)),\qquad x\gt0,
```

with weight $`dx/x`$. Their integrated area is $`c|D|`$. A hole $`(u,v)\in D`$, away from boundaries of measure zero, is counted for $`u\lt x\lt cX(v)`$. Tonelli's theorem therefore gives

```math
 (1-\alpha)c|D|
 \ \ge\int_{D\setminus A}\log\frac{cX(v)}{u}\,du\,dv .
```

For a fixed fraction $`z`$ occupied in a row of length $`X`$, the integral over holes is smallest when the holes are rightmost, since the integrand decreases. This gives the row bound

```math
 \int_{zX}^{X}\log\frac{cX}{u}\,du
 = X\big[(1-z)(1+\log c)+z\log z\big].
```

The bracket is convex in $`z`$, with $`0\log0=0`$. Average with row weights $`X(v)/|D|`$ to get

```math
 (1-\alpha)c\ge(1-t)(1+\log c)+t\log t .
```

For $`0\lt t\lt1`$ take $`c=t^{-t/(1-t)}`$. This yields $`\alpha\le H(t)`$. The endpoints follow directly. The function $`H`$ is continuous and strictly increasing, since the logarithmic derivative of $`1-H(t)`$ is $`\log(t)/(1-t)^2`$. Minimize over $`D`$.

For the infinite version fix $`a\lt\alpha`$ positive. Every rectangle with both sides at least some $`L`$ has fraction at least $`a`$. Fill the strips where either coordinate is below $`L`$. Now all rectangles satisfy this bound. Apply the finite result in boxes containing successive tableaux. For any fixed number of constituent rectangles whose side lengths tend to infinity, the filled strips have vanishing relative area in their union. Indeed the total strip area is bounded by the sum of the losses over those rectangles and the union is at least as large as each one. This gives $`s\ge H^{-1}(a)`$. Let $`a`$ tend to $`\alpha`$.

### Why the constant cannot be improved

Fix $`0\lt t\lt1`$. In the real quadrant leave holes exactly where $`t\lt xy\le1`$. For a rectangle of area $`w`$, the fraction with $`xy\le z`$ is one for $`w\le z`$ and otherwise $`(z/w)(1+\log(w/z))`$, by integrating vertical lengths. Thus the hole fraction is zero up to $`w=t`$, is increasing from there to $`w=1`$, and for $`w\ge1`$ equals

```math
 \frac{(1-t)(1+\log w)+t\log t}{w}.
```

Differentiation gives its maximum $`1-H(t)`$ at $`w=t^{-t/(1-t)}`$. Every rectangle has occupied fraction at least $`H(t)`$. But on the lower set $`D_L=\{(x,y)\in[0,L)^2:xy\le1\}`$, where $`L\gt1`$, the occupied fraction is

```math
 \frac{t(1+\log(L^2/t))}{1+\log(L^2)}\longrightarrow t .
```

For fixed $`L`$, subdivide the square into a fine grid of equal squares. Mark every cell meeting the occupied region and form a discrete tableau from the cells contained in $`D_L`$. The marked set has rectangular density at least $`H(t)`$ on the grid. The fraction marked on the tableau converges to the displayed ratio, since the two hyperbola boundaries have area zero. The origin cell is marked. This proves finite sharpness. Applying [Bulinski, Definition 1.14 and Proposition 1.15, pp. 8–9](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=8) to each square pattern preserves both finite minima as the two lower densities of an infinite set. This proves the asserted infimum in the infinite case too.

## 2. A truncated sumset estimate from all cuts

Let $`P,F,E`$ be finite sets in an abelian group, and let $`X\subseteq P`$. Use $`0F=\{0\}`$ and write

```math
 N_j(X)=(X+jF)\setminus (E+(j-1)F),\qquad
 m(u)=\min_{X\subseteq P}\big(|N_k(X)|+u|P\setminus X|\big)
 \quad (u\gt0).
```

We claim that

```math
 |N_r(P)|\ge q(1-q)\int_0^\infty m(u)u^{q-2}\,du.                 \qquad (1)
```

Here is a derivation from the truncated Plünnecke theorem in [Bulinski, Theorem 2.1, p. 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=10). Start with $`Y_0=\varnothing`$. At step $`i`$ choose a nonempty $`X_i\subseteq P\setminus Y_{i-1}`$ minimizing

```math
 \lambda_i=
 \frac{|N_k(X_i)\setminus N_k(Y_{i-1})|}{|X_i|},
 \qquad Y_i=Y_{i-1}\cup X_i .
```

Continue until $`P`$ is exhausted. The ratios are nondecreasing. If the next one were smaller, their weighted average, obtained by choosing both sets at the earlier step, would improve that minimum. Apply the cited theorem with initial set $`P\setminus Y_{i-1}`$, summand $`F`$, and excluded set $`E\cup(Y_{i-1}+F)`$. At every layer $`j`$ this excludes exactly the old exclusions and $`Y_{i-1}+jF`$. The minimum ratio at layer $`k`$ is $`\lambda_i`$, so

```math
 |N_r(Y_i)\setminus N_r(Y_{i-1})|
 \ge \lambda_i^q |X_i|.
```

For each $`u`$, testing $`m(u)`$ at the prefix cut just after the entries with $`\lambda_i\le u`$ gives

```math
 m(u)\le\sum_i |X_i|\min(u,\lambda_i).
```

Integrate this inequality, use $`q(1-q)\int_0^\infty\min(u,z)u^{q-2}\,du=z^q`$ for $`z\ge0`$ by splitting at $`z`$, and sum the layer bounds. This proves (1), including the empty case.

## 3. Geometric bounds for the cuts

Fix a test rectangle $`Q=Q(n,m)`$, write $`V=nm`$, and take $`P=A\cap Q`$. For $`X\subseteq P`$ put

```math
 U=(X+\mathbb N^2)\cap Q,\qquad D=Q\setminus U,\qquad
 v=|U|/V,\qquad y=|P\setminus X|/V.
```

In the finite problem $`Q`$ is an arbitrary anchored subrectangle of the given box. Take $`F=B\cap Q`$ and $`E=(P+kF)\setminus Q`$. Since $`0\in F`$ and $`F`$ is nonnegative, $`N_j(X)=(X+jB)\cap Q`$ for $`1\le j\le k`$. We have

```math
 \frac{|P|}{V}\ge\alpha,\qquad
 y\ge s(1-v),\qquad
 \frac{|N_k(X)|}{V}\ge\max\{\alpha-y,\ \beta v\}.                \qquad (2)
```

Indeed, $`D`$ is a lower set and $`P\cap D`$ is disjoint from $`X`$. Also $`N_k(X)`$ contains $`X`$. For the last inequality list the minimal points of $`U`$ in increasing first coordinate. They lie in $`X`$ and their second coordinates strictly decrease. Partition $`U`$ into vertical strips from each such point to the next first coordinate, or to the right edge, and up to the top. Each strip is a rectangle anchored at the corresponding point of $`X`$. Translating $`kB`$ by that point covers at least a $`\beta`$ fraction of the strip.

For the infinite problem we prove (2) with errors tending to zero uniformly in $`X`$ as $`\min(n,m)\to\infty`$. First consider the unshifted sumsets $`(X+kB)\cap Q`$. Fix a positive integer $`J`$ and divide the columns into $`J`$ consecutive intervals of widths at most $`\lceil n/J\rceil`$, taking $`n\ge J`$.

- The column heights of $`D`$ are nonincreasing. Round each block down to its smallest height. This loses at most $`m\lceil n/J\rceil`$ points by telescoping. The result is the union of at most $`J`$ anchored rectangles. For every $`\varepsilon\gt0`$ all unions of at most $`J`$ such rectangles with every side at least some $`L=L(J,\varepsilon)`$ have occupied fraction at least $`s-\varepsilon`$. Otherwise a violating sequence, after fixing the number of rectangles, would contradict the definition of $`s`$. Discard rectangles having a shorter side at a cost at most $`JL(n+m)`$.
- In each column block meeting $`X`$ select one point of $`X`$ of smallest second coordinate. The upper set generated by these points agrees in height with $`U`$ at every block's rightmost column. It therefore misses at most $`m\lceil n/J\rceil`$ points in total, again by telescoping the variation of the heights. Partition the smaller upper set into at most $`J`$ strips as in the finite proof. After increasing $`L`$ if necessary, every strip with both sides at least $`L`$ has fraction at least $`\beta-\varepsilon`$ covered by the corresponding translate of $`kB`$. The other strips cost at most $`JL(n+m)`$.

For each fixed $`J,\varepsilon`$ the relative losses have limsup at most $`1/J`$ in each approximation. Then take $`J`$ arbitrarily large and $`\varepsilon`$ arbitrarily small. This gives the required estimates for $`D`$ and for coverage of $`U`$.

When $`0\in B`$, the finite choices of $`F,E`$ now give (2) up to vanishing errors. To include the version without the origin, fix $`b\in B`$ and let

```math
 F=(B\cap Q)-b,\qquad E=\{z\in P+kF:z_1\ge n\ \text{or}\ z_2\ge m\}.
```

For large boxes $`0\in F`$. At any layer from one through $`k`$, all points surviving outside $`Q`$ have a negative coordinate $`i`$ bounded below by $`-kb_i`$. Indeed $`X+jF\subseteq P+kF`$ and $`E\subseteq E+(j-1)F`$, so neither upper edge can be crossed by a survivor. The number of points in the lower boundary strips is $`O_{k,b}(n+m+1)`$. All exclusions inside $`Q`$ lie in strips of width at most $`kb_i`$ along the upper sides, since a coordinate can decrease by at most that amount. Finally translating by $`jb`$ changes counts inside the rectangle by at most its symmetric difference with a fixed translate, also $`O_{k,b}(n+m+1)`$. Hence uniformly in $`X`$,

```math
 |N_j(X)|=|(X+jB)\cap Q|+O_{k,b}(n+m+1).
```

Here $`B\cap Q`$ suffices in the unshifted sum by nonnegativity. The translate $`X+kb`$ loses at most a boundary strip, giving the $`\alpha-y`$ estimate. This completes the infinite version of (2).

## 4. Computing the bound

Assume $`0\lt\alpha\lt\beta`$, so that $`0\lt s\le\alpha`$ by Theorem 2. Set

```math
 L=\beta/s,\qquad a=s\frac{\beta-\alpha}{\beta-s},\qquad
 g(u)=(\alpha-a)\min(u,1)+a\min(u,L).
```

We show $`m(u)/V\ge g(u)`$ in the finite case, and the same bound on the liminf in the infinite case. It suffices to use (2). For the infinite case one may fix $`u`$ and pass to a subsequence realizing the liminf on which the minimizing cuts have convergent $`y,v`$, so all errors disappear.

For $`0\lt u\le1`$ the bound follows from $`|N_k(X)|\ge|X|`$ up to the stated boundary errors. For $`u\ge1`$, the normalized cut is at least both

```math
 \alpha+(u-1)y\qquad\text{and}\qquad
 \beta+(u-L)y,
```

where the second bound uses $`v\ge1-y/s`$. For $`1\le u\le L`$ the maximum is minimized at the intersection $`y=a`$. For $`u\ge L`$ the second expression is at least $`\beta`$. These are precisely the pieces of $`g`$ since $`\alpha-a+aL=\beta`$.

Apply (1), dividing by $`V`$ and using Fatou's lemma for any sequence of growing rectangles in the infinite case. The result is

```math
 d_R(A+rB)\ge q(1-q)\int_0^\infty g(u)u^{q-2}\,du
 = \alpha-a+aL^q.
```

This is the claimed bound. In particular every positive rectangular density strictly below $`d_R(kB)`$ increases under addition of $`B`$.

[Source record, checks and scope](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)
