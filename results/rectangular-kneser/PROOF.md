# A two-dimensional obstruction to Kneser’s inverse theorem

[Open Math’s 27 November Lean source](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/lean/OpenMath/Ackelsberg260412864Ques164.lean#L621-L643) already refutes [Question 16.4 of Ackelsberg and Richter, pp. 112–113](https://arxiv.org/pdf/2604.12864v1#page=112), which allows finitely many exceptions. Here the obstruction occupies positive proportions of large squares, well inside the quadrant. It survives the removal of any set of upper rectangular density zero.

For a set $`E\subseteq\mathbb N^2`$ put

```math
d_{u,v}(E)=\frac{|E\cap([u]\times[v])|}{uv},
\qquad
\underline d(E)=\lim_{L\to\infty}\inf_{u,v\ge L} d_{u,v}(E),
```

where $`[u]=\{1,\ldots,u\}`$. Write $`\overline d`$ for the corresponding upper density. The sides need not have comparable lengths. The sumset consists of all pairwise vector sums.

## Theorem

There is a set $`A\subseteq\mathbb N^2`$ such that

```math
2\underline d(A)\ \ge\ 1-\frac{64}{65536},
\qquad
\underline d(A+A)\ \le\ 1-\frac{127}{65536},
\qquad
\overline d(A+A)=1.
```

Moreover, $`A`$ contains arbitrarily large squares of consecutive lattice points. Hence even for identical summands the strict density deficit need not imply either the proposed periodic description or the subgroup density formula.

## Construction

Start with all points having even first coordinate. For $`j\ge1`$ take

```math
N_1=1024,\qquad N_{j+1}=N_j^2.
```

At scale $`N=N_j`$ put $`w=N/128`$. Make two changes inside $`[N]^2`$.

* Empty the diagonal strip
  $`D_j=\{(x,y)\in[N]^2:x,y\ge N/4,\ N-w\lt x+y\le N\}`$.
* Fill the upper triangle $`F_j=\{(x,y)\in[N]^2:x+y>N\}`$.

These regions are pairwise disjoint across all scales. Indeed, all earlier edits have coordinate sum at most $`2N_{j-1}\lt N-w`$. This defines $`A`$. The triangle contains the whole square $`(N/2,N]^2`$.

Why this shape? An anchored rectangle whose top right corner just reaches the strip loses a small triangle. If it reaches much farther, the filled triangle compensates for the loss. For sums the entire long strip matters, since a sum with odd first coordinate must use a point from a filled triangle.

## 1. The cost in any anchored rectangle

Fix $`R=[u]\times[v]`$. For a given scale clip its sides to $`U=\min(u,N)`$, $`V=\min(v,N)`$ and set $`s=U+V-N`$. Write

```math
T(t)=\frac{t_+(t_++1)}2,\qquad t_+=\max(t,0).
```

The count of $`F_j\cap R`$ is exactly $`T(s)`$. In coordinates $`U-x,V-y`$ we count nonnegative integer pairs with sum less than $`s`$, and $`s\le\min(U,V)`$. The same count with threshold $`s+w`$ is an upper bound for the number above the lower edge of the strip. Consequently

```math
|D_j\cap R|-|F_j\cap R|\le T(s+w)-2T(s)\le w^2.
```

For $`s\lt0`$ the last bound is immediate. For $`s\ge0`$ the middle expression equals $`w^2-(s-w)(s-w+1)/2`$, at most $`w^2`$ since $`s-w`$ is an integer.

In each horizontal row, each of these regions cuts out an interval, possibly empty. Its count of first coordinates of either parity differs from half its size by at most $`1/2`$. We remove the even first coordinates in the strip and add the odd ones in the triangle. Thus the net loss is at most

```math
\frac{w^2}{2}+N.
```

We need only sum over scales at which $`R`$ meets the strip. Let $`J`$ be the largest such index, ignoring the sum if there is none. Then $`u,v\ge N_J/4`$, and $`J\to\infty`$ as both sides tend to infinity. Since $`\sum_{j\lt J}N_j^2=o(N_J^2)`$, the loss divided by $`uv`$ is at most

```math
\frac{N_J^2/(2\cdot128^2)+o(N_J^2)}{N_J^2/16}
=\frac{8}{128^2}+o(1).
```

The initial even columns have density tending to $`1/2`$. This proves the lower bound on $`2\underline d(A)`$ for arbitrary rectangles.

## 2. The missing sums

At scale $`N=N_j`$ with $`j\ge2`$ put $`M=N_{j-1}`$. Consider every point $`z=(x,y)`$ satisfying

```math
x\ \text{odd},\qquad x,y\ge N/4+M,\qquad N-w+2M\lt x+y\le N.
```

None of these points belongs to $`A+A`$. Otherwise one summand has odd first coordinate. It lies in some filled triangle, and its coordinate sum is less than $`N`$. It must therefore come from a strictly earlier scale. Both its coordinates are at most $`M`$. Subtracting it from $`z`$ leaves both coordinates at least $`N/4`$ and the coordinate sum in $`(N-w,N]`$. That would put the other summand in the empty strip $`D_j`$.

On the line $`x+y=N-r`$, for $`0\le r\lt w-2M`$, there are $`N/2-2M-r+1`$ possible first coordinates before the parity condition. Half of these, up to an error of at most one, are odd. Writing $`\varepsilon=1/128`$ and using $`M=o(N)`$, the number of excluded points divided by $`N^2`$ tends to

```math
\int_0^\varepsilon \frac12\left(\frac12-t\right)\,dt
=\frac{\varepsilon-\varepsilon^2}{4}
=\frac{127}{65536}.
```

Along these squares the sumset misses a larger proportion than the loss in twice the lower density of $`A`$. In particular the strict gap is at least $`63/65536`$.

## 3. Between scales and the two proposed conclusions

Choose fixed points of $`A`$ with opposite first-coordinate parities, for example $`(2,1)`$ and $`(1023,1024)`$. Set $`L=N_{j+1}/8`$. For any $`z\in[N_j+1025,L]^2\cap\mathbb Z^2`$, subtract the fixed point of matching first-coordinate parity. The difference is positive in both coordinates and has even first coordinate. It lies beyond every edited square through stage $`j`$ and below every later strip. It therefore belongs to $`A`$. As $`N_j/L\to0`$, this proves $`d_{L,L}(A+A)\to1`$.

Let $`K`$ be any subgroup of finite index $`q`$ in $`\mathbb Z^2`$, and put $`H=K\cap\mathbb N^2`$. Since $`q\mathbb Z^2\subseteq K`$, each coset is periodic in both coordinates with period $`q`$. A fixed translate of $`H`$ agrees inside the quadrant with a coset except in strips of bounded width along the axes. Thus every finite union of such translates has a rectangular density. The unequal square limits above rule out agreement with $`A+A`$ even after edits of upper rectangular density zero.

Also $`A`$ meets every coset of $`K`$, since it contains arbitrarily large filled squares. Choose a representative in $`A`$ for each coset. Every point with both coordinates sufficiently large is a representative plus an element of $`H`$. Hence $`d(A+H)=1`$ and $`d(H)=1/q`$. The proposed density formula would give $`2-1/q\ge1`$, contrary to the upper bound on the lower density of the sumset.

The construction works in every dimension $`d\ge2`$ by taking the product with $`\mathbb N^{d-2}`$. In the sumset the extra coordinates range from 2 onwards, a change of density zero for boxes with all side lengths tending to infinity.
