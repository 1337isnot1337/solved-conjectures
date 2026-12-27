# Comparing two cuts for rectangular lower density

**Partial result for [Bulinski's Question 1.6](https://arxiv.org/pdf/1604.01462#page=4).** Let $`A,B\subseteq\mathbb N^2`$ with $`0\in B`$, where $`\mathbb N`$ includes zero. Let $`d`$ be the liminf of the occupied fraction of $`[0,n)\times[0,m)`$ as both lengths tend independently to infinity. Set

```math
0\lt r\lt k,\quad q=r/k,\quad a=1-q,\quad
\alpha=d(A),\qquad \beta=d(kB).
```

Here $`r,k`$ are integers and $`jB`$ is a sum of $`j`$ copies. We obtain

```math
d(A+rB)\ \ge\ \Gamma(1+q)
\left(1+
\frac{2(7/4)^a-(3/2)^a-2^a}{4(2+(3/2)^a)}
\right)\alpha^a\beta^q.                                      \tag{1}
```

The question asks for the factor one. The improvement over the [one-cut estimate](https://github.com/1337isnot1337/solved-conjectures/issues/1411#issuecomment-7717174117) is small and positive for every $`0\lt q\lt1`$ by strict concavity of $`x^a`$. The useful part of the argument is a constraint on any pair of cuts. A lower set that nearly maximizes area at a given starting mass must contain many rectangles of nearly that area. Two such rectangles can force more mass into their intersection than a second lower set can afford.

## 1. The constraint

Work on the unit square. Let $`\mu`$ have a nonnegative integrable density and satisfy $`\mu(R)\ge |R|`$ for every rectangle $`R`$ anchored at the origin. Bars denote area. For a lower set $`D`$ that is a union of cells of a finite rectangular grid write

```math
x=\min(1,\mu(D)),\qquad H(x)=x(1-\log x),\qquad e_D=H(x)-|D|,
```

with $`H(0)=0`$. Every point of $`D`$ has coordinate product at most $`x`$, since the rectangle up to the point lies in $`D`$ up to its boundary. The region of product at most $`x`$ has area $`H(x)`$, so $`e_D\ge0`$.

Take two such lower sets $`D,F`$ with clipped masses $`x\ge y`$, respectively. For $`0\lt x\lt1`$ and $`x^2\lt y\le x`$ we claim

```math
 2e_D+\frac{x}{y}e_F
 \ \ge\ \frac{x-y}{2}\log\frac{y}{x^2}.                     \tag{2}
```

Put $`b=\log(x/y)`$. For $`(x+y)/2\lt t\lt x`$ and $`0\le s\le\log(1/t)-b`$, take the two rectangles of area $`t`$ with upper right corners

```math
 (e^{-s},te^s),\qquad (e^{-s-b},te^{s+b}).
```

Their intersection has upper right corner $`(e^{-s-b},te^s)`$. If both original corners belong to $`D`$ and the intersection corner belongs to $`F`$, the sum of the two rectangle masses is at most $`x+y`$ by inclusion-exclusion. Each rectangle has mass at least $`t`$, a contradiction.

The first two corner maps from $`(s,t)`$ are injective with absolute Jacobian one and product at most $`x`$. The third is injective with absolute Jacobian $`e^{-b}=y/x`$ and product at most $`y`$. Thus the area in parameter space where one of the three tests fails is at most $`2e_D+(x/y)e_F`$. The whole parameter region has area at least $`(x-y)(\log(1/x)-b)/2`$, proving (2).

Write $`X=\sqrt x`$, $`Y=\sqrt y`$ and $`z_+=\max(z,0)`$. It follows that

```math
 2e_D+e_F\ \ge\ (Y-Y^2/X)(Y-X^2)_+.                          \tag{3}
```

Use zero on the right if $`X=0`$. Indeed, multiply (2) by $`y/x`$, use $`\log(Y/X^2)\ge1-X^2/Y`$ and $`1-y/x\ge1-Y/X`$. Outside the stated range of (2) the right hand side of (3) vanishes.

## 2. Combining prices

On the fixed grid put

```math
 M(u)=\min_D\{u\mu(D)+1-|D|\},\qquad
 g(u)=M(u)-(1-e^{-u}),\qquad u\gt0.
```

Use all lower sets made of grid cells, including the empty set. For a minimizing $`D`$ at price $`u`$,

```math
 g(u)\ \ge\ e_D+x\log(x/e^{-u})-x+e^{-u}
 \ \ge\ e_D+(X-e^{-u/2})^2.
```

The last step follows from $`\log z\ge1-1/z`$ at $`z=X/e^{-u/2}`$ and by continuity at zero.

Let $`F`$ minimize at $`3u/2`$. Adding the two optimality inequalities gives $`\mu(F)\le\mu(D)`$, so (3) applies. Put

```math
 T=e^{-u/2},\qquad S=e^{-3u/4},\qquad
 L=S(1-e^{-u/4}),\qquad h^2=2(X-T)^2+(Y-S)^2.
```

Both functions $`Y-Y^2/X`$ and $`Y-X^2`$ equal $`L`$ at $`(T,S)`$. On $`0\le Y\le X\le1`$ the absolute partial derivatives in $`X,Y`$ are bounded by $`2,1`$, respectively, away from the origin. Both extend continuously there. Each function is therefore at least $`L-\sqrt3\,h`$ by Cauchy–Schwarz along the segment from $`(T,S)`$. Since $`Y-Y^2/X\ge0`$, (3) yields

```math
 2g(u)+g(3u/2)\ \ge\ h^2+(L-\sqrt3\,h)_+^2
 \ \ge\ \tfrac14 e^{-3u/2}(1-e^{-u/4})^2.                    \tag{4}
```

The last inequality is the minimum over $`h\ge0`$.

## 3. From cuts to sums

Assume $`\alpha,\beta\gt0`$, as otherwise (1) is immediate. Let $`Q=[0,n)\times[0,m)`$ be a lattice box of volume $`V=nm`$. Write $`P=A\cap Q`$ and set

```math
 m_Q(u)=\min_{Z\subseteq P}
 \left\{\frac{|(Z+kB)\cap Q|}{\beta V}
       +u\frac{|P\setminus Z|}{\alpha V}\right\}.
```

The [integrated truncated Plünnecke estimate](https://github.com/1337isnot1337/solved-conjectures/blob/52e8a17595c1afc35c834da4381d1a0b20d197d9/research/bulinski-rectangular-density/PROOF.md#2-a-truncated-sumset-estimate-from-all-cuts), with price $`u\beta/\alpha`$, gives

```math
 \frac{|(A+rB)\cap Q|}{\alpha^a\beta^q V}
 \ \ge\ aq\int_0^\infty m_Q(u)u^{q-2}\,du.                  \tag{5}
```

For its truncation take increments $`B\cap Q`$ and exclude $`(P+k(B\cap Q))\setminus Q`$ at the first step. Since zero is available and increments are nonnegative, this gives exactly the intersections with $`Q`$ at every positive step through $`k`$.

Normalize the grid of $`Q`$ to the unit square. For the measure $`\mu`$ in Sections 1 and 2 use the indicator of $`P`$, divided by $`\alpha`$, with an addition of total mass $`o(1)`$ to ensure the rectangle condition. To see this, for each $`\varepsilon\gt0`$ fill the lattice strips where either coordinate is below a threshold $`N(\varepsilon)`$ so that every anchored rectangle has density at least $`\alpha-\varepsilon`$. Add the constant $`\varepsilon`$ before dividing by $`\alpha`$. Bilinear interpolation between grid vertices gives the required inequality for real rectangles. The excess is at most $`(\varepsilon+N(\varepsilon)(1/n+1/m))/\alpha`$. Choose $`\varepsilon`$ decreasing sufficiently slowly as both lengths grow.

For a cut $`Z`$ take $`D`$ to be the complement in $`Q`$ of the upper set generated by $`Z`$. The starts in $`D`$ are disjoint from $`Z`$. Also

```math
 \frac{|(Z+kB)\cap Q|}{\beta V}\ \ge\ 1-|D|-o(1)
```

uniformly in $`Z`$, by the [strip estimate](https://github.com/1337isnot1337/solved-conjectures/blob/52e8a17595c1afc35c834da4381d1a0b20d197d9/research/bulinski-rectangular-density/PROOF.md#3-geometric-bounds-for-the-cuts). In brief, divide the columns into $`J`$ consecutive blocks of nearly equal widths. In each nonempty block of starts in $`Z`$ keep one of minimum height. The resulting upper set misses at most $`m\lceil n/J\rceil`$ points of the original one by telescoping the change of column heights. Partition it into at most $`J`$ strips anchored at retained starts. On each strip with both lengths large a translate of $`kB`$ has density at least $`\beta-\varepsilon`$. For fixed $`J,\varepsilon`$ the other strips have negligible relative area. Then let $`J`$ grow and $`\varepsilon`$ decrease.

Consequently $`m_Q(u)\ge M(u)-o(1)`$ at each fixed price, using the same measure for both prices in (4). Combine (4) and (5) by integrating $`2m_Q(u)+m_Q(3u/2)`$ against $`aq\,u^{q-2}du`$. The resulting integral is $`2+(3/2)^a`$ times the integral in (5) including its prefactor. Fatou's lemma applies directly to the nonnegative combined integrands. Finally,

```math
 aq\int_0^\infty (1-e^{-cu})u^{q-2}\,du
 = c^a\Gamma(1+q)\qquad(c\gt0)
```

by integration by parts. Expand the square in (4) and use this identity at $`c=3/2,7/4,2`$. This proves (1).

The same argument works for a finite box with all three densities taken as minima over anchored subrectangles. In each test subrectangle the measure needs no addition, and partitioning the whole upper set into strips at all its minimal points gives the endpoint bound with zero error.

## 4. How much the integral alone can prove

Even keeping all the exact cuts in (5) cannot give the proposed constant one. Here $`B=\mathbb N^2`$, so the output has density one. The loss occurs entirely in passing to (5).

Choose an integer $`b\ge2`$. First take a square of side $`bL`$, partition each axis into $`b`$ intervals of length $`L`$, and let $`A`$ be the union of the $`b`$ diagonal blocks. Its minimum anchored density is $`1/b`$. Indeed, at block vertices of positive indices $`i,j`$ the occupied fraction is $`\min(i,j)/(ij)\ge1/b`$, and bilinear interpolation handles intermediate corners. Also $`\beta=1`$.

Index the diagonal blocks by $`i=1,\ldots,b`$. For each start in block $`i`$, translate it to the same local position in every block whose smaller index is $`i`$. These $`2(b-i)+1`$ images are reachable, with all images of all starts distinct. A cut thus costs at least

```math
 m_Q(u)\ \ge\ \frac1b\sum_{i=1}^b
 \min\left(u,\frac{2(b-i)+1}{b}\right).
```

Equality holds. Take $`Z`$ to be the union of the diagonal blocks for which the second entry is at most $`u`$. They form a final segment, so their upper set consists exactly of the blocks used by the corresponding translations. The right hand side of (5) therefore equals

```math
 C_b(q)=\frac1b\sum_{i=1}^b
 \left(\frac{2(b-i)+1}{b}\right)^q
 \ \longrightarrow\ \frac{2^q}{1+q}\lt1
 \quad\text{as }b\to\infty.                               \tag{6}
```

Here $`aq\int_0^\infty\min(u,z)u^{q-2}du=z^q`$, the sum is a midpoint rule, and strict Jensen gives the last inequality.

For a single infinite example at each $`b`$, partition $`\mathbb N`$ into consecutive intervals $`I_j`$ of lengths $`b\,2^{j^2}`$ for $`j=1,2,\ldots`$. Fill every $`I_i\times I_j`$ for $`i\ne j`$, and on each $`I_j\times I_j`$ use the preceding diagonal pattern. Each anchored rectangle has density at least $`1/b`$ by applying the finite argument to each intersected square. Along the squares ending at the right endpoint of $`I_j`$ the last diagonal square occupies proportion $`1-o(1)`$, so $`d(A)=1/b`$. In a cut on one of these test squares, restricting to the last diagonal square gives the finite lower bound times its relative area. Conversely, take the finite optimal $`Z`$ there and pay the start cost everywhere else. Thus at each fixed $`u`$ the exact cut converges to the displayed finite formula. The bound $`m_Q(u)\le\min(bu,1)`$ from the two extreme cuts gives dominated convergence in (5). Its integral tends to $`C_b(q)`$. This example concerns only the cut estimate. It gives no counterexample to Question 1.6.

[Source and scope](README.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)
