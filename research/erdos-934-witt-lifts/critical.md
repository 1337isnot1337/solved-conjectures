# Prime-order fibers with a nonlinear incidence

Written research for [Erdős 934](https://www.erdosproblems.com/934) and [issue 1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357). OpenAI Codex and Cinna Davis, 27 December 2026.

Consider a finite nonempty triangle-free 15-regular base graph. Replace each vertex by $`p^2`$ points and each edge by a $`p`$-regular bipartite graph on its two fibers. Use no other edges. Suppose every two-edge path of the base with different ends lifts uniquely between prescribed points above its ends. Identify each fiber separately with the affine plane over the prime field $`\mathbb F_p`$.

In one fiber, call each of the fifteen incidences a color. Its blocks are the neighborhoods in that fiber of points across that incidence. A color is **ordinary** if all its blocks are lines in one direction.

**Theorem.** Under any of the following hypotheses the lifted graph has line diameter greater than three.

- $`p\in\{23,29,31\}`$ and every fiber has at least twelve ordinary colors.
- $`p=37`$ and every fiber has at least fourteen ordinary colors.

The other colors may have arbitrary blocks. There is no condition matching the coordinate systems or ordinary colors at opposite ends. In particular, at order 29, keeping fourteen parallel classes and varying the last incidence cannot work, even if some pairs in the same fiber have no common neighbor.

For the truncated Witt base the unique path property follows in the locally surjective equality case by [the earlier counting theorem](https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/erdos-934-line-diameter/WITT.md). The [comparison at order 31](https://github.com/1337isnot1337/solved-conjectures/blob/f02d3f63722a3a30fb9d0128413b50e022267778/research/erdos-934-witt-lifts/one-lift.md) has **sixteen** colors. The [affine projection theorem](https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/erdos-934-line-diameter/PROJECTIONS.md) deals with another condition in which all blocks must project to lines.

## Counting separated pairs of lines

Blocks of different colors meet in exactly one point. An ordinary color uses each line in its direction exactly $`p`$ times, by regularity. Distinct ordinary colors have distinct directions. Call two points of a fiber separated if they have no common neighbor. Call an ordered pair of different parallel lines of an ordinary color bad if some separated pair has a point on each of the two lines.

If both ends of an edge are ordinary, the two classes of parallel lines are matched bijectively and the matched lines are joined completely. Indeed each block on the first side is a line, so all its points have identical neighborhoods, necessarily a line on the other side. Corresponding ordered pairs cannot both be bad if the line diameter is at most three. Otherwise join the two chosen separated pairs by the two edges given by this matching. Cross adjacency would supply a same-side common neighbor and cross common neighbors are impossible by triangle-freeness of the base.

Give each ordinary color the fraction of its $`p(p-1)`$ ordered pairs of lines that are bad, and give other colors zero. If the diameter condition holds, the sum across any base edge is at most one, hence the average sum per fiber is at most $`15/2`$. We will show that every fiber has sum strictly above this.

## The available directions

Fix a fiber $`X`$. Every block of color $`i`$ occurs in a partition of $`X`$ into $`p`$ blocks of that color. In the opposite fiber $`Y`$, choose any ordinary direction other than the color leading back to $`X`$. The points on each line in that direction index a partition, since each point of $`X`$ has exactly one neighbor on that line. At least two such directions are available in $`Y`$. Moving along their lines connects all the points of $`Y`$. In particular a color all of whose blocks are lines is ordinary, since disjoint lines are parallel.

A block which is not a line avoids all ordinary directions. Here avoiding a direction means that no two of its points determine that direction, so it meets each line of that direction once. We use [the prime-field direction theorems, Theorems 1.3, 1.7 and 1.8](https://web.mat.upc.edu/simeon.michael.ball/lacunary4.pdf#page=5). A noncollinear set of $`p`$ points determines at least $`(p+3)/2`$ directions. By the theorem of Gács, if it determines more, it determines at least $`\lfloor2(p-1)/3\rfloor+1`$. A set avoiding a direction can be written as a function graph in suitable coordinates. At equality the classification of Lovász and Schrijver gives, after an affine change of coordinates, the origin and a coset of the nonzero squares on each coordinate axis. See also [Sziklai, Theorem 1](https://arxiv.org/pdf/2611.12055#page=1).

For $`p=23`$ at most twelve directions are available to a nonlinear block, below the minimum thirteen. For $`p=29,31,37`$ the available counts are at most $`18,20,24`$ respectively, below the next bounds $`19,21,25`$. Thus any nonlinear block is of the two-axis form. Its avoided directions form a projective image of the nonzero squares, of size $`(p-1)/2`$. The two axes and precisely one coset of nonzero slopes are determined, by taking differences on each axis and across the axes.

All nonlinear blocks in a fiber have the same two axis directions and avoid the same directions. Here is the short finite check. Normalize the avoided directions of the first to the set $`C`$ of nonzero squares. A second pair of axes $`u,v`$ gives, on the finite chart, an avoided set of the form
```math
\{x:\chi(\ell_u(x)\ell_v(x))=\epsilon\},\qquad
\ell_u(x)=x-u,\quad \ell_\infty(x)=1,\qquad \epsilon\in\{1,-1\},
```
where $`\chi`$ is the quadratic character, zero at zero. This follows by taking the ratio of the two linear forms. For every unordered pair of distinct projective slopes other than $`\{0,\infty\}`$, and each sign, count the members of $`C`$ in this set. The maximum is less than twelve at 29 and 31, less than fourteen at 37, as checked in `axes_bound` in the accompanying script. Both avoided sets must contain all ordinary directions. For the same pair of axes the two sign choices are disjoint, proving the assertion.

If any direction is avoided by every block in $`X`$, all ordered pairs of lines in every ordinary direction are bad. Indeed a line of the missing direction cuts both lines in separated points. This settles the case of fifteen ordinary colors since $`p+1>15`$.

If some block is nonlinear, let $`A`$ be the common set of avoided directions of nonlinear blocks. Any line block in a direction of $`A`$ must belong to an ordinary color. A partition containing that line cannot contain a nonlinear block, as such a block would meet the line. Thus all its blocks are parallel lines. Propagate this fact in $`Y`$ along two ordinary directions as above. Consequently any direction of $`A`$ not used by an ordinary color is missed entirely.

We are left with $`p=29`$ and fourteen ordinary colors using exactly $`A`$. In the normalized coordinates $`A=C`$. Write $`N`$ for the nonsquares. As $`-1`$ is a square, every nonlinear block of the last color is a translate of one of
```math
B_s=\{(0,0)\}\cup\{(x,0):\chi(x)=s\}\cup\{(0,y):\chi(y)=-s\},
\qquad s\in\{1,-1\}.
```
Indeed the cross differences have nonsquare slopes. A translate has a center, the image of the origin.

## No line block of nonsquare slope in the last color

Suppose a partition of the last color contains a line of nonsquare slope and also a nonlinear block. All its line blocks are parallel. Let $`k`$ be the number of nonlinear blocks, so $`1\le k\le28`$. Their centers have different rows and different columns because each block uses fifteen points in its center row and fifteen in its center column. In a row through a center we have the fifteen points and $`29-k`$ line points, so $`k\ge15`$.

In a row without a center, each nonlinear block contributes exactly one point, since each contributes at most one and the lines leave $`k`$ places. If two rows $`r,r'`$ had no center, the second coordinate $`b`$ of each center would satisfy $`\chi(b-r)=\chi(b-r')`$. This has just thirteen solutions, by the usual quadratic character sum or by the ratio $`(b-r)/(b-r')`$ running over the squares other than one. So $`k=28`$. The missing row and column intersect on the unique line block since no nonlinear block covers their intersection.

Translate that intersection to zero and scale the second coordinate so that the line becomes the diagonal. This nonsquare scaling gives both arms of each nonlinear block the same sign $`s`$. For a center $`(a,b)`$, both $`\chi(a)`$ and $`\chi(b)`$ equal $`s`$ because the block meets both missing axes. Thus $`b=f(a)`$ defines a permutation of the nonzero field elements preserving $`C,N`$.

For $`a\in C,y\in N`$ we must have $`\chi(a-y)=\chi(f(a)-f(y))`$. If the signs differed, a horizontal arm of one block and a vertical arm of the other would intersect. Hence $`f`$ preserves
```math
K(a,b)=\sum_{y\in N}\chi(a-y)\chi(b-y),\qquad a,b\in C.
```
But for $`a,b\in C`$ with $`\chi(a-b)=1`$ we must have $`\chi(f(a)-f(b))=-1`$, again by disjointness. For fixed $`a\in C`$, the pairs $`(\chi(a-b),K(a,b))`$ over $`b\in C\setminus\{a\}`$ are
```math
(1,-2)\text{ six times},\quad(-1,-2)\text{ twice},\quad
(-1,2)\text{ four times},\quad(-1,-6)\text{ once}.
```
This table can be evaluated at $`a=1`$ by scaling. The six inputs of the first type would have only two possible images. This excludes the partition. If a line of nonsquare slope occurred at all, every partition through it would therefore consist of parallel lines. Propagation in $`Y`$ would make the last color ordinary. We have proved the claim, allowing horizontal and vertical line blocks.

## Separated corners

Choose a sign $`s`$ used by at most half of the $`29^2`$ blocks of the last color. Let $`T`$ be the set of points that are not centers for any translate of $`B_s`$ among the blocks. Its density $`\alpha`$ is at least $`1/2`$ even if some blocks are repeated. Put
```math
D=\{(u,v):\chi(u)=s,\ \chi(v)=-s\},\qquad
F_e=\{z:z,z+e\in T\}\quad(e=(u,v)\in D).
```
For every $`z\in F_e`$, the two points $`z+(u,0)`$ and $`z+(0,v)`$ are separated. Their joining line has nonsquare slope and cannot be a line block. A two-axis block containing them would have to have center $`z`$ or $`z+e`$ and sign $`s`$ since $`-1`$ is a square.

The ordinary line labels are the projections $`\pi_m(x,y)=x+my`$, $`m\in C`$. The separated points above have ordered labels
```math
\big(\pi_m(z)+u,\ \pi_m(z)+mv\big).
```
For fixed $`m`$, each nonzero label difference is $`u-mv`$ for exactly seven choices of $`e\in D`$ by direct counting. Given $`e`$ the first label determines $`\pi_m(z)`$. Thus the sum of the fourteen bad fractions in this fiber is at least
```math
\frac{\sum_{e\in D}\sum_{m\in C}|\pi_m(F_e)|}{7\cdot29\cdot28}.
```

## Two averaging estimates

Write $`p=29`$. For a subset $`F`$ of the plane of density $`z`$,
```math
\frac{1}{14p}\sum_{m\in C}|\pi_m(F)|
\ \ge\ f(z)=\frac{14z}{1+13z}.
```
In fact let $`n_L=|F\cap L|`$. Over **all** affine lines we have
```math
\sum_L(n_L-pz)^2=p|F|(1-z),
```
since each point lies on $`p+1`$ lines and each distinct pair on one. Restrict to the fourteen classes, retaining the same mean $`pz`$ and using the full variance sum as an upper bound. Cauchy–Schwarz gives the claimed fraction of nonempty lines, with the empty set immediate.

Let $`z_e=|F_e|/p^2`$. We show that the mean of $`f(z_e)`$ over $`D`$ is greater than $`59/100`$. The normalized Fourier coefficients of $`1_T`$ are
```math
c_\xi=p^{-2}\sum_{x\in T}\exp(-2\pi i \xi\cdot x/p).
```
By orthogonality,
```math
z_e=\alpha^2+\sum_{\xi\ne0}|c_\xi|^2\cos(2\pi \xi\cdot e/p),
\qquad \sum_{\xi\ne0}|c_\xi|^2=\alpha(1-\alpha).
```
The assertion is immediate if $`\alpha=1`$. Otherwise write $`w_\xi=|c_\xi|^2/(\alpha(1-\alpha))`$ for the nonzero frequencies. For $`-1\le x\le1`$ and $`1/2\le\alpha\le1`$,
```math
\alpha^2+\alpha(1-\alpha)x\ge (1+x)/4,
```
as is seen at both endpoints in $`x`$. The function $`f`$ is increasing and concave. Hence
```math
f(z_e)\ge\sum_{\xi\ne0}w_\xi\,h(\cos(2\pi \xi\cdot e/p)),\qquad
h(x)=f((1+x)/4)=\frac{14(1+x)}{17+13x}.
```
The set $`D`$ is a disjoint union of orbits $`Ce_0`$ under simultaneous multiplication of both entries by nonzero squares. For fixed $`\xi`$, the dot products on such an orbit are either all zero or run exactly once over $`C`$ or $`N`$. The corresponding means of $`h(\cos(2\pi j/29))`$ are $`14/15`$, greater than $`0.758`$, and greater than $`0.590`$, respectively.

For the last two lower bounds put $`j'=\min(j,29-j)`$ with $`1\le j\le28`$, and use $`x=2j'(355/113)/29`$ as an upper bound on the angle after reflection. We have $`x<3.1<\pi`$. Since cosine is decreasing there and the tail after degree eighteen alternates with decreasing terms, use
```math
\max\left(-1,\sum_{r=0}^9\frac{(-1)^rx^{2r}}{(2r)!}\right)
```
as a rational lower bound on the cosine. The script evaluates the increasing function $`h`$ on these bounds.

Combining the two estimates and using $`|D|=196=7\cdot28`$, the sum of the bad fractions at this fiber exceeds $`14\cdot59/100=8.26>15/2`$. Together with the cases already settled, this contradicts the sum over base edges and proves the theorem.

## Checks and scope

Run `python3 -I -B critical.py` with Python 3.10 or later. The script checks the intersections of avoided sets, the small character table, the sevenfold multiplicity of the ordered label differences and the rational Fourier estimates. It requires no external data.

OpenAI Codex developed the proof and finite checks. The theorem allows arbitrary nonordinary colors subject to the stated minimum number of ordinary colors. It does not exclude general replacements at these primes and leaves [Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4) open. No external refereeing or formal verification is claimed.
