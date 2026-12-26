# A periodic tiling of six-dimensional space with star number at most 123

OpenAI Codex and Cinna Davis · 26 December 2026

The star number $`S`$ of a covering is the supremum, over its members $`C`$, of the number $`s(C)`$ of members meeting $`C`$. This counts $`C`$ itself. Even one common point counts, and different members may meet $`C`$ at different points.

Erdős and Rogers conjectured that every covering of $`\mathbb R^d`$ by closed sets of uniformly bounded diameter has $`S\ge 2^{d+1}-1`$, the value for Lebesgue's brick construction. See P. Erdős and C. A. Rogers, *The star number of coverings of space with convex bodies*, Acta Arithmetica 9 (1964), 41–45, <https://doi.org/10.4064/aa-9-1-41-45>. The conjecture opens p. 41, <https://users.renyi.hu/~p_erdos/1964-31.pdf#page=1>. The count on p. 42 includes the body itself, <https://users.renyi.hu/~p_erdos/1964-31.pdf#page=2>.

**Theorem.** For every integer $`d\ge6`$ there is a locally finite periodic tiling of $`\mathbb R^d`$ by full-dimensional closed convex polytopes of uniformly bounded diameter with

```math
S\le 124\cdot 2^{d-6}-1\lt 2^{d+1}-1.
```

In dimension six the bound is $`123`$, four below the conjectured $`127`$. We impose no symmetry condition on the tiles. Each site consists of two three-dimensional blocks. A small perturbation of squared distance forces opposite changes of height when two cells meet and their sites differ in both blocks.

## Two copies of A15

Let $`A=E\cup O`$ be the A15 structure. Its residues modulo $`4\mathbb Z^3`$ are

```math
\begin{aligned}
E&:\quad (0,0,0),\ (2,2,2),
\\ O&:\quad (s,2,0),\ (0,s,2),\ (2,0,s),\qquad s=\pm1.
\end{aligned}
```

These coordinates are from N. J. A. Sloane and V. A. Vaishampayan, *A Zador-Like Formula for Quantizers Based on Periodic Tilings*, §3, p. 5, <https://arxiv.org/pdf/math/0207146#page=5>.

The cubes $`u+[-1,1]^3`$ for $`u\in A`$ cover space. Two different residues differ by $`2`$ modulo $`4`$ in some coordinate, and distinct sites of the same residue differ by at least $`4`$ in some coordinate. Thus the cube interiors are disjoint. On the period torus the eight closed cubes have total volume $`8\cdot 2^3=4^3`$, leaving no room for a nonempty open complement. In particular, every point has squared distance at most $`3`$ from $`A`$.

On $`E`$ add $`20`$ to the linear height in the first block and $`8`$ in the second. Set

```math
\begin{aligned}
t&=(8,2,1),\qquad \epsilon=10^{-6},
\\ h_1(u)&=t\cdot u+20\mathbf{1}_E(u),
\\ h_2(v)&=t\cdot v+8\mathbf{1}_E(v).
\end{aligned}
```

At $`z=(x,y)\in\mathbb R^3\times\mathbb R^3`$ give the site $`p=(u,v)\in A\times A`$ the cost

```math
F_p(z)=D_p(z)+\epsilon\big(h_1(u)-t\cdot x\big)\big(h_2(v)-t\cdot y\big),
\qquad D_p(z)=\|x-u\|^2+\|y-v\|^2.
```

The cell of $`p`$ contains exactly the points where $`p`$ minimizes the cost. At a tie the point belongs to **every** minimizing cell. Translation of both $`p`$ and $`z`$ by any vector in $`4\mathbb Z^6`$ preserves the cost.

Write $`D=D_p(z)`$. Since $`\|t\|^2=69`$, applying $`2|ab|\le a^2+b^2`$ to the two factors and $`(a+b)^2\le2a^2+2b^2`$ to each gives

```math
|F_p(z)-D|\le\epsilon(69D+20^2+8^2)=\epsilon(69D+464).
```

Thus costs tend to infinity with $`D`$ and a minimum exists since bounded sets contain only finitely many sites. Some pair has $`D\le6`$, so every minimizer has $`D\lt7`$ by

```math
7-\epsilon(69\cdot7+464)\gt6+\epsilon(69\cdot6+464).
```

Every compact set therefore meets only finitely many cells. Each cell lies inside the box $`p+[-3,3]^6`$. Within this box we need only compare costs with those of the finitely many sites that minimize somewhere in it. All cost differences are affine in $`z`$, since the quadratic terms cancel. Hence each cell is a closed convex polytope of diameter at most $`2\sqrt7`$.

At $`z=p`$, the cost of $`p`$ is at most $`20\cdot8\epsilon=160\epsilon`$. Every other site has squared distance at least $`4`$, hence cost at least $`4-\epsilon(69\cdot4+464)\gt160\epsilon`$. Strict minimality at $`p`$ persists in a neighborhood by the finite comparison. Distinct cells have disjoint interiors since their cost difference is a nonzero affine function.

## What a common point implies

Suppose $`(u,v)`$ and $`(u',v')`$ both minimize at $`(x,y)`$. Compare their total cost with that of $`(u,v')`$ and $`(u',v)`$. The squared distances and all terms involving $`x,y`$ cancel. Dividing by $`\epsilon`$ gives

```math
\big(h_1(u')-h_1(u)\big)\big(h_2(v')-h_2(v)\big)\le0.
```

This comparison applies to every pair among any number of minimizers, even if the crossed pairs also minimize.

When both heights change, only the diagonal joining the low–high and high–low pairs is possible. This is the diagonal rule for the staircase triangulation of a product of two segments with the second order reversed. See C. W. Lee and F. Santos, *Subdivisions and triangulations of polytopes*, p. 437, <https://www.csun.edu/~ctoth/Handbook/chap16.pdf#page=23>.

For every minimizing pair the squared distance in each block differs from the minimum in that block by less than $`1/100`$. Indeed, replace $`u`$ by a nearest site to $`x`$. This can only decrease $`D`$, so the perturbation can increase by at most $`2\epsilon(69\cdot7+464)\lt1/100`$. Minimality bounds the decrease in squared distance by the same amount. The argument also applies to $`v`$ and to the primed sites.

Thus $`\|x-u\|^2,\|x-u'\|^2\lt3.01`$, giving $`\|u-u'\|^2\lt4\cdot3.01\lt13`$. If the squared length were $`12`$, the absolute coordinates would all be $`2`$. Adding $`(2,2,2)`$ modulo $`4`$ exchanges the two $`E`$ residues and takes every $`O`$ residue outside $`A`$, so both endpoints must be in $`E`$. Their midpoint $`m`$ has three odd coordinates. Keeping the first and changing the second and third by one each to residues $`2`$ and $`0`$ gives a site in $`O`$ at distance $`\sqrt2`$ from $`m`$. On the other hand,

```math
\tfrac12\big(\|x-u\|^2+\|x-u'\|^2\big)=3+\|x-m\|^2\lt3.01.
```

Hence $`\|x-m\|\lt1/10`$. The site in $`O`$ has squared distance less than $`(\sqrt2+1/10)^2\lt5/2`$ from $`x`$, while at least one endpoint has squared distance at least $`3`$. This contradicts the block estimate. By integrality $`\|u-u'\|^2\lt12`$. The same proof gives $`\|v-v'\|^2\lt12`$.

## Counting the possible steps

Count all nonzero steps $`w`$ in $`A`$ of squared length below $`12`$ from a fixed site. From type $`i`$, write $`(a_i,b_i)`$ for the numbers of steps that raise and lower $`h_1`$, respectively, and $`(c_i,d_i)`$ for the corresponding counts for $`h_2`$. All free signs below are independent.

**From $`E`$.** No step goes to $`E`$. The steps to $`O`$ are the cyclic permutations of $`(\pm1,\pm2,0)`$ from residue $`(0,0,0)`$, or of $`(\pm1,0,\pm2)`$ from $`(2,2,2)`$. In the second block the height change is $`8w_1+2w_2+w_3-8`$. Both steps with $`w_1=2`$ go up. Of the two with $`w_1=1`$, one goes up and one goes down. All remaining steps go down. Thus $`(c_E,d_E)=(3,9)`$.

**From $`O`$.** For residue $`(s,2,0)`$ the lists are

```math
\begin{aligned}
O\to O&:\quad (\pm2,0,0),\quad(s,\pm2,\pm1),\quad(-s,\pm1,\pm2),
\\ O\to E&:\quad (-s,\pm2,0),\quad(s,0,\pm2).
\end{aligned}
```

For the other residues rotate these lists cyclically, keeping $`t`$ fixed. The lists for both starting types follow by taking shortest representatives of the coordinate differences modulo $`4`$, allowing both signs for $`2`$. Replacing an absolute $`1`$ by $`3`$ adds $`8`$ to a squared length already at least $`5`$. No other longer representative can fit either.

The two axial steps split one each. On the eight remaining steps to $`O`$, the first coordinate determines the sign of $`t\cdot w`$, since $`8\gt 2\cdot2+2`$. Four have each sign, whether the first coordinates are fixed at $`s,-s`$ in the two groups or vary freely.

In the second block the steps to $`E`$ change the height by $`t\cdot w+8`$. If the first coordinates are fixed at $`\pm1`$ in the two groups, the two steps with $`+1`$ go up and the two with $`-1`$ split one each. After either nontrivial rotation the two steps with first coordinate zero go up and the two with first coordinate $`\pm2`$ split one each. Thus $`(c_O,d_O)=(8,6)`$.

In the first block every step between different types has absolute coordinates $`2,1,0`$ in some order. Hence $`|t\cdot w|\le2\cdot8+2=18\lt20`$. All twelve steps from $`E`$ go down, and the four steps from $`O`$ to $`E`$ go up. The ten steps from $`O`$ to $`O`$ split five each way as above. Thus $`(a_E,b_E)=(0,12)`$ and $`(a_O,b_O)=(9,5)`$.

No nonzero step in these lists preserves height. For a cell of type $`i`$ in the first block and $`j`$ in the second, count itself, steps in just one block, and steps in both blocks with opposite height changes. The comparison gives

```math
s(C)\le 1+(a_i+b_i)+(c_j+d_j)+a_i d_j+b_i c_j.
```

Substitution gives

```math
\begin{aligned}
EE&:\quad 1+24+0\cdot9+12\cdot3=61,
\\ EO&:\quad 1+26+0\cdot6+12\cdot8=123,
\\ OE&:\quad 1+26+9\cdot9+5\cdot3=123,
\\ OO&:\quad 1+28+9\cdot6+5\cdot8=123.
\end{aligned}
```

This proves the six-dimensional bound.

## Staggered columns

For the general comparison by exchanging blocks and the following construction with prisms, see *Periodic tilings below the conjectured Erdős–Rogers star number*, Sections 2 and 8, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-rogers-star-number/PROOF.md>.

Given such a tiling with diameter bound $`B`$, multiply its full-rank period lattice by an integer large enough that every nonzero vector of the resulting lattice $`\Gamma`$ has length greater than $`B`$. Distinct tiles in one $`\Gamma`$-orbit are disjoint, since an intersection would express the translation vector as a difference of two points of one tile. There are finitely many orbits by local finiteness on a compact fundamental region.

Assign each orbit a distinct phase in $`[0,1)`$. Write $`f(C)`$ for the phase of $`C`$ and form the prisms

```math
C\times[j+f(C),j+1+f(C)],\qquad j\in\mathbb Z.
```

These full-dimensional closed convex polytopes tile the space of one higher dimension with disjoint interiors, periods $`\Gamma\times\mathbb Z`$ and diameter at most $`\sqrt{B^2+1}`$. Projecting a compact set onto the base and the height axis proves local finiteness.

A prism starting at height $`q`$ meets itself and its two endpoint neighbors in its column. In every other column whose base meets $`C`$, even at one point, the starting heights that give contact are exactly those in $`[q-1,q+1]`$. The phases differ modulo one, so neither endpoint is a starting height and precisely two heights qualify. Thus the count is $`3+2(s(C)-1)`$. Each added dimension doubles $`S+1`$, giving

```math
S+1\le (123+1)2^{d-6}\lt128\cdot2^{d-6}=2^{d+1}.
```
