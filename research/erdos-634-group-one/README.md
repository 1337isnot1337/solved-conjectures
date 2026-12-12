# An obstruction with a backtracking interface for the W triangle

Research on [#1580](https://github.com/1337isnot1337/solved-conjectures/issues/1580), 11 December 2026. This is a **restricted nonexistence proof**. Both unrestricted questions remain open here. No independent review or formal verification has been performed.

[A second theorem](other-coordinate.md) allows reversals in the other coordinate. Thus a single separating arc would have to reverse in both coordinates. Its proof follows a forced row back through successive turns.

[The grid obstruction](grid.md) also permits reversals in both coordinates and arbitrary interface graphs. It rules out the grid of the six-piece construction even after refining it by a factor of $`f`$ in the $`v`$ coordinate.

## The question

Write $`e,f`$ for coprime integers with $`2\le e\le f-2`$, and put

```math
d=f-e,\qquad a=ef,\qquad b=f^2-e^2,\qquad c=f^2.
```

For a positive integer $`M`$, the target $`W_M`$ has sides $`Mf^3,Mfb,Me(b+c)`$. We want to tile it with triangles of sides $`a,b,c`$. Reflections and T-junctions are allowed.

[Bonfioli, Theorem W](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v3W2.tex#L90-L110) gives tilings for $`Me\ge f`$ and $`(M-1)d\ge f`$. [Conjecture W*](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v3W2.tex#L393-L402) asks for necessity. Taking the known $`Me\ge f`$ bound and the later [W-gap theorem](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v6_main.tex#L216-L224) as given, the only case to exclude is

```math
Me\ge f,\qquad (M-1)d\lt f\le Md. \tag{1}
```

These earlier results motivate the range. The proof below is self-contained. The [companion question T*](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v3C.tex#L491-L495) asks for equivalence with tiling the isosceles triangle of legs $`Mf^3`$ and base $`Me(3f^2-e^2)`$. We do not assume that such a tiling splits along a side of $`W_M`$.

## A class with arbitrarily many turns

Use the [coordinates of the six-piece construction](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v3W2.tex#L165-L217), written as complex numbers $`v+uz`$ where $`z=\exp(i\phi)`$ and $`\cos\phi=e/(2f)`$, $`0\lt\phi\lt\pi`$. Put

```math
H=Mfb,\qquad A=-Mec,\quad O=Hz,\quad B=Meb.
```

Indeed $`B-O=Hz^{-1}`$ and $`A-O=Mf^3 z^3`$, by $`z^2=(e/f)z-1`$. The three entries of each row below are the exponents of $`z`$ giving the unoriented directions of sides $`a,b,c`$ in that order.

| Wing | Type | a | b | c |
| --- | --- | ---: | ---: | ---: |
| Left | L | 0 | 1 | 3 |
| Left | K | 3 | 2 | 0 |
| Right | R | 2 | 1 | −1 |
| Right | G | −1 | 0 | 2 |

These are genuine orientations by $`a+bz+cz^3=0`$ and $`c+bz^2+az^3=0`$, and reflection sending exponent $`k`$ to $`2-k`$. All five directions are distinct, since $`\pi/3\lt\phi\lt\pi/2`$. Each row permits translations and half-turns.

**Theorem.** Under (1) there is no tiling with a simple polygonal arc from $`O`$ to a point $`Q`$ strictly between $`A`$ and $`B`$, otherwise interior to the triangle, with the following properties.

* Along the arc from $`O`$, the coordinate $`v`$ never decreases. The coordinate $`u`$ may reverse direction arbitrarily.
* The region on the $`A`$ side is tiled by L and K, and that on the $`B`$ side by R and G.

There are no prescribed subdivisions within the wings and no prescribed vertices, number of runs or matching of edges on the arc. For orientation, in the six-piece layout the two left pieces are 0 and 2 and the arc goes from $`O`$ to $`P_2`$ to $`Q`$. Our question is whether a more complicated interface could get past the threshold.

## Proof

The arithmetic we will use is

```math
M-2\lt Me/f\lt M-1,\qquad d(M-2)\lt e.
```

Indeed $`d`$ cannot divide $`f`$, and $`f\lt Md\lt f+d`$. In particular $`M\ge3`$.

### 1. Whole edges and signed lengths

Every straight run of the arc has a direction present in both wings. The possible directed unit vectors are

```math
\pm I=\mp z,\qquad J=1,\qquad V=-z^2=1-(e/f)z.
```

Call the union of tile sides the skeleton. There is a useful common lattice even when the interface doubles back. **Every tile vertex has integral $`v`$ and integral $`fu`$.** Indeed, up to signs, the pairs of components $`(\Delta v,f\Delta u)`$ in the direction table come from

```math
\begin{aligned}
s&\mapsto (s,0),\quad bz\mapsto(0,fb),\quad
s z^2\mapsto(-s,es),
\\ s z^{-1}&\mapsto (se/f,-fs),\qquad
s z^3\mapsto(-se/f,-sb/f).
\end{aligned}
```

The last two use only $`s=a,c`$, both multiples of $`f`$. On each maximal connected straight piece of skeleton each bank present is a partition into whole tile sides. All tile vertices on the piece are endpoints on at least one bank. Otherwise a tile would have to meet the interior of two opposite sides with no angular space left, or meet the outer edge through the interior of its covering tile. Thus the integrality of the differences propagates from one end of the piece to every vertex on it. The pieces form a connected graph since the triangles tile a triangle. Starting at O proves the claim.

Two more rules deal with T-junctions.

* In direction I, every side has length $`b`$. On a maximal connected straight piece of skeleton in this direction, the two banks are each partitioned into whole sides. They start at the same end, so their vertices coincide. A turn must be a vertex on at least one bank, hence on both. Thus each run in either I direction has length $`nb`$ for a positive integer $`n`$.
* At any fixed line in direction V the **sum** of lengths of V runs is a multiple of $`fb`$. At a fixed interior line in direction J the same holds for J runs.

For the second rule, sum the lengths of whole left-wing sides on one bank of the line and subtract the sum on the other bank. Almost everywhere the contributions cancel where both incident tiles are left-wing tiles. There is no outer boundary interval on this line. Precisely the interface intervals remain, all with the same sign by the prescribed directions of traversal. Repeating with right-wing sides gives the opposite signed sum. In direction V the left contributions have lengths $`b`$, the right contributions lengths $`a,c`$. In direction J the roles reverse. Hence the sum is divisible by $`b`$ and by $`f`$, which are coprime. This proof never splits a tile side into integer lengths at a T-junction.

Write $`fb t_X`$ for the total V length on a supporting line indexed by $`X`$ below, and $`fb s_j`$ for the total J length on the $`j`$-th supporting line of J runs. All these indices of length are positive integers. Both V and J increase $`v`$ by one and I leaves it fixed. Consequently

```math
v_Q=fbT,\qquad T=\sum_X t_X+\sum_j s_j,\qquad
T\le\lfloor Me/f\rfloor=M-2\lt e. \tag{2}
```

### 2. A balance in each residue class

Use an affine chart for the right wing,

```math
x=\frac{f(H-u)-ev}{b},\qquad y=\frac{e(H-u)-fv}{b},
\qquad v=ex-fy,\quad H-u=fx-ey.
```

Here $`O=(0,0)`$ and $`B=(Mb,0)`$. The positive axes are the physical vectors $`fz^{-1}`$ and $`fz^2`$. R and G become right triangles in the chart. R has horizontal and vertical legs of lengths $`f,e`$ and diagonal of slope $`e/f`$. G has legs $`e,f`$ and diagonal of slope $`f/e`$. The chart displacements are

```math
bI\mapsto(f,e),\qquad bJ\mapsto(-e,-f),\qquad
V\mapsto(0,-1/f).
```

Thus the V lines in (2) are $`x=X`$. The arc begins in direction I, since J and V leave the triangle across $`OB`$ at once and the opposite of I points above O. Following the arc, then $`QB`$, then $`BO`$, traverses the right wing clockwise in the chart.

Give each vertex the residue

```math
\rho=fu\bmod e\qquad\text{in }\mathbb Z/e\mathbb Z.
```

For the vertices on any fixed V line, $`fu=fH-bx-ev`$ has a single residue, by integrality of $`v`$. On any J line, $`u`$ is constant. Thus **all** the edges in either direction on a given line have the same endpoint residue, regardless of offsets on the two banks.

Orient the boundary of every right-wing tile clockwise in the chart. Separately for each residue, add the signed vertical displacements on vertical sides and on G diagonals with that residue. Each R contributes a multiple of $`e`$. Each G contributes zero since the vertical side and diagonal cancel in the same residue. The total in each residue belongs to $`e\mathbb Z`$.

Interior contributions cancel by line, even for G diagonals that only partly overlap. Each V line contributes $`-bt_X`$ and each interior J line contributes $`-f^2s_j`$, by the displayed displacements. The only other contributions come from $`QB`$, all at residue zero. As $`b\equiv f^2\pmod e`$ and $`\gcd(e,f)=1`$, in each nonzero residue the sum of the corresponding positive $`t_X,s_j`$ must be divisible by $`e`$. By (2) it vanishes.

**Every V or J run has residue zero at its endpoints.** Every I run after the first therefore has $`e\mid n`$. Indeed the endpoints are turns or lie on the base, and the change in $`fu`$ is $`\pm nfb`$, with $`fb`$ coprime to $`e`$.

### 3. The extreme vertical line

Take the largest $`x=X`$ of the right wing. It satisfies

```math
X\ge x_Q=Mf^2-efT\gt Mb,
```

since $`Me\gt fT`$. Consider the top $`P=(X,Y)`$ of **any** V run on this line. It can only be reached by travelling along positive I, since J and negative I both decrease $`x`$. There is at least one such V run. At the first point attaining the maximum the incoming ray is again positive I. Continuing along negative I would retrace the path, and continuing along J, even onto the base at $`Q`$, would leave the right-wing sector between two southwest diagonal rays, without an axis ray. Every tile angle in the chart uses at least one axis ray.

The incoming I run has at least $`e`$ sides. For any run after the first this follows from the residue balance. For the first it follows from $`nf=X\gt Mb`$ and $`Mb=Md(e+f)\ge f(e+f)`$.

Every vertical right-wing side at this maximum is exposed in its entirety. No positive length there can be part of $`OB`$ or $`QB`$, so the sides lie on V runs. Let $`m,h`$ count those of R and G respectively. By (2),

```math
em+fh=bt_X=(e+f)k,\qquad k=dt_X\le d(M-2)\lt e.
```

The only nonnegative solution is $`m=h=k`$. Indeed all solutions have $`m=k+f\ell,\ h=k-e\ell`$ with $`\ell`$ integral. Thus there are fewer than $`e`$ R sides on this line, and at least one G side.

### 4. Rows forced by the corner

Choose a V run on the extreme line containing a G side. At this point the option to turn through negative I matters. Other V runs could end after just a few R sides. On the chosen run, we will force $`e`$ R sides **before the first G side**, an impossibility.

We use the following local fact. In a sector between the downward vertical and the southwest I ray, if the entire sector is to be filled from its vertex, one R corner fills it. The two available diagonal slopes are $`e/f`$ and $`f/e`$. A G diagonal inside the sector would leave the angle between the two diagonals without an axis ray, which is impossible. The only available corner on the I ray therefore uses the downward vertical. The sector is smaller than a half-plane, so a tile cannot meet its vertex in the interior of a side.

Apply this at the top P of the chosen run. The R tile reaches $`P-(f,e)`$ and $`P-(0,e)`$. More generally we force, for $`1\le j\le e`$, a triangular block with vertices

```math
P,\quad P-(jf,je),\quad P-(0,je),
```

with $`j`$ horizontal R sides along its bottom and $`j`$ vertical R sides at $`X`$.

Suppose such a block has been forced for $`j\lt e`$. Its bottom chord cannot extend in the horizontal skeleton on either end. The left endpoint is strictly inside the incoming I run, with the left wing immediately beyond it. Only right-wing tiles have horizontal sides in this chart. The right endpoint is at the largest $`x`$. The open chord has right-wing tiles along its lower bank, since no interface or outer boundary there can run horizontally. In particular the lower bank partitions the chord into whole sides of lengths $`f`$ and $`e`$. If $`rf+se=jf`$, coprimality forces $`f\mid s`$, while $`s\le jf/e\lt f`$. Hence it consists of $`j`$ more R tiles. Each has its upper horizontal side on the chord and its vertical side down from the **left** endpoint of that side, by the positive slope of the diagonal.

At the right end the boundary must still continue vertically down. All $`j`$ exposed sides so far are R sides and the chosen run includes a G side further down. This is why the proof still works when the arc may reverse in $`u`$.

At the $`j-1`$ interior division points the new R tiles leave precisely the sector of the local fact between them. At the left endpoint the incoming I run supplies its diagonal boundary, and at the right endpoint the continuing V run supplies its vertical boundary. These are sectors of the right wing. For clarity, no other arc can enter the open chord from below at an isolated point. Its $`v`$ values lie strictly between $`v_P`$ and $`v_P+fje`$, and these values are already traversed once, strictly increasingly, on the V run from P. At each of the $`j+1`$ vertices the local fact now forces one R tile, giving the next block. In particular the new rightmost vertical side lies wholly on the boundary by maximality, and the new leftmost diagonal fits because the incoming run has at least $`e`$ sides.

Taking $`j=e`$ contradicts $`m\lt e`$. This proves the theorem.

## Limits of the argument

The obstruction is the combination of a short total displacement in (2) with a separate balance for every residue of the vertices. It uses both the direction table and the interface hypotheses. In particular, oppositely traversed V runs could cancel in the signed sums. The proof does not classify all possible directions or force arbitrary tilings to have this interface. It gives no exclusion of a tile count from [Erdős 634](https://www.erdosproblems.com/634) merely from the failure of these layouts.
