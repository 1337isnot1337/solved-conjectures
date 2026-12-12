# A grid obstruction allowing arbitrary interface graphs

Use the [W triangle and four orientations](README.md) and the [two charts](other-coordinate.md). Color L and K tiles white, R and G tiles blue. The interface consists of the line segments between tiles of different colors.

**Theorem.** In range (1), no tiling using these four orientations has all its interface vertices on the grid

```math
\nu=(H-u)/b\in\mathbb Z,\qquad p=v/(fb)\in\mathbb Z.
```

Count every turn, junction and point of contact with the target boundary as a vertex. A subdivision within a straight stretch with the same colors on its two banks need not count. No condition is imposed on the individual tile vertices elsewhere.

This allows backtracking in both coordinates, branching, islands and repeated changes of color on the base. For a single simple interface from O to the base, the grid condition just says that every V and J run has length divisible by $`fb`$, since I runs are automatically whole multiples of $`b`$. It includes arbitrary rearrangements using the directions and turning grid of the six-piece construction. Thus a four-orientation tiling at the missing scale would require at least one vertex off that grid. We have not excluded such offsets.

## Preliminaries

The arithmetic of (1) gives

```math
Md=f+h,\qquad 1\le h\lt d,\qquad
\sigma=d-h,\qquad e=(M-2)d+\sigma,\qquad M\ge3.
```

We have $`M-2\lt Me/f\lt M-1`$, so every point of the grid in the triangle satisfies $`p\le M-2`$. Denote $`\kappa=\nu-ep`$. In the blue and white charts respectively,

```math
(x,y)=(f\kappa,e\kappa-bp),\qquad
(x',y')=(f\nu,e\nu+bp).
```

Both heights are nonnegative on the triangle. OB lies on the positive blue horizontal axis and OA on the positive white horizontal axis, ending at $`x_B=Mb`$ and $`x'_A=Mf^2`$. By the direction table OB has only blue tile edges and OA only white. Neither B nor A lies on the grid. Indeed $`p_B=Me/f`$ and $`p_A=-Mef/b`$ are nonintegral since $`M\lt f\lt b`$ and $`\gcd(b,ef)=1`$. Consequently the base has blue edges near B and white near A. Its supporting line is $`\nu=Mf`$. Take Q to be the first change of color going from B to A.

Use the boundary of the blue union, directing each segment so blue is to the right in its chart. At junctions continue through the same local blue sector, pairing the incoming and outgoing rays on its two sides. Include blue intervals on the base, traversed towards B. The part on OB runs from B to O. White is also to the right on the interior interface when viewed in its own chart, since the change of chart reverses orientation.

| Vector | Grid change | Blue chart | White chart |
| --- | --- | --- | --- |
| $`bI`$ | $`(1,0)`$ | $`(f,e)`$ | $`(f,e)`$ |
| $`fbJ`$ | $`(0,1)`$ | $`(-ef,-f^2)`$ | $`(0,b)`$ |
| $`fbV`$ | $`(e,1)`$ | $`(0,-b)`$ | $`(ef,f^2)`$ |

The negatives can occur as well. Within either chart the tiles have horizontal and vertical legs, with positive-slope diagonals. In blue, R has legs $`f,e`$ and diagonal parallel to I, and G has legs $`e,f`$ and diagonal parallel to J. In white the analogous pairs are L with I, and K with V.

We will use exact diagonal pairing. In direction I the two banks of a maximal straight segment of skeleton are partitioned into sides of length $`b`$, hence agree. For G or K along J or V, compare the two banks of sides of that type. Their differences are interface intervals, each of length divisible by $`b`$. Thus on the common part the two length-$`b`$ subdivisions agree. Indeed on each connected piece of the union, scan from the first endpoint. On a common part both partitions agree until one stops, at a subdivision point. On a part with just one bank, it advances a whole number of steps before the next change. A change directly from one single bank to the other is also at a subdivision point. This proves that interior diagonals pair to make rectangles, and the boundary diagonals are whole. The argument on the outer boundary uses the fact that no tile there can continue past a change of color.

## Two tests near the maximum of x

**Low points in the white chart.** Every grid point of the interface with $`p\le-1`$ has

```math
\nu\ge f+d. \tag{4}
```

If that part of the interface is nonempty, minimize $`\nu`$ on the full part with $`p\le-1`$ and then minimize $`p`$ there. The minimizer is an interface vertex. Indeed on the nonvertical edges in the $`(\nu,p)`$ plane, $`p`$ is nondecreasing with $`\nu`$, and on a vertical edge the second minimization selects its bottom. Write $`p=-s`$. If the point is on AB, (4) is immediate. On OA its white height is zero, so the representation below already holds with both counts zero. Otherwise no edge incident with the point can go to the left or vertically down in this plane by the choice of point.

At an interior minimizer at least one ray must go to the right, since only one can go vertically up. In the white chart, take a generic column just to its right ascending from OA. The first interface that it meets is the lowest of these diagonals by finiteness and the two minimizations. Below the white boundary triangle starting there, the column crosses only whole rectangles. Indeed any unpaired triangle has the same horizontal projection as its interface diagonal, which the column would then have met earlier. The bottom of the triangle starting at the minimizer is at height $`e\nu-bs`$. It follows that $`e\nu-bs=er+fq`$ for nonnegative integers $`r,q`$. As $`b=f^2-e^2`$, this gives

```math
r=\nu+es-fj,\qquad q=ej-fs
```

for some integer $`j`$. Therefore $`\nu\ge f\lceil fs/e\rceil-es\ge f+d`$, proving (4).

**An endpoint balance.** In the blue chart record both coordinates modulo $`e`$. Traverse each blue tile clockwise. For its horizontal side and, only for R, its diagonal, put a plus sign at the end and a minus sign at the beginning, at the corresponding residue pairs. Each R gives zero because the missing vertical side has length $`e`$. Each G gives zero because the horizontal side has length $`e`$. Horizontal sides on the interior cancel even at T-junctions by telescoping, since no interface has this direction. Interior R diagonals cancel by alignment. Hence the endpoint balance holds on OB and the I runs of the interface alone, using both signs of I. On each I run intermediate endpoints cancel. In particular the two ends of each run contribute once and with opposite signs.

Let $`X`$ be the largest $`x`$ anywhere in the blue region. We have

```math
X\ge x_Q=f(Mf-ep_Q)\gt Mb.
```

Here is a useful consequence of the balance. For an integer $`s\ge1`$, suppose

```math
U=X/f-es\le 2f-\sigma.
```

Then **no I run can occur on $`p=-s`$**. If one did, all its endpoints would have $`f+d\le\nu\le U`$ by (4). Since $`0\le y'=e\nu-bs`$, we would have

```math
s\le\frac{e(2f-\sigma)}{b}
=\frac ed+\frac{eh}{d(e+f)}\lt M-1.
```

In particular $`s\le M-2`$ and $`e-s\ge M-1`$ since $`e\ge2M-3`$. On this line $`y\equiv bs\pmod e`$, a nonzero residue. It cannot meet the OB terms in the balance. For another I endpoint with this height residue, $`p\equiv-s\pmod e`$. A larger value exceeds $`M-2`$, and a smaller value would require $`\nu\le U-e^2\lt f+d`$, contradicting (4). So all compensating endpoints have to be on this same line. But the interval $`[f+d,U]`$ has length less than $`e`$, and on the line $`x=f(\nu+es)`$. Distinct grid points here give distinct horizontal residues. At the rightmost endpoint of the union of I segments on this line only one I ray is present, even if the endpoint is a junction. Its sign cannot cancel.

## A last vertical and the path into it

On the line $`x=X`$ there is a V run, traversed downwards. To see this, take a blue sector at an extreme point. In the absence of a vertical interval there, its two bounding diagonals must go southwest from the point. They cannot coincide and blue must occupy the narrow sector between them, since blue cannot extend east. But this sector contains no axis ray and every tile incident at a corner needs one. Here any blue boundary along AB is also a diagonal, and OB is out of reach.

Trace back from the bottom of this V run through the incident blue sectors as long as the steps are positive I or positive V. Combine consecutive collinear steps, so the blue sector continues along one whole bank of each combined run. This process ends even if the boundary revisits points, since both steps strictly increase $`\nu`$. Denote the resulting sequence by

```math
Z=U_0\ \xrightarrow{I^{n_1}}\ P_1\ \xrightarrow{V^{t_1}}\ U_1
\ \longrightarrow\ \cdots
\xrightarrow{I^{n_r}}\ P_r\ \xrightarrow{V^{t_r}}\ U_r .
```

Powers use the units of the table. All are positive integers except possibly $`n_1=0`$. The predecessor, if any, is of one of the following kinds.

* For $`n_1=0`$, it must be negative J or positive J. Negative I followed by positive V would require the reflex blue sector, so the point would be interior. Between the outgoing V ray and the reverse of the incoming ray there is no further interface direction in that angle. This leaves white between two diagonals in its own chart, which is impossible. At O the first step must be I.
* For $`n_1\gt0`$, it can be either sign of J or negative V. Otherwise Z is O.
* Any predecessor on AB is positive J and has two grid endpoints since A has no blue sector and B ends the base traversal. If the predecessor is positive J, its loss in $`x`$ is at least $`ef`$. Thus $`\sum n_i\ge e`$ since $`X`$ is maximal.

Put $`T=\sum t_i`$. We claim that

```math
T\le M-1,\qquad
T=M-1\ \Longrightarrow\ n_1=0,\quad\sum n_i\le e-\sigma.
\tag{5}
```

Indeed, if $`T\ge M-1`$, then $`p_Z=-s\le-1`$ since $`p_{U_r}\le M-2`$. Also

```math
f+d\le\nu_Z\le\nu_Z+\sum n_i=X/f-es
=\nu_{U_r}-eT\le Mf-eT.
```

For $`T\ge M`$ the last bound is at most $`Md=f+h\lt f+d`$. For $`T=M-1`$ it is $`2f-\sigma`$, giving the bound on the sum. The endpoint balance excludes any I step starting at Z in that case. This proves (5). In particular

```math
dT\le e+h\lt f,\qquad
\text{either }dT\lt e\ \text{or }\sum n_i\lt e.
\tag{6}
```

## Forced rows without a monotonicity assumption

Work in the blue chart. On a vertical line starting at $`P_i`$ and going down, consider a contiguous bank of whole blue vertical sides to the west, beginning at that point. We will sometimes continue along this bank beyond $`U_i`$.

Suppose $`n_i\gt0`$ and the first G on this bank comes after $`a`$ sides of type R, with $`a\lt f`$ and $`\min(a,n_i)\lt e`$. Assume the top of this G is at positive height. Then

```math
a\ge n_i,\qquad
\text{there is a crossing at } U_{i-1}-(0,je),\qquad 0\le j\le a-n_i.
\tag{7}
```

Here a crossing means that **one horizontal side of a tile below the row** extends from the east strictly past the indicated point to the west. Two sides meeting end to end do not count. There are also $`j`$ vertical R sides down from $`U_{i-1}`$ on the east bank to the crossing.

The proof forces successive rows as in the [one-coordinate argument](other-coordinate.md), but an interface could now return into the strip. We give the clearance argument in detail.

The sector between the southwest I ray at $`P_i`$ and the vertical down forces an R tile. Introducing a G diagonal between them would leave a sector without an axis ray. At depth $`le`$ below $`P_i`$, up to and including $`l=a`$, the bottom chord of the rows forced so far has $`m=\min(l,n_i)`$ horizontal R sides ending at the vertical line. At $`l\lt n_i`$ the chord starts on the incoming diagonal, where it cannot continue west. When $`l\ge n_i`$ we check for a crossing at the left end and finish if there is one.

For $`1\le l\le a`$ the chord has blue immediately above. It is interior to the target in its relative interior. Indeed its height is positive, the ends lie in the triangle, and OB is the only horizontal outer side. No interior point of the chord can be on an interface, since such contact from below would require a turn there. Indeed a straight nonhorizontal interval through an interior point of the chord would cross the horizontal tile sides, or separate two colors immediately above it. The upper half-neighborhood is entirely blue, including at the joints of those sides. The turn would need to be a grid point. On this horizontal line, grid points must be at offsets $`(-kf,-le)`$ from $`P_i`$ with $`k`$ integral since $`x=f\kappa`$. The change of $`p`$ there is $`e(l-k)/b`$, nonintegral whenever $`0\le k\lt l\lt f`$. This uses $`b\gt f`$ and $`\gcd(e,b)=1`$. The same computation rules out an interface turn at either end except where $`k=l`$ on the incoming diagonal. At the right end the vertical bank continues downward to or through the specified G.

If no crossing occurs, the lower bank of this chord consists of whole blue horizontal sides. Indeed a side extending across the right end would run through the descending vertical. Since $`m\lt e`$, a representation of $`mf`$ by lengths $`e,f`$ must use only $`f`$. The R tiles below the chord have vertical legs descending at the left endpoints of these sides. At each right endpoint the remaining sector down to the vertical forces another R tile. This includes the rightmost endpoint, and for $`l\lt n_i`$ one further R tile is forced at the left by the incoming diagonal. The argument produces the next chord and, once the full width is reached, the claimed east-bank legs down from $`U_{i-1}`$. At depth $`ae`$ it would preclude G, so a crossing occurred by that depth. This proves (7).

We also need a rule for an incoming negative J at $`P_1`$ when $`n_1=0`$. A contiguous bank as above cannot switch to R before at least $`f`$ G sides. The incoming diagonal has at least $`f`$ G diagonals. The sector down to the vertical fits only G at the top. At depth $`lf`$ for $`1\le l\lt f`$ while the bank continues, the chord now has length $`le`$ and starts on that diagonal. Suppose a grid point other than its left endpoint were on this chord. With changes measured from the top, we would have

```math
-le/f\lt\Delta\kappa\le0,\qquad bt=e\Delta\kappa+lf\gt0,\qquad t=\Delta p\in\mathbb Z.
```

The solutions have $`l=ft-eu,\ \Delta\kappa=fu-et`$ for an integer $`u`$. Thus $`u\lt t`$ and $`l\ge dt+e\ge f`$, a contradiction. This excludes reentry as before. The lower bank must consist of sides of length $`e`$ since $`l\lt f`$. The same row induction forces G, proving the rule.

## Passing the crossing back, allowing white interruptions

At the top of the final V run the predecessor cannot be positive J by maximality of $`X`$. At the bottom the path goes southwest along a diagonal, possibly along AB. Thus the west bank is a list of whole R and G vertical sides. If their respective counts are $`m,q`$, then

```math
em+fq=bt_r,\qquad m=dt_r+f\ell,\qquad q=dt_r-e\ell
\tag{8}
```

for an integer $`\ell`$. Since $`0\lt dt_r\lt f`$, we have $`m\gt0`$, $`\ell\ge0`$ and $`q\lt f`$. Also $`q\ne0`$ since $`t_r\le M-1\lt e`$ and $`\gcd(d,e)=1`$. An incoming negative J is impossible by the steep rule. Thus $`n_r\gt0`$, and $`t_r\le M-2`$ by (5). Hence $`dt_r\lt e`$ and $`m=q=dt_r`$.

We proceed backwards through the sequence. For each index reached we will have a contiguous west bank from $`P_i`$ containing both types of blue sides and fewer than $`f`$ of type G. The number $`a_i`$ of initial R sides before the first G satisfies

```math
a_i\le d\sum_{k=i}^r t_k-\sum_{k=i+1}^r n_k.
\tag{9}
```

The bank is on the V run, possibly extended downwards as far as a crossing at positive height. This holds initially by (8).

If $`n_i=0`$, we must have $`i=1`$. An incoming negative J is impossible by the steep rule. An incoming positive J would imply $`\sum n_k\ge e`$, impossible by (6) and (9). Otherwise use (7), since (6) guarantees its hypotheses. The crossing has positive height, being no lower than the top of the first G, and satisfies

```math
0\le j\le d\sum_{k=i}^r t_k-\sum_{k=i}^r n_k\lt f.
\tag{10}
```

Suppose first that $`i\gt1`$. Write $`t=t_{i-1}`$. The top $`P_{i-1}`$ cannot have incoming positive J, by (6) and (10) since in that case $`i-1=1`$ and $`n_1=0`$. Thus the blue side at the top is whole. Include the extension down to the crossing on the line of this earlier V run. The crossing keeps sides whole at the bottom as well.

There could be stretches with white to the west on this extension. Each consists of negative V runs, since we have vertical blue sides to the east. These are whole runs. At the upper end of the extension a run cannot continue through the positive V run. At the lower end it cannot continue across the horizontal skeleton going west through the crossing. Hence the omitted intervals total $`bs`$ in the chart, for an integer $`s\ge0`$. At either end of each such interval a vertical side on the west cannot continue into the interval. Counting all whole blue sides to the west gives

```math
em+fq=b(t-s)+ej.
\tag{11}
```

If $`s\gt t`$ the arithmetic of (4), with $`j`$ in place of $`\nu`$, gives $`j\ge f+d`$, impossible. Otherwise write $`D=d(t-s)`$. Since $`t\le M-2`$, we have $`D\lt e`$, and (10) gives $`D+j\lt f`$. Therefore

```math
m=D+j+f\ell,\qquad q=D-e\ell
\quad\Longrightarrow\quad
m=D+j,\quad q=D.
```

Both counts are less than $`f`$. When $`s=0`$ both are positive. When $`s\gt0`$ the initial contiguous blue bank, up to the first white interruption, has positive length divisible by $`b`$ because its two ends have integral $`p`$ at the same $`x`$. It cannot consist of just one type, since $`e,f`$ are both coprime to $`b`$ and both counts are less than $`b`$. This proves the required assertion for the initial bank, with (9) following from $`a_{i-1}\le m\le dt+j`$ and (10).

## The first crossing is impossible

At $`i=1`$, (10) rules out positive J before Z by (6). Z cannot be O since the crossing is at positive height. The remaining predecessors are negative V and negative J. Neither permits a crossing at Z. The ray back along the predecessor descends from Z, so it would enter the interior of the single tile below the crossing. This argument still applies when Z is a junction with blue on the west as well.

If $`j\gt0`$, the east-bank legs from (7) again allow us to count the west-bank blue sides down to the crossing. In the negative V case the west begins with a white interval. In the negative J case the terminal G triangle on the incoming diagonal has its vertical side descending from Z to the west of the line. In either case we have (11) with $`t=0`$, because Z is a turn and all white intervals are full negative V runs. As before $`s\gt0`$ is impossible, excluding negative V. But now $`em+fq=ej`$ with $`q\ge1`$, so $`q\ge e`$ and $`j\ge f`$, the final contradiction.

This proves the grid obstruction. It is a written proof without independent review or Lean verification.
