# An obstruction allowing branching and offsets along J

Use the [W triangle and four orientations](README.md) and the [two charts](other-coordinate.md). Color L and K tiles white, R and G tiles blue. The interface consists of the line segments between tiles of different colors.

**Theorem.** In range (1), no tiling by these four orientations has all its interface vertices on the following grid.

```math
\nu=(H-u)/b\in\mathbb Z,\qquad w=v/b\in\mathbb Z.
```

Count every turn, junction and point of contact with the target boundary as a vertex. A subdivision within a straight stretch with the same colors on its two banks need not count. No condition is imposed on individual tile vertices elsewhere.

The graph may double back in both coordinates, branch, enclose islands or repeatedly meet the base. On a single arc from O to the base, the hypothesis just requires whole multiples of $`fb`$ on V and whole multiples of $`b`$ on J. For comparison, the six-piece construction uses multiples of $`fb`$ on both. In particular the theorem allows different offsets on the two banks of a line of J segments.

### Idea

The upper end of a rightmost vertical segment has a stronger integrality property than the hypothesis provides. Trace it back through the preceding I and V segments, which preserve this property. A balance on the white triangles bounds the total vertical length. Forcing rows of blue triangles from the extreme line back towards the start leads to an obstruction on one of the earlier lines. The delicate case is a short J segment. Its length might fail a divisibility test because a white tile side continues through a corner. We then follow the opposite bank to a more distant point where the test succeeds.

## Preliminaries

The arithmetic of (1) gives

```math
Md=f+h,\qquad 1\le h\lt d,\qquad
\sigma=d-h,\qquad e=(M-2)d+\sigma,\qquad M\ge3.
```

Put $`p=w/f`$ as in the other proofs. Call a grid vertex with $`p`$ integral **aligned**. We have $`M-2\lt Me/f\lt M-1`$, so every aligned vertex satisfies $`p\le M-2`$. Let $`\kappa=\nu-ep`$. In the blue and white charts respectively,

```math
(x,y)=(f\kappa,e\kappa-bp),\qquad
(x',y')=(f\nu,e\nu+bp).
```

Both heights are nonnegative on the triangle. OB lies on the positive blue horizontal axis and OA on the positive white horizontal axis, ending at $`x_B=Mb`$ and $`x'_A=Mf^2`$. By the direction table OB has only blue tile edges and OA only white. The base AB is $`\nu=Mf`$. The directions J, V, I are the only ones shared by the colors. On V, $`\Delta \nu=e\Delta p`$, so the two integrality assumptions force $`\Delta p`$ integral by coprimality. On J we know only that $`f\Delta p`$ is integral.

Use the boundary of the blue union, directing each segment so blue is to the right in its chart. At junctions continue through the same local blue sector, pairing the incoming and outgoing rays on its two sides. Include blue intervals on the base, traversed towards B. The part on OB runs from B to O. White is also to the right on the interior interface when viewed in its own chart, since the change of chart reverses orientation.

| Vector | Change in $`(\nu,p)`$ | Blue chart | White chart |
| --- | --- | --- | --- |
| $`bI`$ | $`(1,0)`$ | $`(f,e)`$ | $`(f,e)`$ |
| $`fbJ`$ | $`(0,1)`$ | $`(-ef,-f^2)`$ | $`(0,b)`$ |
| $`fbV`$ | $`(e,1)`$ | $`(0,-b)`$ | $`(ef,f^2)`$ |

The table uses $`fb`$ as unit for J for ease of comparison. The hypothesis allows a J step to use as little as $`1/f`$ of a unit, and the negative directions can occur as well. Within either chart the tiles have horizontal and vertical legs, with positive-slope diagonals. In blue, R has legs $`f,e`$ and diagonal parallel to I, and G has legs $`e,f`$ and diagonal parallel to J. In white the analogous pairs are L with I, and K with V.

We will use exact diagonal pairing. In direction I the two banks of a maximal straight segment of skeleton are partitioned into sides of length $`b`$, hence agree. For G or K along J or V, compare the two banks of sides of that type. Their differences are interface intervals, each of length divisible by $`b`$. Thus on the common part the two length-$`b`$ subdivisions agree. Indeed on each connected piece of the union, scan from the first endpoint. On a common part both partitions agree until one stops, at a subdivision point. On a part with just one bank, it advances a whole number of steps before the next change. A change directly from one single bank to the other is also at a subdivision point. This proves that interior diagonals pair to make rectangles, and the boundary diagonals are whole. The argument on the outer boundary uses the fact that no tile there can continue past a change of color.

## Two tests near the maximum of x

**Low points in the white chart.** Every grid point of the interface with $`p\le-1`$ has

```math
\nu\ge f+d. \tag{4}
```

If that part of the interface is nonempty, minimize $`\nu`$ on the full part with $`p\le-1`$ and then minimize $`p`$ there. The minimizer is an interface vertex. Indeed on the nonvertical edges in the $`(\nu,p)`$ plane, $`p`$ is nondecreasing with $`\nu`$, and on a vertical edge the second minimization selects its bottom. Write $`p=-s`$. If the point is on AB, (4) is immediate. On OA its white height is zero, so the representation below already holds with both counts zero. Otherwise no edge incident with the point can go to the left or vertically down in this plane by the choice of point.

At an interior minimizer at least one ray must go to the right, since only one can go vertically up. In the white chart, take a generic column just to its right ascending from OA. The first interface that it meets is the lowest of these diagonals by finiteness and the two minimizations. Below the white boundary triangle starting there, the column crosses only whole rectangles. Indeed any unpaired triangle has the same horizontal projection as its interface diagonal, which the column would then have met earlier. The bottom of the triangle starting at the minimizer is at height $`e\nu-bs`$. In particular $`bs`$ is integral since $`\nu`$ is. This also holds in the zero-height case on OA. Thus $`s`$ is integral since $`fs`$ is and $`\gcd(b,f)=1`$. It follows that $`e\nu-bs=er+fq`$ for nonnegative integers $`r,q`$. As $`b=f^2-e^2`$, this gives

```math
r=\nu+es-fj,\qquad q=ej-fs
```

for some integer $`j`$. Therefore $`\nu\ge f\lceil fs/e\rceil-es\ge f+d`$, proving (4).

**An endpoint balance.** In the white chart record both coordinates modulo $`e`$, even for fractional coordinates. Traverse each white tile clockwise. For its horizontal side and, only for L, its diagonal, put a plus sign at the end and a minus sign at the beginning, at the corresponding residue pairs. Each L gives zero because the missing vertical side has length $`e`$. Each K gives zero because the horizontal side has length $`e`$. Horizontal sides on the interior cancel even at T-junctions by telescoping, since no interface has this direction. Interior L diagonals cancel by alignment. Hence the endpoint balance holds on OA and the I runs of the interface alone, using both signs of I. On each I run intermediate endpoints cancel.

Let $`X`$ be the largest $`x`$ anywhere in the blue region.

Here is a useful consequence of the balance. For an integer $`s\ge1`$, suppose

```math
U=X/f-es\le 2f-\sigma.
```

Then **no I run can occur on $`p=-s`$**. If one did, all its endpoints would have $`f+d\le\nu\le U`$ by (4). Since $`0\le y'=e\nu-bs`$, we would have

```math
s\le\frac{e(2f-\sigma)}{b}
=\frac ed+\frac{eh}{d(e+f)}\lt M-1.
```

In particular $`s\le M-2`$ and $`e-s\ge M-1`$ since $`e\ge2M-3`$. On this line $`y'\equiv-bs\pmod e`$, a nonzero integral residue. It cannot meet the OA terms in the balance. For another I endpoint with this height residue, $`bp`$ is integral, so $`p`$ is integral and $`p\equiv-s\pmod e`$. A larger value exceeds $`M-2`$, and a smaller value would require $`\nu\le U-e^2\lt f+d`$, contradicting (4). So all compensating endpoints have to be on this same line. But the interval $`[f+d,U]`$ has length less than $`e`$, and on the line $`x'=f\nu`$. Distinct grid points here give distinct horizontal residues. At the rightmost endpoint of the union of I segments on this line only one I ray is present, even if the endpoint is a junction. Its sign cannot cancel.

## A last vertical and the path into it

We have $`X\ge Mb`$ from B. On the line $`x=X`$ there is a V run, traversed downwards. Take a blue sector at an extreme point. In the absence of a vertical interval, two diagonals must go southwest and blue must occupy the narrow sector between them, since blue cannot extend east. But this sector contains no axis ray and every tile incident at a corner needs one. The only exception to the two-diagonal alternatives could be B itself because of OB. There the wedge from BA to BO contains the upward vertical and no other possible interior interface ray. Since BA goes east the vertical is necessary there too if $`X=Mb`$.

The upper end P of any such run is aligned. Indeed in the white chart take a column just to the right of $`x'_P`$. Ascending from OA we meet the first K diagonal of the V run before any other interface, since the portion of the column with $`x\gt X`$ has no blue. As in (4), the bottom of that K triangle has integral white height $`e\nu_P+bp_P`$. Hence $`p_P`$ is integral. It follows that $`X=f(\nu_P-ep_P)`$ is divisible by $`f`$. In particular $`X\gt Mb`$ since $`M\lt f`$ and $`\gcd(b,f)=1`$.

Trace back from the bottom of this V run through the incident blue sectors as long as the steps are positive I or positive V. Combine consecutive collinear steps, so the blue sector continues along one whole bank of each combined run. This process ends even if the boundary revisits points, since both steps strictly increase $`\nu`$. Denote the resulting sequence by

```math
Z=U_0\ \xrightarrow{I^{n_1}}\ P_1\ \xrightarrow{V^{t_1}}\ U_1
\ \longrightarrow\ \cdots
\xrightarrow{I^{n_r}}\ P_r\ \xrightarrow{V^{t_r}}\ U_r .
```

Powers use the units of the table. All are positive integers except possibly $`n_1=0`$. All the displayed points are aligned since I preserves $`p`$ and every V changes it by an integer. The predecessor, if any, is of one of the following kinds.

* For $`n_1=0`$, it must be negative J or positive J. Negative I followed by positive V would require the reflex blue sector, so the point would be interior. Between the outgoing V ray and the reverse of the incoming ray there is no further interface direction in that angle. This leaves white between two diagonals in its own chart, which is impossible. At O the first step must be I.
* For $`n_1\gt0`$, it can be either sign of J or negative V. Otherwise Z is O.
* Such a predecessor cannot be part of AB, since the next step increases $`\nu`$.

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

## A test along a line of J segments

On an interior J line, increasing $`x`$ means going down in the white chart. Consider an interface vertex D on it. Suppose on one bank a white vertical side starts downwards at D. Suppose on the opposite bank either there is blue immediately below D, or a white vertical side continues through D with its upper end at **nonintegral distance** from D in this chart. Then

```math
X-x_D\ge ef. \tag{7}
```

Indeed follow the first bank down from D to the end of the uninterrupted list of white vertical sides. The distance is positive and integral. If the end is an interface vertex, we are done. On J two grid vertices at positive integral distance are at least $`b`$ apart in white height since the change is a multiple of $`b/f`$. This gives at least $`ef`$ in $`x`$. In particular this settles the case where the other bank has blue immediately before the end. Then the interface itself has followed that line and cannot continue straight since the white vertical bank stops there.

So suppose the other bank also has white up to the end, and the point is not an interface vertex. That bank must stop there as well. If its vertical side continued, the first bank would have to continue or give way to blue, starting an interface on the line. The two banks can also stop together against the outer boundary or against a straight interface in another direction. Follow that other list back up. It cannot continue through D, since D would be at integral distance from the next subdivision point, contrary to either hypothesis. Thus it begins strictly below D, at a change from blue to white on that bank. This is an interface vertex. The difference of the two integral distances to the common end gives (7).

If the predecessor at Z is positive J, (7) applies with $`D=Z`$. The blue sector is reflex, so Z is interior. The white sector between the incoming vertical and outgoing diagonal is convex in the white chart, so the vertical side is whole at this end. There is no intervening junction in the sector. With outgoing I there is no ray available inside that angle. With outgoing V the only possible ray there, I, would leave white between two diagonals. Hence

```math
\text{positive J before Z}\quad\Longrightarrow\quad \sum n_i\ge e.
```

## Forced rows without a monotonicity assumption

Work in the blue chart. On a vertical line starting at $`P_i`$ and going down, consider a contiguous bank of whole blue vertical sides to the west, beginning at that point. We will sometimes continue along this bank beyond $`U_i`$.

Suppose $`n_i\gt0`$ and the first G on this bank comes after $`a`$ sides of type R, with $`a\lt f`$ and $`\min(a,n_i)\lt e`$. Assume the top of this G is at positive height. Then

```math
a\ge n_i,\qquad
\text{there is a crossing at } U_{i-1}-(0,je),\qquad 0\le j\le a-n_i.
\tag{8}
```

Here a crossing means that **one horizontal side of a tile below the row** extends from the east strictly past the indicated point to the west. Two sides meeting end to end do not count. There are also $`j`$ vertical R sides down from $`U_{i-1}`$ on the east bank to the crossing.

The proof forces successive rows as in the [one-coordinate argument](other-coordinate.md), but an interface could now return into the strip. We give the clearance argument in detail.

The sector between the southwest I ray at $`P_i`$ and the vertical down forces an R tile. Introducing a G diagonal between them would leave a sector without an axis ray. At depth $`le`$ below $`P_i`$, up to and including $`l=a`$, the bottom chord of the rows forced so far has $`m_0=\min(l,n_i)`$ horizontal R sides ending at the vertical line. At $`l\lt n_i`$ the chord starts on the incoming diagonal, where it cannot continue west. When $`l\ge n_i`$ we check for a crossing at the left end and finish if there is one.

For $`1\le l\le a`$ the chord has blue immediately above. It is interior to the target in its relative interior. Indeed its height is positive, the ends lie in the triangle, and OB is the only horizontal outer side. The lower bank is entirely blue except possibly at isolated points, since no horizontal interface is possible. A single horizontal tile side cannot extend across the right end because the vertical continues down, even at the beginning of the G side.

If no crossing occurs, the lower bank therefore consists of whole blue horizontal sides. Since $`m_0=\min(l,n_i)\lt e`$, a representation of $`m_0 f`$ by lengths $`e,f`$ must use only $`f`$. This pins all their ends to the division points of the upper bank.

A white intrusion from below at a division point inside the chord would require an interface turn there, since the upper half-neighborhood is entirely blue. At offset $`(-kf,-le)`$ from $`P_i`$ the change in $`v`$ is $`fe(l-k)`$, which is not divisible by $`b`$ for $`0\le k\lt l\lt f`$. This uses $`b\gt f`$ and $`\gcd(b,ef)=1`$. Thus no such turn is possible, including at the right end in the sector between the chord and the vertical. When $`k=l`$ the point is on the given incoming diagonal.

The R tiles below the chord have vertical legs descending at the left endpoints of these sides. At each right endpoint the remaining sector down to the vertical forces another R tile. This includes the rightmost endpoint, and for $`l\lt n_i`$ one further R tile is forced at the left by the incoming diagonal. The argument produces the next chord and, once the full width is reached, the claimed east-bank legs down from $`U_{i-1}`$. At depth $`ae`$ it would preclude G, so a crossing occurred by that depth. This proves (8).

The same rule applies with incoming negative J at $`P_1=Z`$ when $`n_1=0`$. Write $`W`$ for the start of the J run, of length $`kb`$. Suppose the contiguous west bank starts with $`q_0\lt f`$ G sides and then an R side at positive height. Then there is a crossing at

```math
W-(0,jf),\qquad 0\le j\le q_0-k,
\tag{9}
```

with $`j`$ vertical G sides down from W on the east bank. Indeed the sector down to the vertical at Z fits only G. At depth $`lf`$ for $`1\le l\le q_0`$ the chord has length $`e\min(l,k)`$. In the absence of a crossing the lower bank uses only lengths $`e`$ since $`l\lt f`$. At an interior division point or the right endpoint, the offset $`(-he,-lf)`$ with $`0\le h\lt l`$ changes $`v`$ by $`f^2l-e^2h`$. This is nonzero modulo $`b`$ since it is congruent to $`e^2(l-h)`$. Thus the same induction forces G until a crossing occurs.

## Passing the crossing back, allowing white interruptions

At the top of the final V run the predecessor cannot be positive J by maximality of $`X`$. At the bottom the path goes southwest along a diagonal, possibly along AB. Thus the west bank is a list of whole R and G vertical sides. If their respective counts are $`m,q`$, then

```math
em+fq=bt_r,\qquad m=dt_r+f\ell,\qquad q=dt_r-e\ell
\tag{10}
```

for an integer $`\ell`$. Since $`0\lt dt_r\lt f`$, we have $`m\gt0`$, $`\ell\ge0`$ and $`q\lt f`$. Also $`q\ne0`$ since $`t_r\le M-1\lt e`$ and $`\gcd(d,e)=1`$. When $`n_r\gt0`$, we have $`t_r\le M-2`$ by (5), so $`dt_r\lt e`$ and $`m=q=dt_r`$.

We proceed backwards through the sequence. For each index reached we will have a contiguous west bank from $`P_i`$ containing both types of blue sides and fewer than $`f`$ of type G. If $`n_i\gt0`$, the number $`a_i`$ of initial R sides before the first G satisfies

```math
a_i\le d\sum_{k=i}^r t_k-\sum_{k=i+1}^r n_k.
\tag{11}
```

The bank is on the V run, possibly extended downwards as far as a crossing at positive height. This holds initially by (10).

We leave $`n_i=0`$, necessarily $`i=1`$, to the end. For $`n_i\gt0`$ use (8), since (6) guarantees its hypotheses. The crossing has positive height, being no lower than the top of the first G, and satisfies

```math
0\le j\le d\sum_{k=i}^r t_k-\sum_{k=i}^r n_k\lt f.
\tag{12}
```

Suppose first that $`i\gt1`$. Write $`t=t_{i-1}`$. The top $`P_{i-1}`$ cannot have incoming positive J, by (6), (7) and (12) since in that case $`i-1=1`$ and $`n_1=0`$. Thus the blue side at the top is whole. Include the extension down to the crossing on the line of this earlier V run. The crossing keeps sides whole at the bottom as well.

There could be stretches with white to the west on this extension. Each consists of negative V runs, since we have vertical blue sides to the east. These are whole runs. At the upper end of the extension a run cannot continue through the positive V run. At the lower end it cannot continue across the horizontal skeleton going west through the crossing. Hence the omitted intervals total $`bs`$ in the chart, for an integer $`s\ge0`$. At either end of each such interval a vertical side on the west cannot continue into the interval. Counting all whole blue sides to the west gives

```math
em+fq=b(t-s)+ej.
\tag{13}
```

If $`s\gt t`$ the arithmetic of (4), with $`j`$ in place of $`\nu`$, gives $`j\ge f+d`$, impossible. Otherwise write $`D=d(t-s)`$. Since $`t\le M-2`$, we have $`D\lt e`$, and (12) gives $`D+j\lt f`$. Therefore

```math
m=D+j+f\ell,\qquad q=D-e\ell
\quad\Longrightarrow\quad
m=D+j,\quad q=D.
```

Both counts are less than $`f`$. When $`s=0`$ both are positive. When $`s\gt0`$ the initial contiguous blue bank, up to the first white interruption, has positive length divisible by $`b`$ because both ends have integral $`p`$. Indeed $`x=f\nu-ew`$ is a multiple of $`f`$ on this line since $`P_{i-1}`$ is aligned, so $`f`$ divides $`w`$ at every interface vertex there. It cannot consist of just one type, since $`e,f`$ are both coprime to $`b`$ and both counts are less than $`b`$. This proves the required assertion for the initial bank, with (11) following from $`a_{i-1}\le m\le dt+j`$ and (12).

## The first crossing is impossible

When we reach $`i=1`$, positive J before Z is impossible. Indeed by (7) this would require $`\sum n_i\ge e`$. By (6) we would have $`dT\lt e`$, contradicting (12) at index 1 or, if $`n_1=0`$ and $`r\gt1`$, at index 2. If $`n_1=0`$ and $`r=1`$ the sum is zero anyway.

First assume $`n_1\gt0`$. Z cannot be O since the crossing is at positive height. The remaining predecessors are negative V and negative J. Neither permits a crossing at Z. The ray back along the predecessor descends from Z, so it would enter the interior of the single tile below the crossing. This argument still applies when Z is a junction with blue on the west as well.

If $`j\gt0`$, the east-bank legs from (8) again allow us to count the west-bank blue sides down to the crossing. In the negative V case the west begins with a white interval. In the negative J case the terminal G triangle on the incoming diagonal has its vertical side descending from Z to the west of the line. In either case we have (13) with $`t=0`$, because Z is a turn and all white intervals are full negative V runs. As before $`s\gt0`$ is impossible, excluding negative V. But now $`em+fq=ej`$ with $`q\ge1`$, so $`q\ge e`$ and $`j\ge f`$, contrary to (12).

It remains to treat $`n_1=0`$ with a negative J run into Z. We know

```math
X-x_Z=f\sum n_i\lt ef
```

by (6) and (12) at index 2 when needed. The bank at Z has both types and fewer than $`f`$ G sides. Thus (9) gives a crossing, in particular $`1\le k\lt f`$.

In the white chart the J run goes down a distance $`bk/f`$ from W to Z. If it follows positive I or positive V, the white corner at W is convex and the white vertical sides start there. Indeed the blue sector being followed is reflex, so W is interior. In the complementary angle in white there is at most one further possible interface ray, and the number of changes of color at an interior vertex must be even. Hence there is no further change in that angle.

The nonintegral distance now means that the west white bank continues through Z. On the east side there is blue above Z and white immediately below it. To see the latter, the outgoing V ray has white on its southeast in this chart. Between that ray and the downward vertical the only possible further interior direction is positive I, which would leave white between two diagonals. Thus a white vertical side starts down from Z on the east bank. The other bank continues through Z with a nonintegral offset. Applying (7) at Z gives a contradiction.

Negative I before the J run would leave a blue sector between two diagonals. The J run cannot start at O or follow OB. The only remaining predecessor at W is negative V. A crossing at W itself is impossible, since the vertical from below would enter the crossing tile. For $`j\gt0`$ in (9) the west bank of the extension from W begins with a white interval. Counting as in (13) gives

```math
em'+fq'=fj-bs,\qquad s\ge1
```

for nonnegative integer counts and integral $`s`$. Writing $`m'=es-fu`$ and $`q'=j-fs+eu`$ gives $`u\lt s`$ and $`j\ge ds+e\ge f`$, again impossible.

This proves the theorem. It is a written proof without independent review or Lean verification.
