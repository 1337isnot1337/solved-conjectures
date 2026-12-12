# Reversals in the base coordinate

Here we prove a second obstruction for [the W problem](README.md). We use the same directions, four tile types, targets and arithmetic range (1).

**Theorem.** Suppose a simple arc from O to Q separates the L,K wing adjoining A from the R,G wing adjoining B, with Q strictly inside the base and the rest of the arc except O interior to the target. Under (1) no such tiling exists if $`u`$ never increases on the arc.

The coordinate $`v`$ may change direction arbitrarily. No individual run lengths are assumed. Together with the [first theorem](README.md), this means that a single separating arc for the four orientations would have to reverse in **both** coordinates.

## Idea

The signed lengths used in the first theorem can now cancel. We work up to a turn where the boundary in one chart goes back to the left. On a group of preceding vertical segments a count forces two types of triangles. To change type after a short run a row must continue horizontally past an earlier vertical line. Repeating the count there passes the obstruction back through the sequence of turns.

A turn may also leave two subdivisions offset along a line. We group visits up to the first recovery of alignment. The proof has to count only the actual vertical sides in the group, omitting the gaps between visits. A narrow parallelogram between two visits will be important in the tight case.

## Charts and lengths

Write $`I=-z`$, $`J=1`$ and $`V=-z^2`$. The arc now uses I, V and either sign of J. Use coordinates

```math
\nu=(H-u)/b,\qquad p=v/(fb),\qquad \kappa=\nu-ep.
```

In the right chart of the first proof and its left counterpart, the coordinates are respectively

```math
(x,y)=(f\kappa,e\nu-f^2p),\qquad
(x',y')=(f\nu,e\nu+bp).
```

In both charts the corresponding wing is traversed clockwise by following the arc to Q, going along the base to the outer corner and then back to O. The outer edges OB and OA lie on the positive horizontal axes of their respective charts, ending at $`x=Mb`$ and $`x'=Mf^2`$. The base AB is $`\nu=Mf`$. In either chart the entire target has nonnegative height.

| Physical vector | Change in $`(\nu,p)`$ | Right chart | Left chart |
| --- | --- | --- | --- |
| $`bI`$ | $`(1,0)`$ | $`(f,e)`$ | $`(f,e)`$ |
| $`fbV`$ | $`(e,1)`$ | $`(0,-b)`$ | $`(ef,f^2)`$ |
| $`fbJ`$ | $`(0,1)`$ | $`(-ef,-f^2)`$ | $`(0,b)`$ |

In its own chart each wing consists of right triangles with positive-slope diagonals. The horizontal and vertical leg lengths are $`f,e`$ for L and R and $`e,f`$ for K and G.

All I runs consist of whole sides of length $`b`$, as in the first proof. Each J run is the only one on its line by monotonicity of $`u`$. It has length divisible by $`fb`$. Indeed the difference of lengths of left-wing sides on opposite banks of the line has magnitude equal to the run length. It is a multiple of $`f`$. The analogous difference on the right gives divisibility by $`b`$. On a V line this proves divisibility of the **sum** of the V lengths on the line, since all are traversed in the same direction.

On the right, G diagonals pair off exactly or lie wholly on the boundary. This follows on each interior J line since the G intervals on one bank agree with the other bank except for one extra run of length divisible by $`b`$. Partitioning either union into intervals of length $`b`$ from the ends gives the same subdivision off the run, even if the run was initially allowed to end in the middle of an edge. On the outer edge QB the G sides are whole. The diagonals of R and L, along I, were already aligned. Two paired triangles form a rectangle in their chart.

K diagonals along V require more care. Fix a line $`x=X`$ supporting V runs. Follow it down in the right chart, equivalently in increasing $`v`$ or increasing $`\nu`$. The K sides on the east bank cover the K sides on the west bank and also the V runs, since each such run is traversed down with the R,G wing on its west. Both banks are partitioned into K sides of physical length $`b`$ wherever they are present. Thus before the first run, the subdivisions agree. At the start of this run an east-bank K side begins. Offsets after that can occur only between visits to the line. At any break in the union of the K sides the total length of V runs so far must be divisible by $`b`$, by subtraction. These statements also follow by scanning the two partitions of each connected component from its first endpoint.

## A bound on total length

The arc starts with I by the wedge at O. It ends with V. It cannot end in a J direction on the base, and an I arrival followed by the positive J direction along QB would leave a right-wing sector between two southwest diagonal rays with no axis ray. By the same argument I cannot turn directly to positive J anywhere.

Let $`A_0`$ be the total of the V lengths divided by $`fb`$, and $`N`$ the total of the I lengths divided by $`b`$. They are positive integers and

```math
N+eA_0=Mf.
```

Put $`h=Md-f`$ and $`\sigma=d-h`$. We have $`1\le h\le d-1`$ and $`e=(M-2)d+\sigma`$. Let $`n`$ be the number of sides on the first I run. The next step is either negative J or V. In the first case the left height drops by at least $`b`$ from $`en`$. In the second, consider **all** the V runs on $`x=fn`$. Together they drop by at least $`b`$, starting at height $`en`$. They are ordered from top to bottom, since $`\nu=(fx-ey)/b`$ never decreases. Thus $`en\ge b`$ in either case. In particular $`n\gt 2d`$. Since $`Mf-e(M+1)=d+h\lt2d`$, we obtain

```math
A_0\le M.
```

We will use a stronger fact if the first drop is negative J. Suppose it has $`s`$ units of length $`fb`$. The remaining left height $`en-bs`$ belongs to the semigroup $`\langle e,f\rangle`$. Indeed take a column in the left chart just to the right of $`x'=fn`$, from the horizontal axis up to the first ascending edge after the drop. By monotonicity in $`x'`$, this stays in the left wing. Below the triangle starting the ascending edge, this column meets only paired rectangles. To check the possible K offsets, take the column before the end of the very first V run of the arc. Until then no part of any V line can have reached a gap after a V run, since $`\nu`$ increases along that line. If the ascending edge is V, its first K diagonal starts exactly at the turn by the two-bank observation. If the ascending edge is I, the same holds for L. In either case the bottom of this triangle is at height $`en-bs`$. This proves the semigroup assertion. Columns can be taken sufficiently close to the given line and off the finitely many tile vertices.

For any positive integer $`s`$, membership of $`en-bs=e(n+es)-f^2s`$ in this semigroup implies

```math
n+es\ge f\lceil fs/e\rceil,\qquad
n\ge ds+f\lceil ds/e\rceil\ge d+f. \tag{3}
```

Indeed in a representation by $`e`$ and $`f`$, the coefficient of $`e`$ must be $`n+es-fj`$ with $`ej\ge fs`$.

## Grouping visits to a line

We follow a part of the arc on which $`x`$ increases between selected vertical segments. Here is the precise procedure.

Start at O. On I or negative J, move forward to the next turn. Both steps strictly increase $`x`$. Upon reaching a V run, its line $`x=X`$ is reached for the first time. Select that run and, if its physical length is not divisible by $`b`$, select successive V runs on this line up to the first time their total length is divisible by $`b`$. This happens at latest at the last such run by the sum rule. Call this list a group. Between its runs skip the intervening subarcs.

The following properties justify the procedure.

1. In a skipped gap the vertical line has K sides on both banks, with whole sides on its west bank between the two visits. Otherwise there would be a break in the east-bank subdivision before alignment had recovered. The intervening subarc stays strictly to the west of the line, apart from its endpoints. Indeed at a fixed $`\nu`$ the L,K wing is on the larger-$`x`$ side of the arc, since it is on the smaller-$`v`$ side. A trip to $`x\gt X`$ would therefore break the K sides. An isolated contact from the west would have to turn from I to positive J, which is impossible, or retrace an edge.
2. Each skipped trip starts along positive J and returns along negative J. The first assertion follows from the changes of $`x`$. A return along I would, in the left chart, leave a sector of the L,K wing between the incoming southwest I ray and the southwest K diagonal on the gap. The latter is a ray of actual tile sides. There is no axis ray between them and the sector cannot be filled. Thus every V run after the first in a group has at least $`f`$ incoming G diagonals in the right chart.
3. At the end of the group continue if the next step is I or negative J. The next selected line will again be new. Otherwise stop at this endpoint P, where the arc turns along positive J. Include the turn to QB at Q, so this procedure always stops.

For a group the **sum** of the lengths of its selected vertical runs in the right chart is $`bt`$, with $`ft`$ a positive integer. We do not include the gaps. At the top of each selected run the R,G sector is convex, bounded by a southwest diagonal and the downward vertical. At the bottom of each run that turns to positive J, the R,G sector is also convex. Thus the west-bank vertical sides are whole on such a run. It follows that $`bt`$ is an integer for the last group, so $`t`$ is an integer by coprimality.

Take Z to be the end of the last **unskipped** negative J step before P, or O if none. In the part from Z to P, after the skips, the word in units of the table is

```math
I^{n_1}V^{t_1} I^{n_2}V^{t_2}\cdots I^{n_r}V^{t_r}.
```

Here $`V^{t_i}`$ denotes a group. All $`n_i`$ are positive integers except that $`n_1`$ may be zero when Z is not O. Each skipped gap advances $`p`$ strictly, since $`\kappa`$ is the same at its ends and $`\nu`$ increases between successive visits. In particular

```math
p_P\ge p_Z+\sum_i t_i.
```

## The budget for an integral suffix

Consider any suffix of the listed groups for which each $`t_i`$ in the suffix is integral. Let $`D`$ be their sum. We claim

* $`D\le M-1`$.
* If $`D=M-1`$, the suffix is the full list and $`\sum_i n_i\lt e`$. In this case, if there is just one group, then $`n_1=0`$.

Suppose $`D\ge M-1`$. Since $`p_P\le Me/f\lt M-1`$, we have $`p_Z\lt0`$. In particular there has been a negative J step.

### Why the total $`A_0=M`$ is impossible here

In this case $`N=f+h`$, so the first drop cannot be negative J by (3). It is V at $`x=fn`$. At each turn of the arc let $`m`$ be the I length so far in units of $`b`$, and $`S`$ the **signed** J length so far in units of $`fb`$. Thus $`\kappa=m-eS`$ and $`p\ge S`$. We cannot have $`S\ge1`$, since then $`\kappa\le N-e=d+h\lt2d`$ and $`y=e\kappa-bp\lt0`$. It follows that after the first I run the arc stays at $`x\ge fn`$. At every return to this line, which is a minimum of the piecewise linear coordinate $`x`$, we have $`m=n`$ and $`S=0`$.

The groups in the suffix are at $`x\ge x_Z\gt fn`$. The strict inequality holds because the unskipped negative J step into Z increases $`x`$. All V runs at $`x=fn`$ together have at least one unit, so $`D=M-1`$ and all V runs outside the suffix occur on $`x=fn`$, with total exactly one unit. In particular

```math
\nu_P\ge n+e(M-1)\gt f^2n/b. \tag{4}
```

The last inequality follows from $`en/b\le eM/(e+f)\lt M-1`$. No part after P reaches this line, since even height zero on it has $`\nu=f^2n/b`$.

We show that there is no return to $`x=fn`$. Any return before P must be in a skipped gap, by the strict increase of $`x`$ between groups. No skipped gap can contain I. Its I total would be a multiple of $`e`$ by equality of $`\kappa`$ at the ends and integrality of the J steps. But the remaining I budget is $`N-n\lt e`$. Hence the return must include a V run on $`x=fn`$. The only available V runs in skipped gaps are on this line. Since two consecutive J steps cannot reverse each other, any such gap has just one V run.

At the first such return the gap is therefore of the form positive J, a V run on $`x=fn`$, negative J. Here the total used on this line is one unit and the original run used a positive part of it. The two J lengths in the gap are equal, say $`fbs`$. The line $`X`$ from which the gap starts is reached by a negative J of this same length immediately after the original V run. Indeed no I has occurred since the initial run, and all the V runs off $`x=fn`$ belong to the suffix, with no unskipped J between its groups. Thus we are in the first of those groups. If the original V run has $`t_0`$ units, $`0\lt t_0\lt1`$, positivity of the left height after that negative J gives

```math
s\le t_0+e(n+et_0)/b\lt 1+e\lt f,
```

using $`n+e\le 2f-\sigma\lt b`$.

Now look at the part of the left wing between the skipped trip and the vertical line $`x=X`$. In the left chart this is a parallelogram. The two vertical sides have height $`bs`$. The other two sides are parallel K diagonals. On the gap line there are $`l`$ whole K sides on the west bank. On the opposite line there are equally many since the V run there has convex left-wing corners at both ends. We have $`1\le l\lt f`$ because that V run has physical length $`lb`$ and is only part of the one unit on $`x=fn`$.

This parallelogram has horizontal width $`el\lt ef`$. Its boundary is made of tile sides. Interior diagonals in it pair exactly by length from the ends of their straight pieces, as the two sloping boundary edges already consist of whole K diagonals. Remove the triangle strips on those two edges. Each horizontal slice of the remaining rectangles off the vertices has total length divisible by $`e`$, because the two resulting stairs step horizontally by $`e`$ and the width is $`el`$. Consequently the number of width-$`f`$ rectangles in such a slice is a multiple of $`e`$, and must be zero by the width bound. Only K tiles occur. The vertical height $`bs`$ must be divisible by $`f`$, contrary to $`0\lt s\lt f`$.

This proves that the initial line is not revisited. Its sole V run has length $`fb`$. The column just to its right in the right chart, above OB, now gives $`en-b\in\langle e,f\rangle`$. Indeed $`fn\lt Mb`$, the next step ascends, and every later part after this step stays strictly to the right of the line. All interior right-wing diagonals pair, so the column argument used in (3) applies. This contradicts $`n\le f+h`$.

### The remaining case $`D=A_0=M-1`$

All V runs are accounted for by this suffix. There is no earlier group, and P is Q since the last step must be V. Before the first V there is at least one negative J step, as $`p_Z\lt0`$. Hence the first drop is negative J, giving $`n\ge f+d`$ by (3). With $`N=2f-\sigma`$, the remaining I budget is at most $`e-\sigma`$. In particular $`\sum_i n_i\lt e`$. No skipped gap is possible. It could contain no V, and its I length would have to be a multiple of $`e`$ as above. A gap consisting only of J would retrace the arc.

If $`r=1`$, the sole V ends at Q, so both endpoint residues $`fu\bmod e`$ are zero. The total $`s`$ of negative J units satisfies $`bs\le eN`$ by the left height just before this V run. Thus $`s\lt e`$ since $`N\lt2f\lt b`$. Apply the residue balance from [the first proof](README.md), reversing the sign of each J term. At a nonzero residue only negative J runs can contribute, so their total number of units is divisible by $`e`$. Hence all J runs have residue zero. The I run from the last one to the sole V, if present, has length in units divisible by $`e`$. The strict bound just proved gives $`n_1=0`$, completing the budget argument.

## How a change of tile type is passed back

For each group let $`P_i=(X_i,Y_i)`$ be the top of its first run, and let $`U_i`$ be the bottom of its last run. Put $`U_0=Z`$. We count vertical sides on the west banks of the runs, omitting the gaps. We may also include a consecutive vertical extension of the skeleton below $`U_i`$ if specified. Such an extension will always have a horizontal edge going west at its lower end. Thus on the west of the combined list of runs and extension, we count whole R and G sides. The top of every run is a convex right-wing corner. So is its bottom unless it leads to an increasing step in $`x`$, in which case the extension provides the rest of any cut side.

**Row rule.** Suppose $`n_i\gt0`$. Consider the west bank starting at $`P_i`$. Stop at the top of its first G side, or at the end of the first run if that comes first and the arc turns there to positive J. We apply this rule only when one of these events occurs, including the possibility of a G side in the extension of a single run. Let $`a`$ be the number of R sides before the stop. Suppose $`\min(a,n_i)\lt e`$.

Then $`a\ge n_i`$, and for some $`0\le j\le a-n_i`$ the horizontal skeleton extends west past $`U_{i-1}-(0,je)`$. In addition, there are $`j`$ vertical R sides from $`U_{i-1}`$ down to the crossing, on the east bank of that line. When $`j=0`$ this is an empty list.

Here are details of the rule. At the top, the sector between the incoming southwest diagonal and the downward vertical forces one R tile. A G diagonal in that sector would leave the angle between the diagonals without an axis ray. At depth $`le`$ below $`P_i`$, continue the forced rows until the first horizontal extension to the left. Their bottom chord then has $`\min(l,n_i)`$ consecutive R sides ending at $`X_i`$. For $`l\lt n_i`$ it is stopped on the left by the incoming diagonal. For $`l\ge n_i`$ test whether it extends past the line through $`U_{i-1}`$.

Here is a precise clearance check for the rows. At each interior $`\nu`$, the right wing extends from OB to the arc along the slice of constant $`\nu`$, on the smaller-$`x`$ side of the arc. On a slice containing a J step, use the smaller of the two endpoint $`x`$ values as the end of the common interior. A point vertically below an incoming diagonal has larger $`\nu`$ than the point of the same $`x`$ on that diagonal. At a fixed height of a row the open chord also has strictly smaller $`\nu`$ than its right endpoint since $`\nu=(fx-ey)/b`$. Thus before and up to a stop on the first run, the chord is interior. The arc from the incoming diagonal to that stop lies to the right of the chord point at its $`\nu`$. The horizontal axis is below the rows, since the stops on the arc are above it.

For a stop inside an extension, we maintain the following additional fact. After leaving the bottom of the extended run, the arc stays strictly to the east of the vertical line in question up to the $`\nu`$ of the crossing at the bottom of the extension. This gives the same clearance for the extended rows. To verify the fact as the argument moves backwards, observe that a new crossing on the preceding line is strictly to the left of, and no lower than, the current stop. It has strictly smaller $`\nu`$. From $`U_{i-1}`$ to this $`\nu`$ the arc first follows I to the east and then, if necessary, goes down the current line or stays to its east by the maintained fact. The assertion starts at the last group, which needs no extension.

The lower bank of the chord ends on the right at the descending vertical, even if a horizontal edge also starts to the east. At a stop by a turn to positive J it ends there because the wing turns back west. If there is no extension to the left, the chord of length $`mf`$, $`m=\min(l,n_i)\lt e`$, has a lower bank of whole sides. All must have length $`f`$, by coprimality. The tiles below have vertical legs down from the left endpoints of these horizontal sides. At each of the $`m`$ right endpoints the sector down to the next vertical forces an R tile, including at the rightmost endpoint. When $`l\lt n_i`$, one more R tile is forced at the leftmost endpoint by the incoming diagonal. This gives $`\min(l+1,n_i)`$ sides in the next row. Once the full width is reached the leftmost downward leg is on the line through $`U_{i-1}`$, giving the claimed east-bank sides.

At $`l=a`$ the same argument would prohibit a first G side at the right end. In the other stopping case the first G diagonal on positive J requires a horizontal G side of length $`e`$ ending there on the lower bank, also impossible. Thus the left extension has occurred by this depth, necessarily at $`l=n_i+j`$.

We also need a steeper version. Whenever a selected run is reached by negative J, at least $`f`$ G diagonals lead into it. The west bank starts with G and cannot switch to R before $`f`$ G sides. The sector between the steeper southwest diagonal and the downward vertical admits only G. At depth $`lf`$ with $`l\lt f`$ the chord of length $`le`$ is still stopped by that diagonal, so the opposite bank must consist of sides of length $`e`$. The same row induction applies. For a run after a skipped gap the incoming negative J lies on the actual boundary. The part of the strip immediately below it is free down to the required stop. Indeed along any vertical there the $`\nu`$ coordinate increases downwards, so earlier points cannot re-enter below that diagonal. Later points are excluded just as for the I run.

## Contradiction

The last group has $`t_r`$ integral. The numbers $`m,q`$ of R and G west-bank sides there satisfy

```math
em+fq=bt_r,\qquad m=dt_r+f\ell,\qquad q=dt_r-e\ell
```

for an integer $`\ell`$. By the budget, $`dt_r\le d(M-1)=e+h\lt f`$. Thus $`\ell\ge0`$ and $`q\lt f`$. Also $`q\gt0`$ since $`dt_r`$ is positive and cannot equal $`e`$ by coprimality of $`e,d`$ and $`d\ge2`$. If $`n_r=0`$, all runs in this group start after negative J. The steeper row rule and $`q\lt f`$ force all sides to be G. That gives $`m=0`$, impossible. Thus $`n_r\gt0`$. The budget then gives $`t_r\le M-2`$ and hence $`\ell=0`$. In particular $`m=dt_r`$.

We move backwards. At index $`i`$ we have an integral suffix $`t_i,\ldots,t_r`$ and west banks for group $`i`$, possibly with an extension, containing both types. They have fewer than $`f`$ G sides and at most $`d(t_i+\cdots+t_r)`$ R sides. As just seen this holds for $`i=r`$. If $`n_i=0`$, the steeper row rule contradicts these counts since every selected run in the group starts after negative J.

If $`n_i\gt0`$, use the row rule at the first run of the group. There is a stop of the indicated kind. Either the first G occurs in this part, or this run ends by turning to positive J for a skipped gap. We have $`a\le d(t_i+\cdots+t_r)`$. If the sum in parentheses is at most $`M-2`$, then $`a\lt e`$. Otherwise the budget gives $`n_i\lt e`$. Thus the rule gives a crossing.

When $`i\gt1`$ the crossing extends the preceding group's vertical skeleton down by $`je`$. Its west banks, now including the extension, have counts satisfying

```math
em+fq=bt_{i-1}+ej.
```

In particular $`bt_{i-1}`$ is integral, so $`t_{i-1}`$ is integral because $`ft_{i-1}`$ is integral. Apply the budget to the longer suffix. It gives $`t_{i-1}\le M-2`$ and

```math
dt_{i-1}+j\le d(t_{i-1}+\cdots+t_r)\le d(M-1)\lt f.
```

The solutions are $`m=dt_{i-1}+j+f\ell`$, $`q=dt_{i-1}-e\ell`$. Since $`dt_{i-1}\lt e`$, the two bounds force $`\ell=0`$. This gives exactly the assertions needed for the next iteration.

Finally use the rule at $`i=1`$ with $`n_1\gt0`$. If Z is O, the required crossing is at height at most zero. All our stopping points and crossings are at positive height since they lie on interior runs, at Q, or at the height of an earlier forced row. Otherwise Z ends a negative J run. A crossing at Z itself is impossible since the incoming diagonal rises from the southwest and the wing lies below it. At a crossing $`je`$ lower with $`j\gt0`$, the east-bank sides supply a vertical segment with whole west-bank sides starting with G at Z. From $`em+fq=ej`$ we get $`f`$-length sides in a positive multiple of $`e`$, so $`j\ge f`$. But $`j\le a\le d(M-1)\lt f`$. This proves the theorem.

This is a written research proof without independent review or Lean verification. The direction and separating-arc assumptions remain essential to the argument.
