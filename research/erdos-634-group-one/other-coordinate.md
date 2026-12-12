# Reversals in the base coordinate

This is a second restricted nonexistence theorem for [the W problem](README.md). We use the same directions, four tile types, targets and arithmetic range (1). In the first theorem the interface could double back in $`u`$. Here it can double back in $`v`$. A new difficulty is that the signed lengths can cancel. The proof uses a row of tiles at one turn to force a long run of tiles at an earlier turn.

**Theorem.** Again suppose a simple arc from O to Q separates the L,K wing adjoining A from the R,G wing adjoining B, with Q strictly inside the base and the rest of the arc except O interior to the target. Under (1) no such tiling exists if

* $`u`$ never increases along the arc, and
* each V run has length divisible by $`fb`$.

The second hypothesis is automatic if each V line supports at most one run, by the signed length argument below. Many visits to the same line are also allowed. No monotonicity of $`v`$ is assumed.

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

We use one consequence of the individual length conditions. In each chart all the diagonal sides either pair off exactly to form rectangles or lie wholly on the boundary of the wing. This was proved for I by alignment. For G on a J line or K on a V line, restrict attention to the sides of that one type. Both banks consist of intervals tiled in lengths $`b`$ in physical units. Their indicators differ exactly on the interface runs. In each connected component of the union of the two banks, scan from one end. Where just one bank is present, the interval has length divisible by $`b`$. Where both are present, any offset could only come from such a preceding interval, hence vanishes. More explicitly, on a J line one bank contains the other and the deleted interval has length divisible by $`b`$. On a V line one bank again contains the other and all the deleted intervals have length divisible by $`b`$. Thus the subdivision into lengths $`b`$ agrees on the common part. The outer base also consists of whole sides.

The arc starts with I by the wedge at O. It ends with V. It cannot end in a J direction on the base, and an I arrival followed by the positive J direction along QB would leave a right-wing sector between two southwest diagonal rays with no axis ray. By the same argument I cannot turn directly to positive J anywhere.

Let $`A_0`$ be the total of the V lengths divided by $`fb`$, and $`N`$ the total of the I lengths divided by $`b`$. They are positive integers with

```math
N+eA_0=Mf.
```

Put $`h=Md-f`$ and $`\sigma=d-h`$. We have $`1\le h\le d-1`$ and $`e=(M-2)d+\sigma`$. At the end of the first I run of length $`nb`$, a V or negative J step follows. In one of the two charts the height must drop by at least $`b`$. Hence $`en\ge b`$, so $`n\gt 2d`$. Since $`Mf-e(M+1)=d+h\lt2d`$, it follows that $`A_0\le M`$.

## The first turn to positive J

Stop at P where the arc first turns into positive J, counting QB as such a step if necessary. Up to P, $`x`$ is nondecreasing. The last step into P is a V run. Start at Z, the end of the last negative J step before P, or at O if none. From Z to P we see only I and V. List this section as

```math
I^{n_1}V^{t_1} I^{n_2}V^{t_2}\cdots I^{n_r}V^{t_r},
\qquad D=t_1+\cdots+t_r.
```

These are run lengths in the units of the table. All exponents are positive integers except that $`n_1`$ may be zero when Z is not O.

**Budget.** We claim

* $`D\le M-1`$.
* If $`D=M-1`$, then $`\sum_i n_i\lt e`$. In this case, if there is just one V run in the section, then $`n_1=0`$.

To see this, the maximum $`p`$ in the target is at B and equals $`Me/f\lt M-1`$. So $`D\ge M-1`$ requires $`p_Z\le-1`$. We first exclude $`A_0=M`$ in this situation. Otherwise $`N=f+h`$, so the first I run has $`n\le f+h`$.

Suppose the first step after that I run is a negative J run of $`s`$ units. The remaining height in the left chart is $`en-bs`$. This belongs to the semigroup $`\langle e,f\rangle`$. Indeed take a column just to the right of the step, from the horizontal axis up to the new ascending edge. By monotonicity in $`x'`$ this column stays in the left wing. Paired rectangles supply heights $`e,f`$. The only boundary half-rectangle meeting the column is the one starting the new edge, whose bottom is at height $`en-bs`$. Thus the claim holds. Here and below columns may be taken sufficiently close to the specified line and off the finitely many vertical edges.

If instead the first step is a V run of $`s`$ units, the same statement holds in the right chart. We check why the column just to the right of $`x=fn`$ cannot be cut by a later return of the arc. Up to P the boundary is nondecreasing in $`x`$, and at that particular $`x`$ even height zero has

```math
\nu=f^2n/b\lt n+e(M-1)\le \nu_P.
```

Indeed $`en/b\le eM/(e+f)\lt M-1`$ since $`n\le f+h=Md`$. This strict inequality persists for nearby columns. Later points have $`\nu\ge\nu_P`$. The column is over OB since $`fn\lt Mb`$. Thus we may again read off the height $`en-bs`$ from whole rectangles below the first ascending diagonal after the drop.

But $`en-bs=e(n+es)-f^2s`$ belongs to $`\langle e,f\rangle`$ only if

```math
n+es\ge f\lceil fs/e\rceil,\qquad
n\ge ds+f\lceil ds/e\rceil\ge d+f.
```

Indeed in a representation by $`e`$ and $`f`$, the coefficient of $`e`$ must be $`n+es-fj`$ with $`ej\ge fs`$. This contradicts $`n\le f+h`$.

It remains to consider $`D=A_0=M-1`$. In this case every V run occurs in the listed section. Since the last arc step must be V, P is Q. All J steps before P are negative and precede the listed section. There is at least one. The first drop is a negative J step, so the same left-column argument gives $`n\ge f+d`$. Now $`N=Mf-e(M-1)=2f-\sigma`$, and

```math
\sum_i n_i\le N-n\le e-\sigma\lt e.
```

Suppose $`r=1`$. The sole V run ends at Q. Its endpoint residues $`fu\bmod e`$ are zero. The total number $`s`$ of negative J units satisfies $`bs\le eN`$ by the left height just before the V run. Thus $`s\lt e`$ since $`N\lt 2f\lt b`$. Apply the residue balance from [the first proof](README.md), reversing the sign of each J term. At a nonzero residue only negative J runs can contribute, and their number of units is a multiple of $`e`$. Hence all J runs have residue zero. The I run from the last one to the sole V, if present, has length in units divisible by $`e`$. The strict bound just proved gives $`n_1=0`$, completing the budget argument.

## How a change of tile type is passed back

Work in the right chart. Denote the top and bottom of the $`i`$-th V run of the listed section by

```math
P_i=(X_i,Y_i),\qquad U_i=(X_i,Y_i-bt_i).
```

Put $`U_0=Z`$. The incoming I run, when present, joins $`U_{i-1}`$ to $`P_i`$. We will use the part of the right wing under the ascending edges, cut off below at height $`y_P`$. No later part of the arc can cut back into it. In fact

```math
\nu=(fx-ey)/b\lt \nu_P
```

whenever $`x\lt x_P`$ and $`y\ge y_P`$. Before P the boundary is monotone in $`x`$. Thus below an incoming I run, every horizontal chord in this range is interior until it reaches the boundary or a specified vertical line. Its left end on the I run has the left wing immediately beyond it.

Call the smaller-slope triangles R and the steeper ones G, as before. We use vertical segments of skeleton descending from $`P_i`$, possibly extending below $`U_i`$, but only down to height $`y_P`$ or higher. Their west banks are inside the right wing and are read from top to bottom.

**Row rule.** Suppose $`n_i\gt0`$ and such a west bank starts with $`a`$ R sides followed by a G side. Suppose also $`\min(a,n_i)\lt e`$. Then $`a\ge n_i`$. For some $`j`$ with $`0\le j\le a-n_i`$ a horizontal skeleton segment continues to the left past $`U_{i-1}-(0,je)`$. Its arrival from the right has the following additional property. From $`U_{i-1}`$ down to this crossing there are $`j`$ vertical R sides on the east bank. When $`j=0`$ this is an empty list.

Here is the proof. At the top a single R corner fits the sector between the incoming southwest diagonal and the downward vertical. A G diagonal would leave a sector between the diagonals without an axis ray. At depth $`le`$ below $`P_i`$, continue the forced rows until the first horizontal extension to the left. The bottom chord then has $`\min(l,n_i)`$ consecutive R sides, ending at $`X_i`$. For $`l\lt n_i`$ it is stopped on the left by the incoming diagonal. For $`l\ge n_i`$ test whether it extends past the line through $`U_{i-1}`$. It is stopped on the right by the continuing west bank, including at the top of the first G side if $`l=a`$.

For detail, at the right endpoint the vertical skeleton continues both above and below, so the lower bank to the **west** ends there even if a horizontal edge also starts to the east. If there is no extension on the left, the chord of length $`mf`$, $`m=\min(l,n_i)\lt e`$, has a lower bank of whole sides. All must have length $`f`$, by coprimality. The tiles below have vertical legs down from the left endpoints of these horizontal sides. At each of the $`m`$ right endpoints the sector down to the next vertical is just the sector at the top, forcing an R tile. This includes the rightmost endpoint. When $`l\lt n_i`$, one more R tile is forced at the leftmost endpoint by the incoming diagonal. The next row therefore has $`\min(l+1,n_i)`$ sides. Once the full width is reached, the leftmost downward leg is on the line through $`U_{i-1}`$. It supplies the claimed succession of east-bank sides. This induction only uses the region down to the next row or the sector at the first G side. A putative next row at $`l=a`$ contradicts that G side at its top. Hence there must have been an extension, necessarily at $`l=n_i+j`$ as asserted.

We also need the version starting at a steeper diagonal. If $`n_1=0`$, the negative J run ending at Z has at least $`f`$ G diagonals. A west bank descending from Z must start with G and cannot switch to R before $`f`$ G sides. In this case the sector between the steeper diagonal and the downward vertical admits only G. At depth $`lf`$ with $`l\lt f`$, the chord has length $`le`$ and is still stopped by that diagonal. Its opposite sides must all have length $`e`$. The same row induction proves the assertion.

## Contradiction

The segment from $`P_r`$ to P is partitioned on its west bank into whole vertical sides. At both ends the wing has a convex corner, so no side passes through an endpoint. If it has $`m`$ R and $`q`$ G sides then

```math
em+fq=bt_r,\qquad m=dt_r+f\ell,\qquad q=dt_r-e\ell
```

for an integer $`\ell`$. Since $`dt_r\le d(M-1)=e+h\lt f`$, we have $`\ell\ge0`$ and $`q\lt f`$. Also $`q\gt0`$ since $`dt_r`$ is positive and cannot equal $`e`$ by coprimality of $`e,d`$ and $`d\ge 2`$. If $`n_r=0`$ then $`r=1`$ and the bank starts with G, so the steeper version of the row rule forces all sides to be G. This would give $`m=0`$, impossible. When $`n_r\gt0`$, the budget implies $`t_r\le M-2`$, so $`dt_r\lt e`$. Thus $`\ell=0`$. There is a first G side, with $`a_r\le dt_r`$ R sides before it.

We now move backwards. At index $`i`$ we have a west bank from $`P_i`$ reaching a first G side after

```math
a_i\le d(t_i+\cdots+t_r)
```

R sides. In fact the segment carrying this first G side lies at or above height $`y_P`$. If $`n_i\gt0`$, the row rule applies. For $`D\le M-2`$ we have $`a_i\lt e`$, while for $`D=M-1`$ we have $`n_i\lt e`$.

If $`i\gt1`$, follow the vertical skeleton from $`P_{i-1}`$ to the crossing supplied by the rule. Its first part is the preceding V run, and the rest has the $`j`$ east-bank sides. The west bank consists of whole R and G sides. It starts at a convex turn and ends at a horizontal edge going west. Its counts satisfy

```math
em+fq=bt_{i-1}+ej,\qquad
m=dt_{i-1}+j+f\ell,\qquad q=dt_{i-1}-e\ell.
```

Here $`t_{i-1}\le M-2`$ because there is at least one later V run. Consequently $`\ell\le0`$. But $`dt_{i-1}+j\le dD\lt f`$, so $`\ell=0`$. There are G sides, with at most $`dt_{i-1}+j\le d(t_{i-1}+\cdots+t_r)`$ R sides before the first. This propagates the assertion. If $`n_{i-1}=0`$, the steeper version already gives a contradiction since the west bank contains both types and fewer than $`f`$ G sides.

It remains to use the row rule at $`i=1`$ with $`n_1\gt0`$. If Z is O, the required crossing is at height at most zero, below $`y_P\gt0`$. Otherwise Z ends a negative J run of at least $`f`$ diagonals. A crossing at Z itself is impossible since the incoming diagonal rises from the southwest and the wing lies below it. At a crossing $`je`$ lower, $`j\gt0`$, the east-bank sides supply a vertical segment with whole west-bank sides starting with G at Z. From $`em+fq=ej`$ we get $`f`$-length sides in a positive multiple of $`e`$, so $`j\ge f`$. But $`j\le a_1\le dD\lt f`$. This contradiction proves the theorem.

## Scope

This proof uses only the stated four orientations, the single separating arc and the hypotheses of this theorem. In particular the individual V lengths were used in the column and row arguments. Signed length alone gives only their sum on a line. The proof makes no inference that every tiling admits these restrictions. It is a written research argument with no independent review or Lean verification.
