# Testing whether a conjugate angle produces another packing

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This tests the [common conjugate framework](two-crystal-galois-rigidity.md), rather than assuming preserved active row lengths imply preserved slack.

Use the earlier two-orientation notation $`t,t^\star,z,w,A,k,q`$, with $`t\notin\mathbb Q(\sqrt{-3})`$. Let $`H=|A|^2`$, $`\Delta=3(4H-k^2)>0`$, and $`B=w\bar z`$. Fix the labeling $`t_\pm=(k\pm i\sqrt{4H-k^2})/(2A)`$. For each pair there are explicitly integral $`a,b`$ such that
```math
  2H|z+t_\pm w|^2 = a\mp b\sqrt{\Delta},\qquad
  a=2H(|z|^2+|w|^2)+2k\Re(B\bar A),\quad
  b=2\Im(B\bar A)/\sqrt3 .
```
This follows by substitution. Both parts of $`a,b`$ are integral since $`B\bar A`$ is triangular-lattice valued. Every comparison with a rational limit whose product with $`2H`$ is integral reduces to signs and a single comparison of integer squares. When the reference diameter product lies on $`\mathbb Q A`$, its $`b=0`$, and that diameter has the same value at both angles.

Two useful certification shortcuts in that case:

* Changing the angle changes any pair's length by at most $`\delta q`$, where $`\delta=|t^\star-t|`$. The active lengths are preserved, and pairs with original lengths in $`[1+\delta q,D-\delta q]`$ need no check. Check the remaining slack pairs by the exact integer rule above, or replace $`q`$ by the particular $`|w|`$ for a sharper test.
* If $`S=\sum_{x<y}b_{xy}\ne0`$, the two placements have different sums of squared distances, so they are not congruent even after relabeling. Compute this without enumerating pairs if desired: the sum of the products $`w_{xy}\overline{z_{xy}}`$ is $`n\sum_x w_x\overline{z_x}-(\sum_x w_x)\overline{\sum_x z_x}`$, by expanding differences from the formal root coordinates. If the original packing is an exact optimizer and the conjugate passes the slack check, this certifies a second incongruent optimizer.

## Exact controls at $`t=i`$, with conjugate $`-i`$

Here a point list entry $`(a,b,c,d)`$ denotes $`a+b\zeta+i(c+d\zeta)`$, with the same tuple used at $`-i`$. For any difference tuple the two squared distances, multiplied by four, are exactly
```math
   U\pm V\sqrt3,\qquad
   U=(2a+b)^2+(2c+d)^2+3(b^2+d^2),\quad V=4(bc-ad).
```
In the controls below the original value uses $`+`$. The lists were found by growing unit-contact trees, then checking every pair exactly, including all previously slack pairs.

**Failure of the conjugate.** Use the seven tuples
```math
(0,0,0,0),\ (0,0,0,1),\ (0,0,0,-1),\ (0,0,0,2),
\ (0,-1,0,2),\ (0,0,-1,-1),\ (0,1,0,-1).
```
Index from zero. The pairs $`01,02,13,25,26,34`$ form a tree of unit edges, each a step in one of the two orientations. The maximum squared distance is $`13`$, attained at $`35`$ and $`46`$; the products $`B`$ of these two pairs are distinct real numbers, so their equality enforces $`\Re(t)=0`$ with nonzero angular derivative at $`i`$. Every pair except $`45`$ and $`56`$ has $`V=0`$, with $`4\le U\le52`$. Pair $`45`$ has $`(U,V)=(56,-4)`$, and pair $`56`$ has $`(U,V)=(8,4)`$; both fit the original constraints. At the conjugate angle $`45`$ exceeds the old diameter, and $`56`$ has squared length $`2-\sqrt3<1`$. This example already has equal, preserved active diameters, and all active units are preserved. It defeats the inference from active constraints alone. It is not an exact optimizer: the regular unit hexagon and its center have diameter two.

**A genuine conjugate packing twin at a nonoptimal diameter.** Use the eight tuples
```math
(0,0,0,0),\ (0,1,0,0),\ (0,0,0,1),\ (0,0,0,-1),
\ (0,2,0,0),\ (0,1,0,1),\ (-1,3,0,0),\ (0,3,0,0).
```
The spanning contacts $`01,02,03,14,15,46,47`$ again use both orientations. The maximizers $`27,37`$ have $`(U,V)=(40,0)`$ and different real products $`B`$. The only nonzero $`V`$'s occur at $`26,36,56`$, respectively $`(32,-4),(32,4),(16,-4)`$, all within the bounds at both angles. The other pairs have $`4\le U\le40`$ and $`V=0`$. Thus both placements have diameter $`\sqrt{10}`$ and are unit-separated. The sum of $`V`$'s is $`-4`$, so their sums of squared lengths differ and the packings are incongruent. Neither is an optimizer: eight points of a $`3\times3`$ unit square grid already have diameter at most $`\sqrt8`$.

The controls leave the substantive question: can exact optimality, rather than the algebraic active equations, force the conjugate slack test to pass often enough? No assertion about that is made here.
