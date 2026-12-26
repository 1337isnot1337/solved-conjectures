# Sign changes at original sockets of an unbalanced six-shore

Assign signs $`U,W`$ to the vertices of a cubic six-port fragment $`H`$ with $`|U|-|W|=2d>0`$. Write $`u`$ for the number of original sockets at $`U`$. Cut all $`m`$ monochromatic internal edges to form a bipartite fragment $`F`$. Changing signs at $`d`$ original majority socket owners can retain a positive fraction of every exterior's flows. For $`d=1,u=6`$ even one specified owner suffices under the matching condition below. For $`d=2,u=6`$, changes at pairs retain at least $`5/7`$. The fractions are independent of $`m`$.

## Excision and the projected matching condition

Choose $`d`$ original $`U`$ socket owners. Each must own just its original socket and have two distinct internal $`W`$ neighbors which own no socket of $`F`$. Assume these three-vertex stars are disjoint and no edge joins different stars. Delete the stars from $`F`$, retaining as new sockets in the residual bipartite fragment $`J`$ the four edges per star that led from the removed $`W`$ neighbors to the remaining $`U`$ vertices.

The two colors of $`F`$ have $`m+3+3d`$ and $`m+3-3d`$ sockets by the cubic degree sum. Excision removes $`d`$ original $`U`$ sockets and creates $`4d`$ others at $`U`$. Thus $`J`$ has $`m+3+6d`$ and $`m+3-3d`$ sockets and its socket matroid has rank $`R=m+3`$. The matching condition is that its restriction to the $`6-d+2m`$ surviving original and defect sockets is uniform of rank $`R`$. All $`4d`$ remaining sockets can then be unused in both matching layers, each sending $`+3`$ outward from $`J`$. [The socket matroid and its physical bases](AN-EXACT-SOCKET-MATROID-FOR-CHOOSING-FIVE-FLOW-BANKS.md).

Change the sign of each chosen socket owner to $`W`$. Scale the six old outward residues by a common $`\lambda\in\mathbb F_5^\times`$. After division by the revised native sign, require normalized currents $`j\in\{3,1,-1\}`$. Set $`z=(3-j)/2`$ and record $`w=z`$ at $`U`$, $`w=2-z`$ at $`W`$. Under the projected matching hypothesis the two load conditions for extension are
```math
    z_i=0\ \text{at every chosen socket},\qquad
    \sum_{\text{six old sockets}}w_i=3+u-d .
```
Indeed, if $`t`$ defect edges lie at $`U`$, then $`u+2t=m+3+3d`$. Give the two halves of every defect loads $`z=1,2`$, producing opposite currents. Their total recorded load is $`3t+(m-t)`$. The unexcised old sockets supply $`3+u-3d`$ units since each chosen socket records two. The resulting total on the retained columns is $`2(m+3)=2R`$. Insert every doubled coordinate in both matching bases and split the singles equally. The uniform restriction realizes both bases. The restored $`W`$ neighbors each send $`-3,-3`$ to $`J`$ and $`+1`$ toward their original socket owner. That owner sends $`-1,-1`$ to these neighbors and $`-3`$ at its old socket. At all three restored vertices the integer divergence is $`-5`$. Reversing the scaling recovers the prescribed boundary.

## Nonnegative exterior mass

Fix $`k`$ candidate original majority sockets. For every $`d`$-subset assume the corresponding excision is available and its projected matching condition holds. Taking the union of the guaranteed words gives these fractions of exterior flows with nonzero boundary. Each exterior flow counts once regardless of its number of lifts.

| Original majority sockets $`u`$ | Sign changes $`d`$ | Candidate sockets $`k`$ | Guaranteed fraction |
| ---: | ---: | ---: | ---: |
| 4 | 1 | 3 | $`1/12`$ |
| 4 | 1 | 4 | $`1/2`$ |
| 5 | 1 | 2 | $`1/6`$ |
| 5 | 1 | 5 | $`1/2`$ |
| 6 | 1 | 1 | $`1/7`$ |
| 6 | 1 | 6 | $`3/4`$ |
| 6 | 2 | 6 | $`5/7`$ |

The [rational certificate](verify_near_bipartite_six_shore.py) averages over the scalar action and separate permutations of the candidate, other majority and minority ports. For each row it checks a nonnegative dual identity proving the fraction and a nonnegative abstract partition response attaining equality for the specified word set. In the fifth row the guaranteed rows have rank three in a four-dimensional response space. In the last row they have rank two in a three-dimensional space. Positivity of the mass holds at both strict rank losses. Every closed network assembled from fragments satisfying a row has a five-flow by successively inserting them into a six-regular Eulerian quotient. [The exterior mass and product inequality](A-POSITIVE-FRACTION-OF-EXTERIOR-FLOWS-EXTENDS-ACROSS-A-NEAR-BIPARTITE-SIX-SHORE.md#contraction-of-arbitrarily-many-fragments).

## A two-deletion shore of either balance

Let $`H`$ be an inclusion-minimal cyclic six-shore of a smallest bridgeless cubic graph without a five-flow, and suppose deleting two internal edges makes $`H`$ bipartite. Choose a resulting signing. Both deleted edges are monochromatic since one alone cannot bipartize $`H`$. Suppose the ten old and new socket owners in $`F`$ are at pairwise internal distance at least five. Then a cyclic physical bond of width seven through twelve splits $`H`$ into two parts each containing a cycle, with one whole bank strictly inside $`H`$. [One-deletion exclusion](ONE-DELETION-CANNOT-BIPARTIZE-A-CYCLIC-SIX-SHORE.md).

If the signing is balanced, the [balanced two-defect reduction](BALANCED-SIX-SHORES-WITH-SEVERAL-BIPARTIZING-EDGES.md#two-cut-edges) already gives width at most ten or eleven. Otherwise reverse the signs to have positive excess at $`U`$. There are ten sockets and the excess of $`U`$ sockets over $`W`$ sockets is $`6d`$, so $`d=1`$. There are eight $`U`$ sockets. Thus $`u+2t=8`$ gives $`u=4`$ or $`6`$ according as two defects or one defect lie in $`U`$.

Every original $`U`$ socket allows the star excision. All thirteen socket owners of its residual graph $`J`$ are at pairwise distance at least three in $`J`$. Each new owner originally lay at distance two from the excised owner. Any other surviving socket was at distance at least five from that owner. Between two new owners there is a path of length two or four through removed vertices in $`H`$. A second path of length at most two in $`J`$, or coincidence of two new owners, would contradict girth at least eleven, using simplicity for the two edges at the same removed neighbor. The surviving old and defect owners keep their original separation.

Every component of $`J`$ has minimum native degree at least two and contains a cycle. As a proper subset of the minimal cyclic six-shore it has physical width at least seven. The sum of these widths is at most thirteen, the number of residual sockets. Hence $`J`$ is connected.

The original opposite shore has a nonzero exterior response by pairing its six sockets to form a smaller bridgeless cubic graph. If $`u=6`$, every one of the six projected matroids must fail the rank-five uniformity condition by the single-candidate bound $`1/7`$. If $`u=4`$, at least two of the four must fail by the three-candidate bound $`1/12`$.

Fix any failed excision and prescribe a five-subset of the nine retained sockets which is not a basis. In the thirteen-socket graph this is a five-subset with zero requests at the new $`U`$ sockets. Choose a violating bank $`S`$. Let $`a,b`$ be its two socket counts, $`p,q`$ its numbers of internal exit edges at each color, and $`c=(a+2b+p+2q)/3`$ its capacity. If $`S`$ contains $`k'`$ requested sockets, its complement in the swapped colors has capacity $`8-a-b+c`$ and requested count $`8-a-b+k'`$. Passing first to a violating component and then to a dual violating component on its complement gives a violation with both banks connected. Neither bank can be a tree, since in a tree with at least two of the thirteen separated socket owners one can choose disjoint incident tree edges at all of them. [The connected-bank and tree arguments](BALANCED-SIX-SHORES-WITH-SEVERAL-BIPARTIZING-EDGES.md#a-cyclic-bond-forced-by-failure-of-uniformity).

Write $`g`$ for the number of excised-star arms on $`S`$. None is requested. The primal rank-five inequality sharpens to
```math
 p+2q\le 3\min(5,a+b-g)-(a+b-g)-b-g-3\le 7-b-g .
```
Attach the excised star to the opposite bank if that bank has an arm. When all arms lie on $`S`$, instead attach the star to $`S`$. Both native parts are then connected and the extra internal crossing cost is at most $`g`$. Writing $`\ell`$ for the number of crossing reinserted defect edges, the internal width in $`H`$ is at most $`7-b+\ell`$. The bank with fewer original sockets has at most three. Its complement joins the connected original exterior through at least three sockets, giving a physical cyclic bond with width at most $`12-b`$. The selected bank is a proper cyclic subset of $`H`$, hence has width at least seven.

When $`u=6`$, one defect is at $`W`$. If $`b=0`$ both its ends are on the other bank and $`\ell\le1`$. Thus the width is at most eleven for this profile.

When $`u=4`$, absence of a bond of width at most eleven forces equality throughout. In particular $`b=q=0`$, both defects cross, $`a-g=5`$, and every retained socket on $`S`$ is requested. There are just three old $`U`$ sockets besides the excised one, and the two crossing defect ends account for the other two retained labels on $`S`$. Moreover $`g<2`$. For $`g>2`$ attaching the star to $`S`$ costs only $`4-g<g`$. For $`g=2`$ the same choice has unchanged internal cost but leaves only the two old $`W`$ sockets on the opposite bank. Either would give a bond of width at most eleven. Consequently $`S`$ itself has three original sockets, the three $`U`$ sockets other than the excised one. With the star attached to the other bank all twelve boundary incidences at $`S`$ have native sign $`U`$. Both native banks are bipartite because both defect edges cross. Applying this conclusion at two distinct failed excisions yields crossing width-twelve shores. Their three-element traces on the old sockets overlap in two labels, each has a different third label, and both old $`W`$ sockets lie outside their union.

The two crossing shores satisfy the compatibility theorem for homogeneous transversal banks. It gives a strictly smaller cyclic split, so the final width is at most eleven in every profile. [Uncrossing the two physical shores](UNCROSSING-HOMOGENEOUS-TRANSVERSAL-BANKS-OF-A-SIX-SHORE.md).
