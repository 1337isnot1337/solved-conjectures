# An arbitrarily weak pinned defect strip can meet just two unit sides

Partial result and obstruction for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. The [one-side exclusion](no-single-unit-side-defect-exit.md) cannot be extended to two opposite unit-contact sides using near-lattice geometry and fixed-boundary pinning alone. The examples below are not full diameter minimizers.

Fix integers $`N\ge2`$, $`M\ge3`$, $`1\le k\le M-2`$. Write $`a=(1,0)`$, $`b=(\cos(\pi/3),\sin(\pi/3))`$, and $`b'=(\cos(\pi/3+\delta),\sin(\pi/3+\delta))`$ for any sufficiently small positive $`\delta`$. In the nominal lozenge-coordinate grid $`ia+jb`$, $`0\le i\le N,0\le j\le M`$, move the upper rows by a translation:
```math
             p_{ij}=ia+jb+\mathbf 1_{j\ge k+1}(b'-b).
```
The sitewise error is at most $`\delta`$, uniformly in the patch sizes. The resulting arrangement has these properties:

1. It is unit-separated, and every boundary step (on all four sides) is exactly unit.
2. Its non-equilateral fine triangles form precisely the strip of cells between rows $`k`$ and $`k+1`$. There is one defective component, meeting just the two opposite sides $`i=0,N`$. It has exactly $`N`$ stretched fine edges.
3. With all boundary vertices fixed, the only planar velocity satisfying the unit lower bounds to first order is zero. Consequently there is no other sufficiently nearby packing with those fixed boundary sites. This is a statement about the pinned patch, not global optimality.
4. The total stretch and location error can both tend to zero while the length of the strip tends to infinity.

## Distances and location of the defect

All horizontal edges are $`a`$ and all grid edges going one row up are $`b`$ except across the strip, where they are $`b'`$. Across the strip the nominal short-diagonal edge $`b-a`$ becomes $`b'-a`$, of length $`2\sin(\pi/6+\delta/2)>1`$. All other short diagonals remain unit. These are all the nominal nearest-neighbor pairs. A non-neighbor had length at least $`\sqrt3`$ and moves by at most $`|b'-b|\le\delta`$ as a difference of two displacements, so it cannot violate unit separation. The usual triangulation by nominal short diagonals stays embedded. The defective band is strictly between the top and bottom rows; all steps along both sides parallel to $`b`$, including the one crossing the strip on each side, have length one (as do all steps along the horizontal sides). Total stretch is $`N[2\sin(\pi/6+\delta/2)-1]=O(N\delta)`$. For $`N`$ growing, choose $`\delta=N^{-2}`$ to make it tend to zero. The area gain is $`N[\sin(\pi/3+\delta)-\sin(\pi/3)]>0`$ for small $`\delta`$, consistent with the portal argument.

## Pinning with a zero feasible velocity cone

Let $`v_{ij}`$ be feasible velocities, zero on the fixed boundary. On every unit horizontal edge the horizontal coordinate of the velocity is nondecreasing in $`i`$. The endpoints of each full row are pinned, so all horizontal velocity coordinates are zero. On a unit upward edge, the derivative inequality now reads $`b_{j,y} (v_{i,j+1,y}-v_{ij,y})\ge0`$, where $`b_{j,y}>0`$ is the vertical component of $`b`$ or $`b'`$. Thus the vertical velocity coordinate is nondecreasing along every full column, whose endpoints are again fixed. It too is identically zero. Any sequence of distinct pinned feasible placements tending to this one would, on normalizing their displacements and passing to a limit, give a nonzero feasible first-order velocity, so the patch is locally isolated with its boundary fixed.

As a check, direct pairwise enumeration of $`N=11,M=8,k=3,\delta=1/500`$ gives 108 sites, no separation violation within floating-point tolerance, and exactly 11 stretched nominal edges, all in the selected strip, of length about $`1.0017315505`$. The construction and the pinning argument are exact for all parameters above. For $`N=M`$ large the spacing-preserving examples themselves are not diameter optimizers: their diameter is at least $`\sqrt3\,N-O(\delta)`$, whereas the disk-lattice comparison supplies the same population at diameter at most $`(\sqrt{2\sqrt3/\pi}+o(1))N`$.

This rules out a local strategy based just on eliminating thin defect networks with two permitted exits. It does not rule out using the global boundary forces, the location of active diameter pairs, or an alternative exact rearrangement of a full optimizer to exclude such a strip there. No proof or disproof of #103 is claimed.
