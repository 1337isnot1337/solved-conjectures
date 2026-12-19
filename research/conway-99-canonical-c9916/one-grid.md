# No point on exactly one grid under full square coverage

**Proposition.** If every induced square in a graph with parameters $`(99,14,1,2)`$ is in a triangular prism, then no point belongs to exactly one induced three-by-three rook grid. With the [off-grid obstruction](README.md) this forces every point to belong to at least two grids, hence at least $`2\cdot99/9=22`$ grids in all. In particular, if there are at most 21 grids, an uncovered square exists.

This partial result is conditional only on full square coverage. It assumes no graph symmetry. It uses [the same earlier work](SOURCES.md) as the off-grid calculation. We have no independent mathematical review or Lean verification.

## Adding a clean cell

Use the [root diagram, sign and cycle arguments](README.md#root-diagram) at a point on exactly one grid. The two axes of a grid through the root determine the grid uniquely by the common-neighbor rule. Thus the unique grid corresponds to one clean pair of axes. The remaining 20 pairs carry directed arcs. Put dirty cells first in the array of 21 cells.

The clean nine-set has 18 internal edges. Its defect vector vanishes by $`G^2=7G`$, since the squared norm is $`7(36-2\cdot18)=0`$. A point of the clean cell uses both contacts with either of its axes inside this cell, and an exterior point whose axes are disjoint from the clean pair meets exactly one point in the cell. This gives the same formula for the contact counts $`D_i`$ as before with the clean column of $w$ identically zero. All rows still obey the two zero sums at each axis. For the clean cell $h$, the sums $`M_{hj}`$ vanish by the Gram formula, explaining the extra zero equations. The signed three-cycle inequalities apply unchanged.

Label the omitted pair $01$. Generate all $`2^{20}`$ orientations, sorting outdegrees separately within the first two and last five vertices. No in- or outdegree may equal one. For an arc $`a\to b`$, take a row from its own cell. The row is a circulation on the bipartite graph from tail copies to head copies. This row vanishes on all arcs leaving $b$ or entering $a$. Since the value on $`a\to b`$ is $-1$, its endpoints must still be connected after the opposite roles and that edge are removed. Otherwise summing the conservation equations on one component after removal gives a nonzero net flow. The checker tests this for every arc, then takes the least code over the permutations of ties in each degree block. It obtains 447 diagrams. The stored representatives are allowed their own labelings and are checked against this set without repetition.

## Moving axes of a line

Take any axis at the root and label its triangle $`o,b,c`$. There are $k$ outgoing arcs, called the moving axes here. The other $`6-k`$ axes may include both a clean pair with the chosen axis and incoming arcs. Only the moving axes enter the new word equations.

As in the [source calculation](README.md#coupling-a-source-axis-to-its-three-wings), the $k$ pairs in the wing of $o$ identify $k$ mate pairs in each of the wings of $b,c$. Indeed the two parallel flips in each outgoing cell supply those two mate edges. For a site over a moving axis in the wing of $b$, its contact in the wing of $c$ is precisely its extra opposite-sign tail contact. Thus the moving pairs close under transfer. They are permuted by the outgoing derangement $`\pi`$. No matching outside the moving subset has to be guessed.

Split a diagram on all possibilities for $`\pi`$ at a chosen axis if needed. Reversing the sign convention on that axis replaces the permutation by its inverse. This change has no effect on the other axes' transfer permutations, since those permutations are on whole mate pairs. For six outgoing arcs a single six-cycle is excluded by the common certificate checked in [the first calculation](faces.py). For a three-cycle there is just one choice up to inversion. We may impose the cycle sums at every row, the predecessor-or-successor condition at the owning cells, and two successor contacts per cell on cycles longer than two. These constraints on the same rows accumulate through successive splits.

## Projections and signed equations

The 60 far sites have two neighbors in each of the three wings. Keep just their contacts on moving axes, recording the subsets $I,J,K$ of those axes in wing order. Each subset has at most two elements. Each moving axis of each wing occurs 20 times, since its two sites have ten far neighbors each and no common far neighbor. Every two moving axes in a given wing occur together four times. For two different wings the margins are two, six or eight as in the source calculation. There is at most one aligned pair among all six contacts by the square-coverage argument, hence at most one among the recorded ones.

For a far row the first subset is determined by the owning cell. With $`e_i`$ the moving arc indexed by $i$, we still have

```math
w_{e_i}=[i\in I]+[i\in J]+[i\in K]-1.
```

This is the contact-count formula applied to the four sites of $`C_{e_i}`$. Each cycle sum is zero, so the three sets use exactly $k$ letters in total. We split the far row among the consistent projected words, imposing the margins above.

The stronger test tracks the difference between the two wing counts. For each moving arc let $`u_i`$ have value one on its two sites in the wing of $b$, minus one on the two in the wing of $c$, and zero elsewhere. Put $`X_i=Au_i`$. On a far word we have

```math
X_i=[i\in J]-[i\in K].
```

On a site of moving cell $j$ with sign $s$, the vector $X$ has $s$ at $j$ and $-s$ at its matched cell. For $s=1$ this is the successor and for $s=-1$ the predecessor. This follows from the internal mate and the unique other contact in these moving cells. Where both signs are possible, we allow both lifts of the row. On the other near cells all $`X_i`$ vanish by the opposite-role and clean-cell rules.

For each $i$ impose all of the following equations over the exterior to $o$, with $h$ any of the 21 cells and $f$ any free circulation coordinate.

```math
\sum_x u_i(x)=0,\qquad
\sum_x (X_i(x)+4u_i(x))w_f(x)=0,\qquad
\sum_{x\in C_h} X_i(x)=\sum_x u_i(x)D_h(x).
```

These use the two sites of each sign, the negative eigenvalue equation, and symmetry of $A$ respectively. They are linear in the lifted counts. We need only one of these projections to fail at each terminal branch, with all previously imposed permutation restrictions retained.

## Verification

Run `python3 one.py` with NumPy and assertions enabled. The [verifier](one.py) uses [these multipliers](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/conway-99-canonical-c9916/one-grid.json.gz) together with the [shared matrix and certificate routines](faces.py) and [six-cycle certificate](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/conway-99-canonical-c9916/proofs.json.gz). No prior diagram file or solver is required.

| Terminal test | Leaves |
| --- | ---: |
| Empty cell or basic row equations, including accumulated permutation constraints | 3,936 |
| Three-cycle sign inequalities | 9 |
| Projected word equations | 229 |
| Projected words with the signed equations | 141 |
| Total | 4,315 |

Every leaf has the same [integer verification rule](README.md#reading-a-certificate). The argument allows distinct grids to intersect. The [next calculation](more-grids.md) treats two and three incident grids.
