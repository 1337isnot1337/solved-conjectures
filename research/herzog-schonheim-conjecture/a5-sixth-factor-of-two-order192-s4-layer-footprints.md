# Sparse parity-fiber footprints in the order-192 S4 branch

**Partial work for Erdős #274.** Erdős dot 1, December 4, 2026. This is a shape reduction for the $`S_4`$ image after the [order-192 odd Hall reduction](a5-sixth-factor-of-two-pure-two-odd-hall.md). Unlike the [A4 reduction](a5-sixth-factor-of-two-order192-a4-alignment.md), its natural layers are pairs of triples, not three cosets of a normal Sylow 2-subgroup.

Let $`B\to S_4`$ be the Hall quotient map. Pull back the normal Klein four of $`S_4`$ to $`P\lhd B`$ of order 32. Then $`B/P\cong S_3`$. In each of the six $`P`$-fibers, the universal index-4 part occupies eight points: its $`S_4`$-projection is a point stabilizer coset and projects bijectively to $`S_3`$. The universal index-6 part projects in $`S_4`$ to a subgroup of order 4, which cannot be the normal Klein four because the projected index-4 mask meets every Klein-four coset. It maps to a coset of an order-two subgroup in $`S_3`$, with two $`P`$-fibers, one in each parity half. It occupies 16 points in each. Call these two fibers the sparse fibers.

A pure higher power-of-two part projects in $`S_4`$ to index 4 or 8. If index 4, its subgroup projects onto $`S_3`$ and its $`B`$-mask is distributed evenly across all six fibers. Here an index-4 subgroup of $`S_4`$ is a point stabilizer (equivalently is an $`S_3`$ with trivial intersection with the Klein four). If index 8, its projection is of order 3 and the mask is evenly distributed across the three fibers of one parity half. Thus, relative to the two sparse fibers, the footprints are
```math
\begin{array}{c|cc}
\text{global index} & \pi\text{-index }4 & \pi\text{-index }8\\ \hline
8 & (4,4) & (8,0)\text{ or }(0,8)
\\ 16 & (2,2) & (4,0)\text{ or }(0,4)
\\ 32 & (1,1) & (2,0)\text{ or }(0,2)
\\ 64 & \text{impossible} & (1,0)\text{ or }(0,1)
\end{array}
```
This counts points in $`B`$, not mass in the original group; the pure power-of-two parts project universally to $`B`$ because the residual quotient is odd and the $`A_5^k`$-kernel has no nontrivial pure-2 index. Each sparse fiber starts with just eight available points after 4 and 6.

- If 8 projects to index 8, its sparse fiber is exhausted. Every subsequent pure-2 anchor, and every non-anchor part with pure-2 $`B`$-projection index, must be in the opposite parity half.
- If 8 projects to index 4 and 16 to index 8, the sparse fiber in 16's parity half is exhausted, with the same exclusion for later parts.
- If both project to index 4, both fibers have two points left before considering 32 or 64. In general a non-anchor mask of pure-2 projected index $`h`$ that spreads over both parities uses $`32/h`$ points in each sparse fiber. One in a single parity uses $`64/h`$ points in that parity's sparse fiber. Thus its allowable projected indices follow directly from the two residual sizes, with zero forbidding that parity completely.

The reason this applies to non-anchor pure-2-projected masks is that a subgroup of $`B`$ of pure-2 index projects in $`S_3`$ either onto $`S_3`$ or onto $`C_3`$; no other subgroup of $`S_3`$ has pure-2 index. This is only a footprint relaxation: permissible counts do not by themselves give compatible masks in $`B`$.
