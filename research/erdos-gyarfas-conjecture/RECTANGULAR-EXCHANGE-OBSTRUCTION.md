# A rectangular obstruction to simultaneous minimum exchanges

Erdős–Gyárfás conjecture, issue #296. Conditional application of [four-destination exterior exchange](FOUR-DESTINATION-EXCHANGES.md), not independently reviewed or a resolution. This calculation treats an embedded uniform three-edge-arm core, not all odd subdivisions.

Let $`H`$ be the three-edge subdivision of $`K_{3,3}`$ in the exterior-ear setup. Write its arms as $`L_i-r_{ij}-l_{ij}-R_j`$ for $`i,j\in\{0,1,2\}`$. Focus on the four right ports $`r_{00},r_{01},r_{10},r_{11}`$ in a $`2\times2`$ rectangle. The row and column pairings pair common rows and common columns respectively; call the third pairing diagonal. Relabeling rows and columns covers every rectangle.

**Claim.** In a graph without power-of-two cycles, any two disjoint exterior paths on the diagonal pairing have total length at least forty. Moreover, if an optimal exchange produces these two paths, the combined number of active matching blocks in the two original optimum packs is at least $`22+e`$, where $`e`$ is the number of even cost shifts of the two individual path switches. In particular, if the row and column partitions are the only minimizing partitions, the minimum score minus twice the number of inputs is at least $`22`$. It is at least $`24`$ when all six finite destination-pair costs have the same parity. With a smaller common minimum and even shifts, the row and column partitions cannot be exchanged directly; if all three scores tie, the exchange graph is the path with the diagonal partition at its center.

For one diagonal pair $`r_{00},r_{11}`$ the core contains simple paths of each length $`6,8,10,12,14,16,18`$. Here are explicit witnesses (the other diagonal pair is symmetric):

```text
6: r00 L0 r01 l01 R1 l11 r11
8: r00 L0 r02 l02 R2 l12 r12 L1 r11
10: r00 l00 R0 l20 r20 L2 r21 l21 R1 l11 r11
12: r00 L0 r02 l02 R2 l22 r22 L2 r21 l21 R1 l11 r11
14: r00 L0 r01 l01 R1 l21 r21 L2 r20 l20 R0 l10 r10 L1 r11
16: r00 l00 R0 l10 r10 L1 r12 l12 R2 l02 r02 L0 r01 l01 R1 l11 r11
18: r00 L0 r02 l02 R2 l12 r12 L1 r10 l10 R0 l20 r20 L2 r21 l21 R1 l11 r11
```

An exterior diagonal path of even length $`2r`$ closes with every listed core path. Therefore $`r=1`$ is excluded by using length six to close an eight-cycle, $`r=2,3,4,5`$ are excluded by the core lengths $`16-2r`$, and $`r=7,\ldots,13`$ by the core lengths $`32-2r`$. Thus $`r`$ is either six or at least fourteen; the same applies to the other return half-length $`s`$. If both are six, the two length-four column paths

```text
r00 l00 R0 l10 r10
r01 l01 R1 l11 r11
```

close with the exterior diagonals to form a simple 32-cycle. The two displayed core paths are vertex-disjoint and use the complementary column pairing, so the cycle is not a repeated-vertex walk. It follows that $`r+s\ge20`$.

For a minimum exchange let the two cost shifts be $`\Delta_1,\Delta_2`$. The prior switch inequality gives combined active count at least $`r+s+2+\epsilon_r+\epsilon_s`$, where $`\epsilon_r=1`$ precisely when $`r-1`$ and $`\Delta_1`$ have different parity, similarly for $`s`$. If $`r+s=20`$, the only half-length pairs are $`(6,14),(14,6)`$, both even, so $`\epsilon_r+\epsilon_s=e`$. If $`r+s=21`$, the only pairs are $`(6,15),(15,6)`$; when both shifts are even the sum of the penalties is one, and in every case $`21+2+\epsilon_r+\epsilon_s\ge22+e`$. If $`r+s\ge22`$ the unpenalized bound is already at least 24. This proves the quantitative claim. The minimum-score consequences follow because a row-to-column exchange produces the diagonal linkage. When all three scores tie there are no isolated vertices in the exchange graph, so after forbidding the row-to-column edge the other two are mandatory.

This leaves both the general profile-forcing problem and the case of irregular arm lengths open. The finite replay verifies the explicit core paths, the no-small-return argument, and the parity cases; no priority claim or full resolution.
