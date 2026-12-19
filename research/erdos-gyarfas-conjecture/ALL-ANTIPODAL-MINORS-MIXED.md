# All three antipodal minors mix matching signs

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Written partial in the fully supported odd two-block residual with one planar block. Direct audit only; no independent review, priority claim, or dyadic conclusion.

In [the planar-block analysis](PLANAR-BLOCK-FULL-EXCEPTION.md) the nonplanar block has real response matrix $X$ in antipodal seam coordinates. Normalize as there. Then $\det X>0$, every entry of $X$ is positive, and the cofactor matrix has positive diagonal and negative off-diagonal entries. All nine single-deletion minors are saturated; all six off-diagonal double-deletion minors are saturated. At least one of the three diagonal double-deletion minors mixes signs. **In fact each of the three mixes signs.**

To prove this, suppose the diagonal double-deletion minor indexed by $i$ is saturated. Label the other two indices $j,k$. Cap the nonplanar block using a perfect pairing of its three ports of each color, pairing $i$ diagonally and transposing the partners of $j,k$. This is an algebraic cap: if an added edge coincides with an original edge, tag the added copy separately. The $2$-mark switching step uses matching objects of the unchanged base and applies also to such labelled parallel additions; its final short-cycle step is not being invoked for this transposed cap.

All eight exact cap strata are nonempty and saturated. The empty and full strata were already saturated in the original block. Singleton choices use its known saturated single-deletion minors. A doubleton omits one of the three cap pairs: omitting $i$ corresponds to the diagonal double-deletion minor assumed saturated, while the other two correspond to saturated off-diagonal minors. Reorder one side of the ports by the transposition so the artificial pairs are diagonal. This multiplies the determinant and the corresponding cofactor entries by minus one, while the response entries themselves are merely permuted. Disregarding a common factor and individual cap-edge sign conventions, the eight signs are therefore as follows:

| Exact cap subset | Sign |
| --- | --- |
| Empty | Negative |
| Singleton $i$ | Negative |
| Singleton $j$ or $k$ | Positive |
| Any doubleton | Positive |
| Full | Positive |

For clarity, the signs in this table can be computed from the polynomial $`\det(XP+\mathop{\mathrm{diag}}(z_i,z_j,z_k))`$ for the transposition permutation matrix $P$. The empty coefficient is negative, the full coefficient is one, the singleton coefficients are the corresponding cofactors and the doubleton coefficients are the remaining diagonal entries of $XP$. The nonzero determinant on the six-port-deleted part of the block contributes a common factor only. Saturation is a claim about the underlying matching families, separately verified above, not inferred from a nonzero coefficient.

Fix the status of $i$ in each of the two slices. In the absent slice the two-mark table on $j,k$ has negative sign product (the empty entry is its only negative one). In the present slice the product is also negative (the singleton $i$ is its only negative one). Apply the pure matching-overlay and Desnanot–Jacobi part of [two-mark condensation](TWO-MARK-PORT-FREE-CONDENSATION.md#2-stratum-signs-and-the-forbidden-direct-pairing) on $j,k$ separately in each slice. In the present slice delete the two endpoints of $i$ and reinsert that fixed cap edge afterward. Both slices switch to an affine saturated table, retaining nonempty strata; switching the partners of $j,k$ changes the cap back to the all-antipodal pairing.

In particular the two doubletons using $i$ in the switched cap are saturated, yielding saturation of the other two diagonal double-deletion minors. The one omitting $i$ was unchanged and saturated by assumption. This contradicts the [antipodal simple-cap obstruction](PLANAR-BLOCK-FULL-EXCEPTION.md#further-necessary-obstruction-a-missing-planar-choice-hides-mixed-signs). Thus none is saturated. Since all three have positive nonzero response determinants after normalization, each contains both signs, not an empty matching family.

This proves a matching-specific restriction, beyond the earlier abstract real-matrix sign barrier. In each of three different minors there is an internal four-divisible alternating cycle by comparing opposite signs. They need not be the same cycle, disjoint, or extend conformally through the planar block; the planar shore has no matching for these antipodal cut choices by construction. No exact cycle length or conjecture resolution is claimed.
