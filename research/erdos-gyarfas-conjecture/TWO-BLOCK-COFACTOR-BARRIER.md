# A determinant-only barrier for the two-block residual

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Research checkpoint for the remaining two-component case of [the at-most-two theorem](AT-MOST-TWO-MATCHING-COMPONENTS.md). This is not a graph example, conjecture counterexample, or priority claim.

Let $X,Y$ be three-by-three real response matrices of the two blocks in abstract form: if the internal matrix after deleting the six ports is nonsingular, take its Schur complement and order (or transpose) it so the first index is the incoming choice and the second is the outgoing choice. In a genuine graph the internal determinant is nonzero when the full deletion choice is saturated and nonempty. Keeping one pair of ports gives the corresponding response entry, up to the common internal determinant and fixed ordering; deleting one pair gives the cofactor entry. A necessary algebraic compatibility pattern for all matching signatures in a two-block circuit is that the nonzero products $X_{ij}Y_{ji}$ have a common sign within a row $i$, as do the nonzero products of the corresponding cofactors. The all-deleted blocks and empty blocks contribute the determinants and common factors. In the product of all eight stratum signs, block-common factors and the crossing permutations (parity $(-1)^k$ for $k$ crossing each seam) cancel. Thus under full support the determinant-only odd interaction is given by a negative value of the sign of $\det(X)\det(Y)$ multiplied by the three row signs from each product matrix.

These compatibility conditions do **not** force even interaction, even if all 18 response entries and all 18 cofactor entries are nonzero. Here are explicit matrices and their cofactors:
```text
X = [  2  -3  -5 ]     Y = [  6   7   2 ]
    [  7  -4   7 ]         [ -2  -2  -6 ]
    [  3  -4  -2 ]         [ -1   2  -5 ]

Cof(X) = [ 36  35 -16 ]  Cof(Y) = [ 22  -4  -6 ]
         [ 14  11  -1 ]           [ 39 -28 -19 ]
         [-41 -49  13 ]           [-38  32   2 ]
```
Their determinants are 47 and 92. Every $X_{ij}Y_{ji}$ is positive. The cofactor product row signs are uniformly positive, negative, positive. Hence the interaction parity is odd. Neither cofactor sign matrix factors as row signs times column signs. This rules out obtaining the two-component contradiction from these real-matrix sign restrictions alone. The entries do not assert realizability by binary cubic matching blocks, nor do they encode unsigned matching counts, even-cycle structure, or all local Plücker saturation identities. The next test must use one of those graph-specific constraints.
