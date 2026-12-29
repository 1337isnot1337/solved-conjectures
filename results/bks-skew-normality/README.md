# The major index on arbitrary skew tableaux

**Lean status:** full. The [Lean proof](FORMALIZATION.md) covers the Gaussian criterion and the boundary limit. As in the written theorem, standardization requires positive standard deviation from some point on.

**Proposed full proof of [Billey–Konvalinka–Swanson, Conjecture 8.6](https://arxiv.org/pdf/1905.00975#page=26).** Take a uniform standard tableau of each shape in any sequence of skew Young diagrams. Its major index, centered and divided by its standard deviation, converges to a standard Gaussian exactly when the number of cells outside a longest row or column tends to infinity.

There is also a limit at the boundary. If the size tends to infinity and exactly $`m\ge1`$ cells lie outside a longest row or column, the limit is the standardized sum of $`m`$ independent uniform variables on $`[0,1]`$.

1. [The mixture and its center](MIXTURE.md) reduces the distribution to a random straight shape. An exact determinant identity bounds the variance of its content sum by $`n(n-1)`$.
2. [Long rows and columns](LINES.md) shows that the large line lengths of that partition track the sorted line lengths of the skew diagram. The proof counts interleavings and then uses Greene's theorem.
3. [Proof of the criterion](PROOF.md) obtains the variance scale, handles the dominant-line case separately and transfers the straight-shape limit laws.

[Sources and author audit](AUDIT.md) · [Exact finite checks](check_skew.py) · [Tracking issue and source screen](https://github.com/1337isnot1337/solved-conjectures/issues/1760)

Written proof with author checks. No independent mathematical review of the text. The Lean proof is described in [FORMALIZATION.md](FORMALIZATION.md).
