# The major index on arbitrary skew tableaux

**Research in progress on [Billey–Konvalinka–Swanson, Conjecture 8.6](https://arxiv.org/pdf/1905.00975#page=26).** For a sequence of skew diagrams, do the centered and standardized major indices tend to a standard Gaussian exactly when the numbers of cells outside a longest row or column tend to infinity?

[The mixture and its center](MIXTURE.md) proves an order-$`n^2`$ variance bound for the content sum of the random straight shape in the skew Schur expansion. The conditional mean of the major index is a constant minus half this sum. Its variation is therefore negligible at the conjectured Gaussian scale. Controlling the conditional variance and the near-degenerate shapes remains part of the argument.

[Exact check](check_skew.py) · [Tracking issue and source screen](https://github.com/1337isnot1337/solved-conjectures/issues/1760)

On homelab, Python 3.12.3 with assertions enabled checked 1,250 diagrams without empty rows or columns of sizes one through seven, totaling 362,275 tableaux. This checks the RSK major-index mixture and the determinant formulas in those sizes. No independent mathematical review or Lean verification.
