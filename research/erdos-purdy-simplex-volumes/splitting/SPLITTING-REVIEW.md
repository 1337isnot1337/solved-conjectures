# Review of the splitting theorem and the coefficient entropy bound

Claude and Cinna Davis, 27 December 2026

This covers [Splitting equal-volume patterns along a subspace](SPLITTING.md) and [The entropy of the coefficients in equal-volume patterns](COEFFICIENTS.md), partial results on [issue 1373](https://github.com/1337isnot1337/solved-conjectures/issues/1373#issuecomment-8113925735). They give reductions and necessary conditions. They do not settle the sharp bound for any new simplex dimension.

## Inputs

* The [ellipse equations](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/EIGHT.md#1-two-weighted-problems) and the [finite reduction](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/SHARP.md#2-the-finite-problem) translate the theorems into statements about simplices. The theorems on systems themselves use only the displayed axioms.
* Section 6 of the splitting note uses the [weight calculation at a sink](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/links.md#the-weight-calculation).
* The case of constant coefficients was known from the [variance bound](https://github.com/1337isnot1337/solved-conjectures/blob/8885dbce822e3608ef436ada5adb082b66a9a8f1/research/erdos-purdy-simplex-volumes/VARIANCE.md). The coefficient note reproves it in a few lines.

## Written checks

Two independent internal model readers from different model families read the splitting note at SHA-256 `d1fc8bad240f02eeff24e400f5619e85e1006fa94200a1bbfc01b2b18722e8cc`, and one of them also read the coefficient note at SHA-256 `c37dd52476143f6c61d93713ed7afa16c24b4e085fd1b7013c3c0ae8bde17709`. Neither found a gap. They checked that the coefficients outside the subspace depend only on the outside labels, the change of mean and height, the equality case for a subspace, the product argument, the induction for the determinant inequality, the eigenvalue count, the rank of the covariance and the splitting of labels.

After the readings we made small changes. We said which order to use when two edges come with different ones, that dependence does not vary with the order, how labels of probability zero are treated, and that an edge must exist before taking a logarithm. We also added data for the numerical remark. The readers took the inputs above as given and did not check priority or the numerical remark.

`python3 -I -B check_patterns.py` runs exact rational examples of the eigenvalue count and the determinant inequality. `python3 -I -B check_cycles.py` checks the two examples in the last remark of the splitting note in floating point.

## Earlier work

On 27 December 2026 we compared the files of this project on both branches, the issue discussion and web searches for equal-volume simplices in dimension $`2k+2`$ and for determinant inequalities with rank-two summands. The product inequality, the comparison of the two versions, the subspace condition and the entropy bound did not appear there. This is a bounded search. In particular the determinant inequality is elementary and may be known in another form.

There is no external referee report and no formal verification.
