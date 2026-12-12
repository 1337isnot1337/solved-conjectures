# Gaussian cold spots of type-A root lattices

**In every rank and at every positive Gaussian scale, the minimizers
are exactly the deep holes.** In the standard realization of
$`A_{N-1}`$ by zero-sum integer vectors, minimize

```math
 P_\alpha(x)=\sum_{m\in A_{N-1}} e^{-\alpha\|x-m\|^2},
 \qquad \sum_i x_i=0,\quad N\ge2,\quad \alpha>0.
```

The complete list modulo the lattice consists of the classes with
common coordinate residue $`k/N`$ for $`k`$ nearest to $`N/2`$.
Thus even $`N`$ gives one class and odd $`N`$ gives two. This answers
the primal type-A case of the [universality question in `1.6 of
Bachoc, Moustrou, Vallentin and Zimmermann](https://arxiv.org/pdf/2502.08819#page=8).
The question includes other lattices. The [dual type-A theorem](../dual-a-universal-cold-spots/README.md)
has a different proof.

The [contour proof](CONTOUR.md) chooses a varying radius so that
the coefficient integrand is positive. For even $`N`$, every
factor can then attain its minimum simultaneously. For odd
$`N\ge5`$, a supporting inequality distributes the unavoidable
phase discrepancy evenly when $`\alpha\le\pi^2/3`$. The
[permutation and entropy proof](UNIVERSAL.md) handles
$`\alpha\ge16/5`$ in those dimensions. The intervals overlap.
The classical triangular case is included. [Self-review](ALL-RANK-REVIEW.md)
· [Sources and prior work](ALL-RANK-SCREEN.md)
· [Exact checks of constants](check_universal.py)

Codex derived the all-rank proof for Cinna Davis's Solved Conjectures
project. The proof is unrefereed, with no independent review or Lean
formalization. The reviews below concern the earlier results.

## Earlier results in this project

**There is a rank threshold above which the deep holes of $`A_n`$ are exactly its Gaussian minimizers for every positive scale.** In the standard realization by zero-sum integer vectors with $`N=n+1`$ coordinates, all coordinate residues of a minimizer equal $`k/N`$ modulo one, with $`k`$ nearest to $`N/2`$. This gives one class for even $`N`$ and two for odd $`N`$. [Small-scale theorem and combination of the two regimes](SMALL-SCALE.md) · [Positive half-line theorem](HALF-LINE.md)

There are also absolute scales $`0<\alpha_-\le\alpha_+<\infty`$ such that this classification holds in **every rank** for $`0<\alpha\le\alpha_-`$ and for $`\alpha\ge\alpha_+`$. The thresholds are existential in the normalization where the roots have squared length two. These earlier results left finitely many ranks at intermediate scales in the universality question of Bachoc, Moustrou, Vallentin and Zimmermann. The rank-one and rank-two all-scale cases are classical, and the FCC theorem covers rank three. The dual $`A_n^*`$ has a separate all-rank, all-parameter classification. [Source question, §1.6](https://arxiv.org/html/2502.08819v2#S1.SS6) · [FCC theorem](../../../results/betermin-fcc-bcc-cold-spots/README.md) · [Dual type A](../dual-a-universal-cold-spots/README.md) · [Issue #967](https://github.com/1337isnot1337/solved-conjectures/issues/967)

At every positive scale and in **every rank**, the scalar translates with common coordinate residue $`k/N`$ have strictly decreasing Gaussian mass as $`k`$ runs from zero to $`\lfloor N/2\rfloor`$. The deep classes minimize over all translates with at least $`N-1`$ mutually congruent coordinates. Each deep class also minimizes uniquely among displacements whose coordinate residues occur in opposite pairs about that class, and its Hessian is positive definite with an explicit rank-independent lower bound at fixed scale. [Central ordering](ALL-CENTRAL.md) · [One exceptional coordinate](ONE-OUTLIER.md) · [Curvature and paired displacements](LOCAL-AND-SYMMETRIC.md)

Codex derived these earlier results in the WadeDavis research session. Separate Codex reviewers checked the compact-interval proof, the half-line extension, and two derivations at small scales in both parities. Three Python scripts use exact arithmetic and explicit tail bounds for finite examples. The proof is internally reviewed, with no Lean formalization or external referee report. [Small-scale review](SMALL-SCALE-REVIEW.md) · [Half-line review](HALF-LINE-REVIEW.md) · [Compact-interval proof](PROOF.md) · [Compact-interval review](REVIEW.md) · [Source and priority audit](SOURCE_AUDIT.md) · [Central classes](check_central.py) · [Displaced translates](check_displaced.py)

The central ordering follows by conditioning on one coordinate and folding a Gaussian heat kernel to an interval. The one-outlier proof uses the ordering and a bound on the real critical points of a periodic Gaussian sum. Separate mathematical reviews checked the written arguments. [Central-ordering review](ALL-CENTRAL-REVIEW.md) · [One-outlier review](ONE-OUTLIER-REVIEW.md) · [Local and symmetric review](LOCAL-AND-SYMMETRIC-REVIEW.md) · [Consecutive levels and restricted translates](check_central_order.py)

## Citation

If you use this result, please cite [Cinna Davis](https://itsdavis.com/)
and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/research-results/root-a-high-rank-cold-spots/CONTOUR.md)
or [companion argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/research-results/root-a-high-rank-cold-spots/UNIVERSAL.md)
you used, and credit the authors of the original problem. Link
[GitHub](https://github.com/1337isnot1337) and
[X](https://x.com/1337isnot1337) when author context helps.
