# The Fallat–Xing rank-two spread conjecture

**Status.** Proposed proof of the full value and existence statement. This is a written argument with exact computational parts. It has no independent mathematical review or Lean verification. The proofs of other parameter ranges cited below are external dependencies, including recent computer-assisted preprints.

**Related proof.** [Ezzeri Esa’s 19 December account](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/87a8a59645fab91be7ccc077317dd41685e761a4/references/esa-sp08-2026-12-19/README.md) gives the same rank-two extremizer and value for every order of at least two and every nondegenerate interval. Completing the square in the formula below gives Esa’s distance-to-the-nearest-integer expression, including ties. [Theorem 1](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/87a8a59645fab91be7ccc077317dd41685e761a4/references/esa-sp08-2026-12-19/paper.tex#L55-L109) also classifies all maximizers. The accompanying [Lean statements](https://github.com/savarin/NLA-SP-08-rank-two-spread-maximizers/blob/bd6e489b8948c6218c4b1066911751756d01cc3a/lean/Solution.lean#L59-L82) cover existence and the value. That verification belongs to Esa’s proof. The classification is in the paper.

## Result

Let $`n\ge2`$. For a real symmetric $`n`$-by-$`n`$ matrix $`A`$, its spread is $`s(A)=\lambda_{\max}(A)-\lambda_{\min}(A)`$. Each entry can vary in the same nondegenerate closed real interval, with no constraint on the diagonal other than the interval. [Fallat and Xing, Conjecture 2.7 (2012)](https://doi.org/10.1080/03081087.2012.703189) ask whether a maximizer always exists of rank two with entries at the endpoints. See also the [explicit restatement by Calkin, Corless, Gonzalez-Vega, Sendra and Sendra](https://arxiv.org/abs/2510.15919) and [SP-08](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/eigenvalues-and-inverse-problems/SP-08).

**Theorem.** Yes. Normalize the interval to $`[a,1]`$, $`-1\le a<1`$. Choose $`k`$ to be a nearest integer to $`n/(3+a)`$. The maximum is

```math
\sqrt{n^2+(1-a)(2nk-(3+a)k^2)} .
```

An attaining matrix is all ones except for a principal $`k`$-by-$`k`$ block of $`a`$'s. This gives the value and one extremizer. No classification of all maximizers is claimed.

**Earlier boundary case.** At $`a=0`$ and $`3\mid n`$, the formula gives $`2n/\sqrt3`$. [Lu and Urschel, Theorem 2](https://arxiv.org/pdf/2508.05760v2#page=2) obtain this sharp value even for nonsymmetric nonnegative matrices with entries at most one, using the diameter of the spectrum. Their equality case has the same principal zero block of size $`n/3`$. The symmetric bound is already in [Breen, Riasanovsky, Tait and Urschel, as quoted in Theorem 1](https://arxiv.org/pdf/2508.05760v2#page=1). For other orders this continuous upper bound alone does not give the exact rounded value.

For an original interval $`[l,h]`$, choose $`c=h`$ if $`|h|\ge|l|`$, and $`c=l`$ otherwise. Division by $`c`$ takes the interval to the stated normalization and scales spreads by $`1/|c|`$. Undo the scaling for the original extremizer. In the normalized problem $`0<k<n`$. The quotient on normalized block indicators has trace $`n-(1-a)k`$ and determinant $`-(1-a)k(n-k)`$. All remaining eigenvalues vanish. This gives the claimed spread and rank, with the integer choice following by completing the square.

## Proof by range

It remains to bound the spread from above. The following cases exhaust the parameters.

| Range | Argument |
| --- | --- |
| $`a=-1`$, all orders | Zhan's symmetric-interval theorem, also given as [Theorem 3 of Calkin et al.](https://arxiv.org/pdf/2510.15919). The squared value is $`2n^2`$ for even order and $`2n^2-1`$ for odd order. |
| $`2\le n\le7`$, $`-1<a<1`$ | [Calkin et al., Section 8](https://arxiv.org/pdf/2510.15919). |
| $`8\le n\le20`$, $`-1<a<1`$ | [López-Alfonso, Theorem 1.2](https://doi.org/10.5281/zenodo.24712110). |
| $`n\ge21`$, $`0\le a\le43/50`$ | [López-Alfonso, Theorem 1.1 and Corollary 1.2](https://doi.org/10.5281/zenodo.24731131). |
| $`n\ge21`$, $`-1<a<0`$ | [Negative endpoints](negative.md), including [the four-row certificate](check_patterns.py). |
| $`n\ge21`$, $`43/50<a<1`$ | [Near the upper endpoint](near-one.md), using [the split-block certificate](split.md), [the two-clique identity](two-cliques.md) and [the irregular-block estimates](irregular.md). |

The last two rows are the proposed new arguments. For a negative lower endpoint, the continuous spread bound can be sharpened to retain a sum of interior eigenvalue squares. Interlacing then forbids nine small masks, including the obstructions to separating the two sign classes. This argument builds on [Sahraneshinsamani's Perron–moment calculation and discrete face certificate](https://github.com/snima/sp08-perron-moment-continuations/tree/9937d10b31801552228f964ac5ca938158b1b88c).

For a lower endpoint near one, we replace a sign class by a real clique while retaining the bottom eigenvalue. [López-Alfonso's reachability theorem](https://doi.org/10.5281/zenodo.24731131) leaves two possible forms for the second class. Either a four-block inequality beats the entire rounding allowance, or an exact identity for two real cliques localizes the two masses. In the latter range, changing an irregular mask to a clique would save more than the rounding allowance. This leaves actual integer clique sizes, to which the identity applies directly.

## Reproduction

From this directory run

```bash
python3 -I -B check_patterns.py
python3 -I -B check_split.py
```

Both scripts use the Python standard library with integer arithmetic. The first certifies nine four-row obstructions on 25 parameter intervals. The second certifies four Bernstein boxes with 33,462 coefficients each. The proof pages explain why these finite checks imply the continuum inequalities. Neither script checks the complete argument.

The [external replay report](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/lopez-alfonso-sp08-2026-12-07/review.md) distinguishes regenerated checks from archived runs in the López-Alfonso results. In particular the individual finite-order comparisons for 15 through 20 depend on the small-order archive.

See also the [source and verification audit](REVIEW.md) for the scope of the prior-work search and the replay of the external discrete-face program.
