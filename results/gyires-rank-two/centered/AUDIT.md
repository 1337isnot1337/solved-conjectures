# Sources and checks for the spectral range

## Target and scope

On 12 December 2026 I checked [Cheon and Wanless, Conjecture 20, equation (18), p. 327](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=14), which credits B. Gyires, *On permanent inequalities* (1978), pp. 471–484. I used the survey's exact formulation. I did not inspect the 1978 proceedings. [Lavi's list](https://yair-lavi.com/mincs-list/conjecture-20/index.html) records the same ratio and equality condition.

The [theorem](README.md) implies the original inequality, including strictness away from $J$, under the single hypothesis on the second singular value. It doubles the threshold in the repository's [previous operator bound](https://github.com/1337isnot1337/solved-conjectures/blob/b34656d5b031120c28c160eb440a1edb71975972/research/minc/gyires-operator/README.md). The matrix $`(I+J)/2`$ illustrates a boundary point of the new range with full rank, but is also covered by positive semidefinite arguments. For a nonsymmetric class, $`(J+B)/2`$ is covered for every doubly stochastic $B$, since such a matrix $B$ is a contraction.

The [trace theorem](TRACE.md) applies to general centered positive semidefinite perturbations, for every operator bound strictly below one. The application uses only the interval up to $1/4$ for the **squared** singular value. The proof does not give the full Gyires conjecture. In particular, the upper estimate grows rapidly as the operator bound tends to one.

## Dependencies and checks of the argument

- I used [Chen, Dafnis and Paouris, Theorem 1(i)](https://arxiv.org/pdf/1306.2410v2#page=1) with two real coordinates per complex variable. The block powers can be real. The common scalar Gaussian is held fixed in this step, then integrated in an ordinary Hölder inequality. Splitting the covariance this way keeps track of the leading direction exactly.
- The heat equation in the [trace proof](TRACE.md) uses variance as time, hence a factor of $1/4$ for the real two-dimensional Laplacian. I checked the sign from the decreasing outer variance, both integration endpoints, and the cases $p=1$ and $p=n$. In the latter case the power outside the inner expectation is one, so its logarithmic derivative vanishes.
- The [multicolumn bound](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/minc/nov20-independent/inequalities/explicit_eventual_zero_diagonal.md) uses [Lelarge, Theorem 4, (11)](https://arxiv.org/pdf/1507.04739v2#page=6). Its matrix has exactly the selected columns nonzero for positive input, so the maximum matching size equals the number selected and the binomial factor is one. The remaining capacity factor is [Gurvits's coefficient bound](https://arxiv.org/pdf/2609.29262v1#page=3). The lemma includes boundary matrices by continuity.
- The [cut estimate](https://github.com/1337isnot1337/solved-conjectures/blob/d3b5a6f6f3058a288796c55f69872a8cebd8c1e4/research/minc/gyires-entropy/cut.md) credits [Eriksson, Theorem 4(a)](https://airr.science/papers/ARR-2026-5P2KW45T778HQAJN/versions/v1/) and supplies the proof using [Sra, Theorem 2.1](https://hexagonmath.org/pdf/2611.00118v1#page=3). Apply the row version to the transpose. The upper bound uses $AA^T$, so the singular vector in the cut estimate is a right singular vector of $A-J$. The same proof applies when the two Gram matrices are exchanged.

## Earlier work checked

The [12 December issue record](https://github.com/1337isnot1337/solved-conjectures/issues/56#issuecomment-7651028353) and the [earlier audit](https://github.com/1337isnot1337/solved-conjectures/blob/77a65eac4/research/minc/gyires-transport/AUDIT.md) give the bounded literature and formal-library checks. I searched the permanent and research branches, open and closed issues and pull requests, the maintained Minc list, Hexagon, DataCite, Crossref, arXiv, Semantic Scholar citations, Palomar, GitHub, indexed social posts and the project venue list. The Semantic Scholar response for the survey contained 56 records, 25 with abstracts. OpenAlex rate-limited the citation query. Some registry checks used repository snapshots.

Relevant comparisons include [McBee's order-four result and small neighbourhoods](https://hexagonmath.org/pdf/2612.00116v1), [Wang and Zhu](https://hexagonmath.org/pdf/2611.01267v1), [Goyal's structured cases](https://github.com/dvgyl/math-and-theory/blob/8f1442ce2683f482365437b1ab0910f1e9a2a0d9/papers/mathematics/gyires/paper.tex), [Schubr's two-group inequality](https://doi.org/10.5281/zenodo.25030498) and the project's rank and moment results. These do not cover the operator range in arbitrary rank. I also checked the spectral permanent inequalities of Han and Niles-Weed in [Approximate independence of permutation mixtures](https://arxiv.org/pdf/2408.09341#page=8) and [Elementary Symmetric Polynomial Inequalities for Centered Vectors and Matrices, Corollary 1.3](https://arxiv.org/pdf/2607.23836#page=5). The first product estimate has exponent at least the centered trace. The second controls the centered expansion by spectral polynomials. I found no prior derivation of the trace estimate or the half-threshold theorem in these searches. This is not an exhaustive priority determination.

## Reproduction

Run `python3 check.py` without optimization. The [standard-library checker](check.py) uses rational logarithm bounds for the constants. It also checks the derivative inequality in the trace proof separately for all 279 integer pairs of powers with product between 2 and 64. For integer $p,r$ and $n=pr$, put $x=s/(1-s)$ and write $`n!F_{n,p}(s)=P(x)/(1+x)^n`$. The script integrates monomials using Gaussian moments. It verifies coefficient by coefficient that
```math
 (n-1)(1+x)P'(x)\le\big(n(n-1)+n(r-1)x\big)P(x).
```
These finite examples exercise the normalization and the derivative bound. The proof for arbitrary real powers is analytical. On homelab all rational checks and the 279 examples passed.

Developed with OpenAI Codex in Cinna Davis's project. Author checks only. No independent mathematical review, external refereeing or Lean verification. The [temporary owner exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies.
