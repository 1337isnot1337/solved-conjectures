# Lean formalization for Green's Problem 12

This page lists what the Lean development proves about [Green's Problem 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9), the [low-moment bound](VARIANCE.md) and the [spectral theorem](SPECTRAL.md). The unrestricted problem remains open. The root modules are [`Green12Variance.lean`](../../lean/Conjectures/Green12Variance.lean) and [`Green12Spectral.lean`](../../lean/Conjectures/Green12Spectral.lean), registered in `lean/Conjectures.lean` and in the axiom audit `lean/ProofAudit.lean`. Both import only specific Mathlib modules. Every theorem uses only `propext`, `Classical.choice` and `Quot.sound` (`#print axioms` checked on the headline theorems), contains no `sorry`, `admit`, `native_decide`, custom axiom or `unsafe` declaration, and has no hypothesis standing for an unproved step.

Credit: the written arguments are from this result's research package. The `Green12Variance` modules (low-moment bound, about 1180 lines) are the earlier formalization. The `Green12Spectral` modules (about 3380 lines) are new and reuse its definition `Green12Variance.ladderCount`. They use Mathlib's finite-group characters (`AddChar`), its Hadamard three-lines theorem and its spectral theorem for real symmetric matrices. No earlier Lean formalization of either bound was found in `lean/` or `integrations/` on `main` or `research`, or among the prove2.me missions. The merged [Green 12 reduction](https://github.com/lefttosolve2/open-math-agents/pull/116782) of another project is conditional on two open hypotheses and is a different statement.

## Setting

Let $`G`$ be a finite abelian group, $`N=|G|`$, and let $`A\subseteq G`$ be nonempty with $`m=|A|`$ and $`p=m/N`$. The count `ladderCount A` is the number $`L(A)`$ of ordered pairs of 5-tuples $`(x_i),(y_j)`$ with $`x_i+y_j\in A`$ for $`j=i,i+1,i+2`$ modulo five. The uniform-measure Fourier coefficient is `ahat A χ`, equal to $`N^{-1}\sum_{a\in A}\overline{\chi(a)}`$.

For the general spectral theorem, `Host X Y` is a finite weighted bipartite host: positive weights $`e(x)^2`$ and $`f(y)^2`$ summing to one (the probability measures, every atom of positive mass), and $`W:X\times Y\to[0,C]`$ with all row and column means one. Its centred operator is $`\hat G(x,y)=e(x)f(y)(W(x,y)-1)`$, which is $`G`$ on $`L^2`$ of the two measures. `Host.ladder (n+4)` is $`t(H_k,W)`$ with $`k=n+5`$ rungs, row $`i`$ joined to columns $`i-1,i,i+1`$. The hypothesis `OpB gh s` says $`\lVert G\rVert_{\mathrm{op}}\le s`$. The quantity `Host.xx` is $`\mathop{\mathrm{tr}}((\hat G^{\mathsf T}\hat G)^2)=\sum_i s_i^4`$, identified with the sum of fourth powers of singular values by `SVDData.sum_gram_sq`.

## Formalized

Spectral theorem ([SPECTRAL.md](SPECTRAL.md), headline):

- `Green12Spectral.Host.spectral_ladder`: if $`s\ge0`$, `OpB gh s` and $`Cs\le 7/10`$, then for every even $`n`$ (so every odd $`k=n+5\ge5`$)
  $`(1+x)^{n}\big((1+x)^5-(11/8)^5x\big)\le t(H_{n+5},W)`$, with $`x=\sum_i s_i^4`$.
- `Host.one_le_bound`: the middle expression is at least $`1`$. `Host.one_lt_bound`: it is strictly greater than $`1`$ when $`x>0`$. `Host.xx_eq_zero_iff`: $`x=0`$ exactly when $`W\equiv1`$. Together these give the "strict unless $`W=1`$" clause.
- `Green12Spectral.green12_spectral`: for nonempty $`A\subseteq G`$, if $`\lVert\widehat{1_A}(\chi)\rVert\le\tfrac{7}{10}p^2`$ for every nontrivial character $`\chi`$ (hypothesis `hFour`), then $`p^{15}N^{10}\le L(A)`$. `green12_spectral_all` is the same for every $`A`$, the empty set being trivial. The cyclic shift of columns between the windows $`i-1,i,i+1`$ and $`i,i+1,i+2`$ is `ladderCount'_eq`. This is the abelian instance of the theorem with $`k=5`$, $`W(x,y)=1_A(x+y)/p`$, $`C=1/p`$.
- Proof components, all with full proofs: the trace expansion $`t(H_k,W)=\mathop{\mathrm{tr}}\tilde T^k`$ for the symmetrised rung operator (`ladder_eq_cyc`, `cyc_sum_eig`); the singular value decomposition and kernel decomposition of $`\tilde T`$ (`exists_svd`, `Tt_decomp`, `QT_ge`); the value $`\langle\rho,\tilde T\rho\rangle=1+x`$ (`quad_Tt_rho`); the Jensen-type bound `sum_f_le` and the convex split `convex_split`, which replace Schatten-norm and min-max arguments; the interpolation inequality `rt_ineq` (three-lines theorem) with its column bound `Ka_bound` and Hilbert-Schmidt bound `hs_bound`/`Kb_bound`; the Schatten-5 bound `lam5_bound`; the eigenvalue assembly `spectral_core`; and the scalar step `scalar_data`. The scalar step proves $`\alpha+\beta\le 11/8`$ with exact rational constants on a piecewise partition of $`s`$, not the tangent-line bookkeeping of the written proof, but with the same constant $`11/8`$.
- `Green12Spectral.fourier_bilin`: for $`g:G\to\mathbb R`$ with mean zero and $`\lVert\hat g(\chi)\rVert\le s`$, the form $`\sum_{x,y}\varphi(x)g(x+y)\psi(y)`$ is bounded by $`sN\lVert\varphi\rVert\lVert\psi\rVert`$. It is proved by Fourier inversion and Parseval from Mathlib's character orthogonality. `hostOf_opB` applies it to $`1_A(x+y)/p-1`$ to get $`\lVert G\rVert_{\mathrm{op}}\le\tfrac{7}{10}p`$, and `hostOf_ladder` identifies the host ladder with $`L(A)`$ up to the normalisation $`N^{-10}p^{-15}`$.

Low-moment bound ([VARIANCE.md](VARIANCE.md)), by the earlier formalization:

- `Green12Variance.green12_variance_bound`: for nonempty `A`, $`L(A)/(p^{15}N^{10})\ge 1+5\,(x+x^2+2z-\tfrac{\sqrt3}{2}d^2)`$ with the autocorrelation moments $`x`$, $`d`$ and the kernel moment $`z`$.
- `Green12Variance.green12_of_moment_condition`: if $`3d^4\le 4(x+x^2+2z)^2`$ then $`|A|^{15}/N^5\le L(A)`$.
- `Green12Variance.rk_fA`, `pentagon`, `triple_consec`, `triple_skew`, `I_single`, `I_adj`, `I_two`, `I_sq`, `ladder_eq` and `E5_Phi_lower`: the autocorrelation formula, the pentagon inequality, the two cubic terms, the exact first and second moments, and the five-fold expectation identity with its lower bound.

## Not formalized

- The quarter-density theorem for biregular hosts and odd ladder lengths ([QUARTER.md](QUARTER.md)), with its rectangle-positivity argument and exact degree-40 polynomial certificates ([QUARTER-CHECKS.md](QUARTER-CHECKS.md)). Nothing from this page is a formal component of it.
- The rooted operator bound and its consequences ([MOMENT.md](MOMENT.md)).
- The "flexible test" of Section 1 of [SPECTRAL.md](SPECTRAL.md) with the constant $`a^{1/5}+b^{1/5}`$ in place of $`11/8`$, and the large-$`C`$ statements there. Only the case $`11/8`$ is proved.
- The identification of $`x`$, $`d`$ and $`z`$ of the low-moment bound with sums of the fourth and sixth powers of the nonconstant Fourier coefficients. The spectral theorem is stated through the operator norm, not through these sums.
- General measure spaces with null atoms: the Lean `Host` has strictly positive weights, which is the finite-probability-space case after discarding null atoms.
- The sparse separation examples and exact scalar checks ([VARIANCE-CHECKS.md](VARIANCE-CHECKS.md)).
- The unrestricted Problem 12.

An agent reviewed the statements adversarially against the written proofs; this is not independent human review.
