# Proof audit and finite checks for the pair-density theorem

**11 December 2026.** Author's check of [the pair theorem](pair-density.md), [the two-factor extension](affine-powers.md), and their prerequisites. See the [source comparison](pair-sources.md) for the boundary with earlier results. These written arguments have no independent review and no Lean formalization. The finite checks do not prove any limiting assertion.

[Research version](https://github.com/1337isnot1337/solved-conjectures/blob/2e7961c50b53cdcb08708fe0f57ff91a2da00ca5/research/erdos-727-factorial-divisibility/pair-checks.md) · [Discussion and history](https://github.com/1337isnot1337/solved-conjectures/issues/1196)

## Dependency chain

1. [Roots of an ergodic transformation](prime-roots.md) allow different factors and different roots. Only commutation with the common shift on the relevant factor is used. Comparing irrational frequencies requires fixed limiting functions. Without that restriction the individual frequencies could vary with the primes.
2. [Mixed moments at distinct prime slopes](stable-slopes.md) construct those factors and approximants. The residue-zero restriction and the prime average use different parts of each component. Both errors are included explicitly.
3. [The carry transfer](dilation-transfer.md) sets out the elementary digit estimates and a conditional theorem for general lengths. [The pair proof](pair-density.md) replaces every use of the conjectural hypothesis for two sites. It uses the unmarked smooth pair mean and a fourth moment only for **distinct prime slopes**. The special slopes have arithmetic structure. Almost-everywhere control for independently sampled slope quadruples would not alone control the additive quadruples left by Fourier integration.
4. [Two affine factors](affine-powers.md) change the residue class of the anchor and allow an arbitrary fixed number of carries at each prime. The result works for every pair with nonzero determinant, with no coprimality or sign condition on the constant terms.

## Points checked

**Rational spectrum.** For the roots lemma, reducing a rational relation modulo each large, distinct prime works after the finitely many real frequencies are fixed modulo rational numbers. On a higher Host–Kra factor, a vertical character from a subfactor occupies one vertical character space on the ambient system. Its ratio under each vertical translation is invariant under the ergodic shift, hence constant. Distinct subfactor characters stay distinct by conditional orthogonality. This justifies projecting before applying each root. Differencing uses a fixed shift of the common system, so the new inputs still converge. In the continuous-spectrum step, the rational projection could involve infinitely many eigenfunctions. Approximating first by one nilsystem with finite rational spectrum makes the spectral estimate valid.

**Order of limits.** A logarithmic window subsequence fixes the system first. Each finite tuple of slopes is fixed before applying the entropy estimate and the coprime averaging theorem. All estimates with constants depending on the product of those slopes are used only here. After moving the integration back to the original coordinate, this product does not multiply the approximation error. The roots lemma is applied on one fixed ergodic component along a subsequence of tuples. The final harmonic exceptional set need only work for this limiting process.

**Residues.** On every ergodic component the profinite coordinate has uniform law on each finite quotient, by translation invariance. The zero class is an ergodic component for the corresponding power of the shift. A factor ergodic for that power is independent of the class. Thus the restricted pullback preserves the factor's measure. Averaging the error at the nonzero residues costs at most $`p/(p-1)`$ times the full error. Using only a full-component approximation, without also controlling its error on the zero class, would leave a gap.

**Prime counting.** The sieve bound uses the four distinct planes over primes at least seven. Its error $`O(P^2 Z^6)`$ for $`Z=P^{1/20}`$ is smaller than the required $`P^3/(\log P)^4`$. Repeated primes leave at most two free variables. The logarithms in this fourth moment are necessary because the convergence from the ergodic argument has no rate.

**Digit direction.** For a simple prime factor, insufficient total carries imply insufficient carries at the levels retained in its band. A carry at a higher level can only help. The proof bounds failures from above and uses no independence between different primes or between the two sites. Fixed primes and repeated large prime factors are separated before applying the box bounds.

**Window versus natural density.** A bound on the initial logarithmic mean alone does not imply positive lower ordinary density. The proof works for arbitrary windows of diverging logarithmic length. A sequence witnessing lower natural density zero would give a sequence of such windows with vanishing weighted mean. No explicit ordinary-density constant is inferred.

**Why the argument stops at two.** With three input factors, amplifying at the first produces two shifted functions at the **same** prime slope. The distinct-prime argument for irrational frequencies then permits cancellations within that pair. The present proof cannot justify a fourth moment by pretending those slopes are distinct.

## Exact finite checks

Run `python3 -I -O -B results/erdos-727-governor-pairs/verify-transfer.py` from the repository root. The program uses integer arithmetic and explicit exceptions, so optimized mode does not disable its checks.

- Exact central binomial coefficients through index 2010 check 21,495 two-sided valuation translations, including prime powers and both successful and failed tests, plus 3,564 simple-prime boxes with the additional possible top carry.
- Five sets of affine coefficients give 6,048 checks of the simultaneous substitutions in the two forms and the binomial argument. For small primes not dividing the two relevant slopes, 180 period checks enumerate the complete residue sets for three frequency choices at each terminal level from two through four.

The only claims of these computations are the identities on the stated finite ranges. Neither completeness of a search for prior work nor correctness of the analytic proofs follows from the code.
