# Author's checks of the two factorial-sum bounds

**11 December 2026.** These are written partial results on [Erdős #404](https://www.erdosproblems.com/404), with [source comparison](sources.md). I checked the proofs and the computations below. No independent mathematical review has been performed. The fixed-start theorem has since been [proved in Lean](FORMALIZATION.md).

## What needs checking in the argument

1. **Nonunit frequencies and composite moduli.** The [determinant argument](hankel.md) divides by no residue. Even at a nonunit frequency, multiplying it by an input unit leaves a nonzero residue. Column subtraction gives the required integer divisibility by powers of the entire modulus.
2. **Finite versus infinite recurrences.** A kernel vector with small last nonzero index need not control all the high moments. The extension uses agreement only through degree $`2d`$. The overlap uses one extra degree on the right, hence exactly the first $`2d`$ terms of the two infinite sequences. The least recurrence is taken after extension.
3. **Small multipliers.** The initial and final determinants in each constant-degree stretch have controlled ratio, but exceptional multipliers can be tiny. The growth estimate restarts on each intervening run. Rank loss is counted separately.
4. **The last jump.** In the [fixed-start argument](fixed-start.md), the row with index $`p^{2H}-1`$ does not pay for the entire next jump. It supplies exactly the $`2H`$ digits requested there. The initial row contributes no term of index zero.
5. **Averaging.** In the [tail estimate](tail-estimate.md) the distribution of the words is fixed using the point $`-p`$ before integration. The first crossing and the truncation of the exceptional set use only valuations preserved under the averaging translations. The derivative constraint can be inserted after integration on each piece. It need not preserve the integrand at an individual parameter.
6. **Independence and cancellation.** Taking absolute values too early would lose the prefix value constraint. Group the unit frequencies by reduction modulo $`p^m`$ first. The tail factor is independent of the prefix, including its derivative condition. The resulting sum over reduced frequencies is exactly the shifted nonnegative energy.
7. **Counting successful completions.** After fixing the past, two completions satisfying both tests yield a difference polynomial with the common old product factored out. Its derivative estimate accounts for differentiating that product. Evaluating at $`-p`$ kills all later rows. Thus every extendible choice lies in one residue class for the current row difference. The bound multiplies down the tree because the two current words are sampled independently of the past before testing extendibility.
8. **Two different limits.** In [sampling integer starts](integer-levels.md) one first fixes the prime, a finite collection of possible cuts and a bound on the prefix valuation. For a sufficiently large fixed depth $`D`$, all the low tests are periodic. The estimate for the higher levels includes the incomplete last period even when its modulus exceeds the whole interval. Only the separate estimate of $`b_p`$ lets $`p`$ grow.
9. **Open question.** Compactness in the word variable works at a fixed parameter. Density as the integer parameter varies does not supply a single integer at which every depth can be reached.

## Finite cross-checks

Run from this directory with Python 3.12 or later.

```sh
python3 -I -O -B check-identities.py
```

The [script](check-identities.py) uses integer arithmetic. The expected output is

```text
6720 minors, 2520 moment shifts, 162 growth identities, 93 rank drops
626 parameters, 22 orbits, 13 strict bounds, 334 changed integrands
```

The first checks include all maximal minors of the small rectangular matrices for the selected input strings, and determinant transitions for pairings supported on distinct integers. The second group checks the algebraic step of (2) on complete translation orbits at small moduli. It computes the sum at primitive frequencies by subtracting two collision counts with their orthogonality weights, once with the derivative test and once without. The sums coincide on every orbit even though the pointwise integrands often differ.

For that test the row law deliberately has just three options, omitting the row or taking one of its first two terms. This keeps the tail levels nontrivial. The small cases test the algebra of (2), which holds for any fixed row law under the stated valuation and translation constraints. They do not test asymptotic constants, the uniform row law used after (2), or any conjecture about unbounded gain. The proofs do not rely on the computations.
