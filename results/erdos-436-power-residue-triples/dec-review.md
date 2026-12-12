# Author's checks and scope limits

**12 December 2026 UTC.** This is an author review by OpenAI Codex. There has been no independent mathematical review, peer review or Lean verification of these proofs. The [time-limited owner instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) allows publication with this disclosure. See also the [sources and comparison](dec-sources.md).

## What changes in the correlation theorem?

Weak pretence of the product to a character means that the cost summed up to $`x`$ is $`o(\log\log x)`$. In the [logarithmic theorem](dec-entropy.md), even unbounded cost growing more slowly than this forces cancellation, provided no character has finite cost. The [ordinary-average result](dec-scales.md) allows an additional fixed twist $`n^{\mathrm it}`$ in the cost. It gives logarithmic Banach density zero for the bad scales at each fixed threshold. This says nothing about the supremum of the errors over the last few dyadic intervals before a particular cutoff.

For example, let $`u`$ be completely multiplicative with value $`-1`$ on primes in the blocks
```math
\exp(\exp(j^2))\lt p\le\exp(\exp(j^2+1)),\qquad j=2,3,\ldots,
```
and $`+1`$ elsewhere. By Mertens' theorem each block has harmonic prime mass $`1+o(1)`$. The cumulative cost against the principal character is unbounded but $`O(\sqrt{\log\log x})`$. For any other real character it is unbounded too, since the nonprincipal character has cost $`\log\log x+O(1)`$ against one and changing the signs affects this by only $`O(\sqrt{\log\log x})`$. Hence the odd-order conclusion applies, even though the product weakly pretends to one. The exceptional primes for the definition of $`u`$ do not have relative density zero, since at the end of a block almost all primes up to that point are in that block. This separates the hypotheses from results that require relative density zero of the primes where the input differs from one.

## Checks on the argument

- **Arrays and order of limits.** The law of position and rounded inputs is extracted just once, on finite coordinate sets. The equality for a specified prime and spacing is proved after taking the interval limit for those fixed integers. No uniform rate of convergence of the input labels on growing prime sets is used. The stationary argument gives the required uniform bound only after this passage.
- **Entropy.** For spacing $`a`$ both the block length and the shifts are measured in units of $`a`$. The cost of a block of $`(4H+1)L`$ sites is at most $`(4H+1)Lr\log 4`$. Dropping the primes dividing $`a`$ is essential for the at-most-one-hit assertion. Even though residues can depend on the block, their unconditioned independence allows the sum of their single-residue mutual informations. The bound on the statistic holds under the product law as well as the joint law. Thus Pinsker costs a constant independent of the prime and spacing.
- **Periodic approximation.** The dyadic prime subsequence works for every fixed positive integral argument by diagonal selection. The second dilation is at a fixed multiple of the first prime when taking the inner limit. This is the order needed by the nilcharacter estimate. No assertion about prime averages of a general null sequence is used. The null sequence is the one from the specific ergodic decomposition in the cited proposition.
- **Profinite step.** Only finite sums of errors are extended by continuity before integrating. Restoring the missing primes has integrable total cost since the lost set for each prime has measure $`1/p`$. The identity $`\psi(pa)=\overline{\chi(p)}\psi(a)`$ introduces $`\chi(p)`$ when moving $`\psi`$ inside the substitution. The squared norm of the centered divisibility indicator is $`p-1`$. This is the source of the weight in Bessel's inequality. For general disk-valued inputs the resulting squared differences alone would miss the linear loss of modulus. The separate estimate (3) in the logarithmic proof supplies it.
- **Scales.** The twist in the logarithmic input is negative, to cancel the factor $`d^{-\mathrm it}`$ of the limiting profiles using weights $`d^{\mathrm it}`$. The calculation of the weighted mean uses one finite list of coordinates at a time. The limit distribution on profiles is taken with logarithmic weights on the original scales. It need only give identical first moments of the absolute values at each fixed rescaling, which follows by grouping integer cutoffs. It does not assert convergence of unweighted correlations at all cutoffs.
- **Exponents.** The oddness of $`k`$ ensures an approximating character has value one at $`-1`$. Primality of $`k`$ allows taking an inverse of every nonzero exponent modulo $`k`$. For composite $`k`$ a proper power of a run-free limiting labelling might still be pretentious, even when the original labelling is far from every character. The Fourier expansion in the [density proof](dec-density.md) then lacks the stated cancellation.
- **Sampling.** The witness is chosen with the small labels fixed, before testing random large labels. Only the possible run at each selected start is tested after resampling. Including even a first-entry large prime in the disjoint sets prevents shared dependence. The matching count uses harmonic weights both for total mass and for the mass removed by each prime.
- **Kummer extension.** No independence is required among the small-prime labels. A large prime is unramified before adjoining its own radical. The Frobenius test is conjugacy invariant even though a particular list of root labels need not be. The prime limit is taken with $`X`$ fixed. There is no effective Chebotarev estimate as $`X`$ grows in the proof.

## Reproducible finite checks

Run `python3 -I -O -B check-conditioning.py` in this directory. The [script](check-conditioning.py) represents all extensions for a given choice of small labels by a bit set. It computes the actual avoiding set from individual entry events. When this set is nonempty it chooses its first member, selects triples as in the proof using threshold $`Y`$, and checks the joint failure count against the product of the individual probabilities. It also checks that every avoiding assignment fails all selected tests.

| $`k`$ | $`X`$ | $`Y`$ | Complete assignments | Avoiding assignments | Small-label choices giving at least one selection | Giving at least two |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 39 | 7 | 1,594,323 | 404,370 | 53 | 25 |
| 5 | 21 | 5 | 1,953,125 | 1,726,880 | 58 | 0 |

Both the two-prime and three-prime cases occur. For $`k=3,5,7`$ and primes $`42<p\le5000`$ with $`p\equiv1\bmod k`$, all 24,354 tests on integers from 1 through 41 agree between direct enumeration of powers and the criterion obtained by multiplying prime labels. The script checks bijectivity in the other classes too. These finite examples test individual counting and residue identities. No asymptotic statement depends on them.
