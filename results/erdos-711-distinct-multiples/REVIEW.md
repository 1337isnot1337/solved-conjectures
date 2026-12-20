# Check of the prime reduction

**Scope.** Written partial theorem, 11 December 2026. The mathematical argument was developed with OpenAI Codex in Cinna Davis's research campaign. [Research version](https://github.com/1337isnot1337/solved-conjectures/commit/b702ff9e56617de849103fcf6f596eb56e7eb03f) · [Source and priority audit](PRIOR.md) · [Proof](transfer.md)

This is an author-side audit. It has no independent mathematical review or external refereeing. The theorem has since been [proved in Lean](FORMALIZATION.md). The finite checks do not enter the proof.

## Quantifiers and endpoints

The matching length is uniform over the position of the block. The CRT shift used for a selected collection of primes can depend on the collection and its chosen residues. A guarantee only for typical shifts could not be used in (1). The matching supplied for **all** primes at that shift restricts to distinct representatives for any selected subset.

A block of length $`h`$ has offsets from zero to $`h-1`$. The residue for a prime is taken in the half-open interval $`[0,p)`$, so only nonnegative multiples of the step can be added. Even if $`P(12n)=4nL`$, index $`L`$ is excluded. Allowing offset zero is necessary. In the original block the final required offset is at most $`d-1+(L-1)d=Ld-1`$. These facts prevent loss of a boundary point in either direction.

## Two possible sources of overcounting

1. **Different steps landing on one prime.** The rotation needs to separate the steps only after removing close pairs. For $`s=n`$ the expected number of pairs is $`(n-1)/2`$, strictly below half the number of steps. Removing one endpoint of each offending pair suffices even if pairs overlap. Equality at spacing $`1/(2n)`$ causes no problem because scaling by at least $`2n`$ separates the real numbers by at least one. The prime test then uses a single random scale. Summing probabilities does not require independent choices of the scale for different steps.
2. **Many rows passing through one original point.** Both the row and the time index may change when representing $`x`$. Nevertheless $`\{\alpha x\}`$ is fixed. The integer shift $`q`$ absorbs the time index as well as the carry and lies between zero and $`3L-3`$. For each shift the possible integer images lie in $`(R(\{\alpha x\}+q)-L,R(\{\alpha x\}+q)]`$. This costs at most $`L`$ integers and introduces no further factor for time.

The lower bounds for the size of each block's union apply to every subset of rows. Each subset can use its own witnessing rotation, dilation or translation. Only the numerical lower bounds are combined across the disjoint blocks. Hall's theorem is invoked once on their union.

## Arithmetic replay

Run `python3 -I -B check_transfer.py` from this directory with assertions enabled. The exact calculation tests rows through a common point with negative or zero starts, large common factors, minimum spacing, endpoint and nonintegral dilations, and full CRT blocks including the adjacent integers just outside the block. It also checks translated unions against directly enumerated multiples for consecutive small moduli. The expected output is

```text
288 rotation trials, 308 prime rows. Translation and CRT checks passed.
```

The prime number theorem is used only on intervals with fixed positive relative width. This replay tests the finite identities. It makes no estimate of the asymptotic constants.
