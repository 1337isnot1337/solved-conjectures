# Gilbreath’s conjecture: interior prime windows

**Status:** Partial result on an open problem.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves both theorems from two published theorems, which are explicit hypotheses, and checks the finite witness below without hypotheses. Direct written audit only; no independent review or priority claim.

For the actual consecutive primes, a sieve gives a power of logarithmic rarity for small or two-valued row blocks at every fixed depth and window length. Lacunary consecutive-prime tuples give a contrasting family of arbitrarily large positive interior windows. Neither statement controls the growing-depth left diagonal.

**Finite verification.** [Lilian Delaveau’s 5 December paper](https://github.com/lilian-miakito/gilbreath-conjecture-paper/blob/5fb4c043db907ce16d21f374227811ebbac44f2f/1e16-verification/paper/finite-verification.pdf) reports verification for primes below $`10^{16}`$ and stabilization order 969. We checked the [specific witness](https://github.com/lilian-miakito/gilbreath-conjecture-paper/blob/5fb4c043db907ce16d21f374227811ebbac44f2f/1e16-verification/results/deepest-witness.csv) by sieving the interval from 1693182318736717 to 1693182318771707 and taking successive absolute differences. These 969 consecutive primes give 4 at depth 968. This is an interior entry, so it does not contradict the conjecture about the first entry of each row. We did not repeat the full computation.

[Proof and audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/513)
