# Erdős–Moser conjecture: current status and uniform-exclusion gap

**Checkpoint date:** 2026-12-11  
**Status:** open; not solved here  
**Issue:** https://github.com/1337isnot1337/solved-conjectures/issues/1331

## Exact target

The Erdős–Moser conjecture asserts that the only positive-integer solution of
```math
1^k+2^k+\cdots+(m-1)^k=m^k
```
is the trivial solution $`(k,m)=(1,3)`$. The campaign target is the full conjecture, not a fixed exponent or finite computational range.

## Prior-art/status audit

I found no accepted proof or disproof. Current primary literature still treats the classical equation as unresolved. Recent work includes:

- Mehdi-Nezhad et al., *Centres of mass, Steiner's theorem, and equations of Erdős–Moser type*, arXiv:2610.39315. Its open-problems section asks whether any solution with (k\ge5) exists.
- Mehdi-Nezhad et al., *A two-sided continued-fraction criterion for the Erdős–Moser equation and Erdős's 1949 problem*, arXiv:2611.28637. It improves the continued-fraction exclusion criterion by about (2.3\times10^9) without claiming a complete resolution.
- Gallot–Moree–Zudilin, *The Erdős–Moser equation ... revisited using continued fractions*, Math. Comp. 80 (2011), 1221–1237, DOI 10.1090/S0025-5718-2010-02439-1.
- Moree et al., *Moser's mathemagical work on the equation...*, arXiv:1011.2940.

The conjecture is substantially known in number theory and is not a newly manufactured numerical variant.

## Verified consequences

From the cited primary sources:

1. Any nontrivial solution has even exponent and the exponent is divisible by the established large universal divisor (the 2026 continued-fraction paper records the divisibility chain inherited from Moree–te Riele–Urbanowicz).
2. The 2026 centre-of-mass paper proves no solutions for even (4\le k\le24), and no solutions when (k) is a power of two at least (4).
3. The continued-fraction paper improves the previous exclusion benchmark by roughly (2.3\times10^9), but the remaining indices are not eliminated.
4. The classical question remains open; the paper explicitly lists unresolved cases in the related progression problem, including (k=5) and even (k=26).

These are partial exclusions, not a proof.

## Audited remaining gap

Congruence and divisibility arguments reduce a hypothetical nontrivial solution to a highly constrained even exponent and enormous (m), but do not contradict every admissible exponent. The continued-fraction method converts a solution into a special convergent/partial-quotient condition; checking more convergents gives only a larger finite exclusion unless one proves a uniform theorem ruling out all future admissible partial quotients. Centre-of-mass estimates constrain the location and number of terms but do not force impossibility in the full range.

The next defensible target is a uniform exclusion lemma combining the divisibility modulus with the two-sided continued-fraction inequalities, with all quantifiers in (m) and (k) explicit.

## Attribution and uncertainty

This note audits published results and claims no priority for a new theorem. The numerical improvement and structural exclusions are attributed to the cited authors. No independent proof of the full conjecture was found.

Primary sources:

- https://arxiv.org/abs/2611.28637
- https://arxiv.org/abs/2610.39315
- https://doi.org/10.1090/S0025-5718-2010-02439-1
- https://arxiv.org/abs/1011.2940
