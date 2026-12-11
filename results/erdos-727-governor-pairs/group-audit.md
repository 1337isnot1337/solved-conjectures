# Checks for the reduction to unmarked smooth blocks

**11 December 2026.** Author's audit of the [relative bound](relative-carries.md), the [grouped slope estimate](grouped-slopes.md) and the [progression comparison](progression-roots.md). Written proof only, without independent review or formalization.

## Scope and sources

The original targets, sources, claims and limitations of the literature search are in the [transfer audit](transfer-audit.md) and [pair source comparison](pair-sources.md). The relative bound concerns arbitrary fixed lengths. It improves the sufficient input from joint independence of many lists of affine forms to just positive logarithmic mass of the specified smooth block on some windows. A single smooth witness, or even an infinite sequence of witnesses with no density estimate, is insufficient for this deduction. The [pair theorem](pair-density.md) is unconditional because the logarithmic mass at two sites is known. Neither original conjecture in full follows from the estimates proved so far.

Further comparisons included recent results on joint Dickman laws and stable sets, and searches for governor runs, consecutive smooth blocks, relative carry estimates and orthogonality of powers for nilsystems. I found no earlier proof of this relative statement in those checks. The [OpenAI paper](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026) treats two sites. [McNamara](https://arxiv.org/abs/2312.08544) gives a counterexample to the general stable-set conjecture, which rules out inferring arbitrary runs merely from one-site density and stability. It does not address this relative carry estimate for actual smooth numbers.

## Points of potential failure

- **Changing the step of each group separately.** Such a change need not preserve the joint measure. The progression comparison uses it only to identify each marginal. The remaining coupling is constrained by simultaneous invariance. On lifting to fixed finite-dimensional nilsystems the proof deals with *all* invariant couplings.
- **Variation of the systems with the primes.** The approximation by continuous functions lives on the common starting system. Its error is bounded after lifting, using the unconditional single-coordinate marginals. Only then is the comparison of fixed connected nilsystems applied. Nilmanifolds may depend on the base point, fixed before taking the limit, and on a residue in a finite list.
- **Spectrum.** [Moreira and Richter's corrigendum](https://doi.org/10.1017/etds.2023.61) shows that simultaneously asserting no new eigenvalue on almost every progression system would be incorrect. The argument uses [Corollary 2.3](https://arxiv.org/abs/1609.03631) for integrated correlations at rational frequencies only. The orbit-wise irrational separation uses the top coefficient on the actual connected orbit closures at the fixed point, with no claim about inclusion in the spectrum of the ambient system.
- **Polynomial equidistribution.** [Green and Tao, Theorem 2.9](https://arxiv.org/abs/0709.3562) is used in one parameter with a fixed error tolerance. First the resulting finite set of characters is fixed. Large minimum primes then exclude rational leading coefficients for all of them. Orbit length is sent to infinity for fixed powers. No Diophantine rate uniform in powers is required. Compare the two-power work of [Flaminio, Frączek, Kułaga-Przymus and Lemańczyk](https://arxiv.org/abs/1609.00699).
- **Repeated indices.** The four-prime argument uses the moment comparison on distinct tuples, including the tuples satisfying the additive equation. Coincidences introduced by centering have probability at most six times the largest reciprocal class size. Small classes have negligible total weight on a dyadic block. Centering separately in each block means the constant terms must also be estimated block by block.
- **Densities.** The error in the relative estimate is additive and need not be small compared with a vanishing smooth-block mass. No assumption on how fast the smooth-block averages approach a limit is implicit. Positive mass on a subsequence suffices for existence. The statement about positive lower natural density uses all windows.

## Finite checks

A five-point rotation shows why a single unconditioned limit would be too strong for the roots comparison. Take addition of one on $`\mathbb Z/5`$, its $`p`$-th root given by addition of $`p^{-1}`$, the set $`\{0,1,2\}`$, and the shifts $`-1,1`$. Count the cases where both shifts land in the set for each of two roots, among the twenty choices of starting point and invertible averaging index. The counts for prime pairs $`(11,31),(11,7),(11,19),(31,17)`$ are respectively $`6,0,6,0`$. They agree with comparison within fixed residues, and would contradict a common limit independent of residues upon choosing larger primes in those classes.

The following arithmetic check also tested 38,880 residue lifts. It covers all admissible classes for the indicated sample moduli. These finite checks concern the arithmetic of the proof only.

```python
from math import gcd, lcm, prod

trials = 0
for d in range(1, 25):
    primes = [p for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31) if d % p][:3]
    Q = lcm(prod(primes), 210, d)
    for a in range(Q):
        if gcd(a, Q) > 1:
            continue
        for p in primes:
            L = Q // p
            b = a * pow(p, -1, L) % L
            assert b % d == a * pow(p, -1, d) % d
            assert (a - p*b) % L == L % d == 0
            trials += 1
assert trials == 38880

def both(x, n, p):
    return all((x + j*n*pow(p, -1, 5)) % 5 in (0, 1, 2) for j in (-1, 1))

def count(p, q):
    return sum(both(x, n, p) and both(x, n, q)
               for x in range(5) for n in range(1, 5))

assert [count(p, q) for p, q in [(11, 31), (11, 7), (11, 19), (31, 17)]] == [6, 0, 6, 0]
```
