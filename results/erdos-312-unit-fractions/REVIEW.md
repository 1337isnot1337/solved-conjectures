# Review and verification of the reciprocal-sum bound

The proof was developed by Codex in Cinna Davis's research project, building on Samuel Korsky's [October 2026 preprint](https://arxiv.org/pdf/2607.04157v2). The [initial reduction](https://github.com/1337isnot1337/solved-conjectures/commit/fd317dd28918d1aafc623ca261c2dab2e4af6973) and [prime argument](https://github.com/1337isnot1337/solved-conjectures/commit/4b6afe2010d2d357b2f543ff78c468087ca88620) are preserved on the research branch.

## What the proof establishes

The uniform exponent is $`\sqrt K\log K`$ with the logarithm outside the radical. The estimate takes every sufficiently large $`K`$ and imposes no lower bound on the number of terms beyond the mass assumption. The prime reduction preserves the original quantifiers by allowing padding of arbitrarily small total mass. Neither proof establishes the linear exponent. In particular, bounding composite multiplicities by the least prime factor is essential to the stated composite-only theorem.

## Mathematical review

A separate Codex session [reviewed both arguments at the second commit](https://github.com/1337isnot1337/solved-conjectures/issues/1343#issuecomment-7632777946) on 11 December 2026. It found no blocking mathematical error. The review covered the gap endpoint, the weights in the normal comparison, the rough-cofactor estimate, repeated rows in the integer minor, volume in the column space, and allocation across scales. The two proof files here differ from those reviewed only in their status wording. This is internal review. The [priority search](prior-art.md) is separate and bounded. No external referee or formal proof is claimed.

A useful consistency check is that the prime proof uses two different estimates. At the largest scale a fixed fraction of the mean pays for the entire frequency interval. At earlier scales, index $`j`$ has only a share of order $`(j+1)2^{-j}`$. Multiplying by the coefficient scale gives a decay exponent proportional to $`(j+1)x/\log x`$, exactly the order needed by the volume estimate. The constants are chosen before taking $`x`$ large.

## Finite checks

Run `python3 -I -O -B results/erdos-312-unit-fractions/verify.py` from the repository root. It uses only the Python standard library.

* The script enumerates all multiplicities from 0 to 3 on the denominators 2, 3, 4, 6, 8, 9 and 12. For the 1,088 positive-gap multisets it removes an optimal subsum and checks two orders of compression, including exact containment of reachable subsums.
* On 2,880 intervals with half-integer grid endpoints it compares the nearest-multiple calculation with an enumeration by cofactors and checks the bound on the number of multiples for each cofactor.
* It enumerates the probability laws for 116 primes at three scales, checking total probability, mean exactly 1 and both variance bounds with rational arithmetic.

These tests check finite identities used by the arguments. The dimension, Fourier integral and asymptotic estimates rest on the written proofs.
