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

## Extensions of 12 December

The first two proofs retain the review above. The [heavy-prime estimate](https://github.com/1337isnot1337/solved-conjectures/commit/3d74d83e0441dc42ed6cd2c423e5fc48378db7ee) and [curve estimate and application](https://github.com/1337isnot1337/solved-conjectures/commit/7670c191dda97b871c4514aeadaf9c1466cf0eb2) were developed in two later Codex sessions in the same project. These extensions have written proofs and author checks. No independent review, external refereeing or Lean verification is claimed for them.

In the [first extension](heavy-primes.md), a uniform random number of copies at each prime supplements a mixture of scales. This supplies decay even if the number of primes is too small to activate a scale of order $x$ with a fixed share of the mean. The two choices together respect the available multiplicities.

For the [curve estimate](curve-sieve.md), the count allows a different set of failed residue tests for every integer. The greedy selection loses at most a quarter of the prime rows in total. Grouping equal points by multiplicity before the Hilbert-function bound is important. It supplies a compensating inverse multiplicity in the bounds for degree and genus. The separator argument allows other positive-dimensional components in the hyperplane. The integral determinant uses coordinate functions, so its entries are integers on the points being counted.

In the [application](cube-threshold.md), a coarse count handles frequencies passing at least half the tests. The sharper bound is needed only when nearly all tests pass. For $`L=x^{1/3}(\log x)^8`$, the remaining primes of mass below $1/L$ cost $`O(x^2/L^3)=O(x/(\log x)^{24})`$. Smaller primes can still contribute up to one unit of mass each. This is why a count of those primes remains in the theorem.

Run `python3 -I -B results/erdos-312-unit-fractions/check_heavy.py` and `python3 -I -B results/erdos-312-unit-fractions/check_curve_sieve.py` with assertions enabled. The first checks the independent choices for 257, 512 and 1,027 primes. The second checks a grouped congruence example, determinant ranks, isolated-point separators and four two-scale mixtures. They test finite identities. The uniform Fourier bounds and the geometric estimates use the written arguments.
