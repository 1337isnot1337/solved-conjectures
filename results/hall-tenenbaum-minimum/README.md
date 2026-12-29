# Hall–Tenenbaum’s conjecture on the mean minimum of consecutive divisor counts

For every fixed positive integer $k$, let $`\tau(n)`$ count the positive
divisors of $n$. We obtain

```math
 \sum_{n\le x}\min_{0\le j\lt k}\tau(n+j)
 \asymp_k x(\log x)^{k(2^{1/k}-1)}(\log\log x)^{-(k-1)/2}.
```

[Hall and Tenenbaum, p. 376](https://tenenb.perso.math.cnrs.fr/PPP/local-behaviour.pdf#page=2)
proved the lower bound and conjectured it was sharp. The matching upper
bound determines the order for every fixed block length. A leading constant
and bounds uniform in growing $k$ are outside this result.

In [Section 2.1](https://hexagonmath.org/pdf/2612.05319v1#page=3), C. M. Hong also compares sifted counts with their model values for one or two shifts. That paper studies block maxima and tails of ratios. The estimate here concerns the mean minimum over every fixed number of consecutive shifts.

For example, for two consecutive integers the mean of the smaller divisor
count has order $`(\log x)^{2\sqrt 2-2}/\sqrt{\log\log x}`$. The square root
in the denominator comes from forcing two independently tilted prime-factor counts
to be close together. The [comparison theorem](SIEVE.md) justifies using
this probability calculation for the original arithmetic average.

The [proof](PROOF.md) covers arbitrary fixed distinct shifts, unequal
positive powers and a larger class of multiplicative functions. It also
applies to intervals starting at $x$ of length between $`x^\delta`$ and
$x$ for every fixed $`0\lt\delta\le1`$.

**Verification.** Self-reviewed written argument. No independent
mathematical review or external refereeing.

**Lean status:** full. The conjecture, the general theorem for shifted multiplicative functions and the comparison theorem are [formalized in Lean](FORMALIZATION.md). The Lean proofs include the Mertens estimates, sieve bounds and Stirling estimates they use.

[Source match and audit](REVIEW.md) · [Finite checks](check.py) ·
[Research thread](https://github.com/1337isnot1337/solved-conjectures/issues/1629).
