# Step-two log-concavity of inversions in involutions

**Research in progress** for [#1689](https://github.com/1337isnot1337/solved-conjectures/issues/1689). The unrestricted statement remains open in this checkpoint.

For $`n\ge4`$ let $`a_{n,i}`$ count the permutations of $`n`$ letters that square to the identity and have exactly $`i`$ inversions. [W. M. B. Dukes, *Permutation statistics on involutions*, Conjecture 4.1(ii), p. 11](https://arxiv.org/pdf/math/0412222#page=11) asks whether

```math
 a_{n,i}^2\ge a_{n,i-2}a_{n,i+2}
 \quad\left(2\le i\le\binom n2-2\right).
```

This is also the ordinary type in [Hart and Rowley, Conjecture 6.1(a)](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=17), with the rank shifted by one. The two parities are tested separately and the identity is included. Log-concavity for each conjugacy class would leave an issue with mixed determinants after summing. Even the two summands in the usual last-letter recurrence can give a negative mixed term.

- [Finite certificate](FINITE.md) proves the assertion for $`4\le n\le4095`$. Only four ties occur in this range. [The certifier](check_determinants.cpp) uses integer arithmetic with an explicit enclosure at every addition. [A Python cross-check](check_inversions.py) enumerates small involutions directly and uses exact sliding sums for small rows.
- [Tilted matching model](PATH.md) gives an edge characteristic function bound, a fourth moment estimate, and a variance estimate for the random locations of the conditional means, valid for all positive tilts.
- [Second differences](FOURIER.md) gives an explicit estimate for independent sums. [The middle range](MIDDLE.md) proves the strict comparison for every $`n\ge4096`$ and every index $`i`$ whose mean-matching tilt has $`-1/80\le s\le\log 2`$. The constants are checked by [a Python script](check_inversion_bounds.py) using rational arithmetic.
- [High inversion counts](RIGHT.md) covers the final 128 places and every mean-matching tilt with $`s\ge\log2`$. The low-inversion end with $`s\lt -1/80`$ remains to be handled.

## Verification and scope

On 12 December 2026 UTC, the author ran the commands in [the certificate](FINITE.md) on x86-64 Linux with Python 3.12.3 and GCC 13.3.0. The finite check covered 11,444,846,600 determinants. The four equality cases agree between the two implementations. Clang 17.0.6 with `-O3 -std=c++20 -Wall -Wextra -pedantic -fsanitize=undefined -fsanitize-trap=undefined` produced identical output. The rational estimates passed under Python 3.12.3. No independent mathematical review or Lean verification has been performed.

The [claim and search record](https://github.com/1337isnot1337/solved-conjectures/issues/1689) documents the primary preprint, journal metadata, cross-checks and access limits. The question is distinct from [the signed inversion statistics](https://github.com/1337isnot1337/solved-conjectures/issues/1684) and from classwise unimodality. The bounded literature search did not locate an earlier resolution.
