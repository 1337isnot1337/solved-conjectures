# Verification and sources for the ordinary inversion inequality

[Theorem and proof map](INVERSION.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1689)

## Source and scope

The statement is [Conjecture 4.1(ii), p. 11](https://arxiv.org/pdf/math/0412222#page=11) of W. M. B. Dukes, *Permutation statistics on involutions*, [arXiv:math/0412222v1](https://arxiv.org/abs/math/0412222v1), 11 December 2004. The [journal record](https://doi.org/10.1016/j.ejc.2005.07.014) is *European Journal of Combinatorics* 28 (2007), 186–198. I checked the journal metadata and used the primary arXiv text for the statement. I could not access the full journal text directly.

The statistic is ordinary inversion number over all involutions including the identity. [Dukes, Proposition 2.8](https://arxiv.org/pdf/math/0412222#page=6) records the recurrence from Désarménien cited there. The [finite proof](FINITE.md) also derives it directly. The source also treats the narrower fixed-point-free family. The conjecture asks for the determinant with indices two apart. No log-concavity of the interleaved sequence is claimed. Neither part (i) on major index nor parts (iii)–(v) on signed permutations enter this proof.

[S. B. Hart and P. J. Rowley](https://doi.org/10.1016/j.jpaa.2022.107190), *Lengths of involutions in finite Coxeter groups*, *Journal of Pure and Applied Algebra* 227 (2023), 107190, give the same problem as [Conjecture 6.1(a), p. 17](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=17). The group on $`n`$ letters is of type $`A_{n-1}`$ and Coxeter length there is inversion number. The even profile includes length zero. Trimming or adding terminal zeros does not change the required inequalities.

## Reproduction

Use Python 3.12 or later with the standard library, and GCC or Clang with C++20 and unsigned 128-bit integer support. Run from this directory.

```bash
out=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic check_determinants.cpp -o "$out/det"
"$out/det"
python3 check_inversion_bounds.py
python3 check_inversions.py
```

- [check_determinants.cpp](check_determinants.cpp) is the finite part of the proof. It proves 11,444,846,600 comparisons for $`4\le n\le4095`$ by integer arithmetic with one-sided enclosures. See [the error analysis](FINITE.md) for the precise implication of the success test. The two ties at rank 4 and the two at rank 6 are handled exactly.
- [check_inversion_bounds.py](check_inversion_bounds.py) is the other computational part. It verifies both rows of [the Fourier lemma](FOURIER.md), all seven final margins and two auxiliary calculations in [the middle range](MIDDLE.md), and 1,510 intervals in [the low-inversion argument](LEFT.md). The checker rounds upper bounds up and lower bounds down. The floating-point output in this script is for display only. [The upper tail](RIGHT.md) needs no numerical search.
- [check_inversions.py](check_inversions.py) is a separate cross-check. It uses Python integers and a subtractive window recurrence. It checks 2,603,380 comparisons through rank 250, and compares with direct enumeration of 757,584 involutions through rank 13, counting the empty permutation.

OpenAI Codex developed this proof and ran the checks for Cinna Davis’s project on 12 December 2026 UTC. The Python checks passed under Python 3.12.3. GCC 13.3.0 and Clang 17.0.6 gave identical output on x86-64 Linux. The Clang run used `-std=c++20 -O3 -Wall -Wextra -pedantic -fsanitize=undefined -fsanitize-trap=undefined`. Both ended in `certified` and listed only $`(4,2),(4,4),(6,3),(6,5)`$ as ties. There has been no independent mathematical review or Lean verification.

## Author audit

Here are checks of points at which the reductions could change the problem.

- The recurrence deletes the last position together with its partner. Each edge digit is odd, including the digit on an edge of size one. The signs of the inversion parity and matching cardinality therefore agree. Normalization by the same value $`F_n(z)`$ and the powers of $`z`$ cancel in the geometric-mean test.
- The switching proof uses unconditional covariance. Its application in the central range retains the probability of the target parity explicitly. The bound on mean displacement is taken around $`i`$ before restricting the event. Using the same covariance bound directly under parity conditioning would need another argument.
- The reversal at the right end attaches the cost $`j-1`$ to vertex $`j`$. Changing the uncovered count by two flips the deficiency parity. Thus fixing parity requires a congruence modulo four on that count. For odd $`n`$ the coefficient one step below the degree is zero. The minimum deficiency three in one parity is accounted for, including the comparison with that zero.
- The left approximation changes both label laws and matching weights. It is defined on labeled matchings, so the original law is recovered by conditioning, with the stated error in total variation. The mean shifts under this conditioning. The proof includes that shift and keeps the entire second half of the Fourier interval. The Bernoulli representation of the edge count is used to represent the digit sum only on the homogeneous suffix.
- Each large rank is covered by the three closed ranges of the log tilt. The direct endpoint estimates cover the indices at which a variance lower bound could fail. The finite certificate stops immediately before the unbounded argument begins.

## Earlier work and search limits

I checked [the author’s publications](https://maths.ucd.ie/~dukes/), [Hart’s slides](https://mathshistory.st-andrews.ac.uk/Groups/2013/slides/hart.pdf#page=24), [the earlier Hart–Rowley version](https://arxiv.org/abs/1403.7506), [MathDB 378780](https://mathdb.com/p/378780/conjecture-on-log-concavity-and-unimodality-of-involution-st) and the 26 Semantic Scholar forward records for Dukes, including their available abstracts and relevant papers. In particular,

- [Dahlberg](https://arxiv.org/abs/1709.08252) treats pattern classes and discusses the failure of unimodality of the interleaved row.
- [Schubr](https://doi.org/10.5281/zenodo.25030971) studies the distribution with a fixed number of transpositions. Summing the distributions presents a separate problem.
- [Ahmia, Ramírez and Villamizar](https://arxiv.org/abs/2505.01550) study inversion statistics on colored permutations, including total inversions.
- [The twisted involution paper](https://arxiv.org/abs/2609.08000) proves rationality results. [Yang and Zhao](https://arxiv.org/abs/2612.10924) consider descent and major-index questions for pattern classes.

The [issue record](https://github.com/1337isnot1337/solved-conjectures/issues/1689) gives further details. Searches used the authors, arXiv and DOI identifiers, statement numbers, parity, inversions, log-concavity, length profiles, matchings and q-Hermite recurrences. I checked [the repository’s prior-art venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md), including DataCite and the deposit sites, Omega issues and problem records, Principia, Lee Marshall, formal-conjectures, Mathlib, open-math-agents, other proof catalogues and personal repositories, forums, author sites and indexed posts. I also checked the two project branches and issues and pull requests. Some searches were limited to titles, repository paths or indexed material. OpenAlex rate-limited the forward searches. I did not find an earlier resolution in these checks through 12 December 2026. The search cannot exclude unindexed work.
