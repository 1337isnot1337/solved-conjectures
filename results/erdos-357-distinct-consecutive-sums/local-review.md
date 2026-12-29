# Audit of the local arguments

[Result overview](README.md) · [Prime lengths](prime-windows.md) · [Short sums](short-lengths.md) · [Issue 1349](https://github.com/1337isnot1337/solved-conjectures/issues/1349)

## Target and prior work

[Erdős and Graham, pp. 58–59](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=54) credit Erdős and Harzheim for the increasing-sequence problem. The [density question](https://www.erdosproblems.com/357) requires uniqueness across **all** nonempty blocks. In particular any two lengths, even when different, must give disjoint sets of sums. [Forbidding a single term to equal a longer sum](https://github.com/1337isnot1337/solved-conjectures/issues/1123) and [maximizing the number of distinct sums while allowing collisions](https://www.erdosproblems.com/356) are separate questions.

Yi Yu’s investigation of [fixed periods](https://zenodo.org/records/24765759/files/ext_erdosproblems_357_bigtheta_version_sc_ext2.pdf#page=2) and [one deletion](https://zenodo.org/records/24765734/files/ext_erdosproblems_357_bigo_version_sc_ext1.pdf#page=2) concerns particular structures in the terms. The new restriction in the polynomial corollary concerns the **partial sums**, with arbitrary bounded errors. The coefficients can depend on the length of the ambient interval. The proof does not assume periodic gaps. The short-sum construction changes the quantifier over the lengths tested, keeping the original ordering and integral range of the terms.

The [source inventory and search limits](https://github.com/1337isnot1337/solved-conjectures/blob/5484f9227927038f0d009c1e956a57f04992001e/research/erdos-357-distinct-consecutive-sums/sources.md), [finite audit](lower-review.md) and the two proofs describe the bounded search. The 12 December 2026 check included the author names, problem number, equivalent convex Sidon formulation, polynomial and short-length variants, recent papers, proof registries, the issue and PR history, and the catalogues on both branches. We found no earlier resolution of the unrestricted question. These results share one partial entry with the [finite lower bound](lower.md).

## Checks on the prime-length proof

- **Margins and starts.** The common-curvature argument trims both endpoints before applying the Chinese remainder theorem. The chosen shift costs at most half the common period times the curvature, plus at most half the curvature for offset rounding. The trimming also pays for the error in predicting the endpoints. Thus the resulting integer starts stay in the runs.
- **Limits.** The variable-curvature proof fixes the prime interval before passing to subsequences. There are only finitely many possible sets of retained primes. The phase approximation then chooses a fixed real shift, so the growing margins suffice even without an effective hitting-time bound.
- **Polynomial branches.** The common continuation path avoids the finite union of all scaled critical values. The leading coefficients of the continued branches can differ by roots of unity. The independence argument works over the cyclotomic field containing these factors. In the last rescaling, bounded degree makes coefficient convergence imply derivative convergence. The third derivative of the unscaled polynomial is $`O(1/N)`$, sufficient for the cubic remainders on runs of length $`\lfloor N^{1/3}\rfloor`$.

## Checks on the short-length proof

- The two endpoint floors change one block sum by less than one. A hypothetical collision therefore puts the two logarithms within the tolerance used in (2). The half-unit in the choice of scale separates even and odd length differences. The small case with shorter length two is handled separately.
- The box argument gives a subsequence only. The bound for **every** sufficiently large order uses the separate integral estimate. Unique prime factorization separates all nonzero frequencies from zero. The tail estimate removes one factor at a time so that it keeps the small product of the other constant terms.
- The positive density is relative to the bound on each term. The construction guarantees uniqueness only through the stated cutoff. The final example exhibits an actual longer collision.

Run the two integer and rational arithmetic checks from the repository root.

```sh
python3 -I -B results/erdos-357-distinct-consecutive-sums/check_prime_windows.py
python3 -I -B results/erdos-357-distinct-consecutive-sums/check_short.py
```

The [prime script](check_prime_windows.py) tests 8,788 triples of phases and finds a collision for every one of 1,000 rounded quadratic examples. The [short-sum script](check_short.py) encloses the exponential floors and checks all the indicated block sums for four finite examples. Neither script proves the limiting estimates.

These were author-side checks. No independent mathematical review, external refereeing or Lean verification is claimed. The [research proof of the obstruction](https://github.com/1337isnot1337/solved-conjectures/commit/d33cae849fe570e22d28bb9315bb4f8294dd2aec) and [the construction](https://github.com/1337isnot1337/solved-conjectures/commit/5484f9227927038f0d009c1e956a57f04992001e) were developed by Cinna Davis with OpenAI Codex.
