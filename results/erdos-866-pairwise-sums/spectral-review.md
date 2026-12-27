# Checks on the logarithmic estimate

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1364>

**Status.** This is a written partial theorem on the growth question. No computation is needed for the proof. The earlier Lean formalization of the threshold comparison does not verify the Fourier estimates, the distinct-label packing argument or the new bound.

## Independent mathematical review

Two other research sessions in the project read the proof independently on 27 December 2026. This is internal review by other AI sessions. There has been no external refereeing.

Both first examined the version for integer roots allowing repeated labels, SHA-256 `1fd2134a32cdcba4f2e246467e86ad7cd1cad9e7dc030658e066bb44dfc93037`. The revised proof, SHA-256 `81da682bef1f1d6326d0791e21b6ba4fbeeda4a1be062e5b1f8138f5ac42c2f5`, strengthens the statement to require distinct labels, gives the formerly cited threshold comparison explicitly, clarifies the opening definition, and credits Prendiville's smoothing argument. The analytic estimates are unchanged.

* Session 03 checked the Cauchy–Schwarz split in the small-coefficient recurrence, its iteration, the distinct terms in the even moment, both changes of variables on the cube, the convolution exponents and the closing numerical comparison. On the revised text the reviewer checked the increment exclusions, the exceptional rows, and the parity and range restrictions on the two new summands.
* Session 11 checked the lifted counts in the cyclic group, the normalization of the product, the estimates through the cutoff, the moment estimate including frequencies of order two, and the transfer to more roots and positive roots. On the revised text the reviewer checked that the new labels are all distinct and that the discarded-end estimate uses an already established result at a different root count.

Neither reported a remaining proof objection. These reviews covered the mathematics. The authors checked the cited papers and attribution separately.

The [reviewed proof](https://github.com/1337isnot1337/solved-conjectures/blob/85873c187812bb83377f68b93448b5fc2020bf24/research/erdos-866-pairwise-sums/spectral.md) and the published version differ in four places for math rendering. In the definitions of the three counts, each of the two line breaks moves from the end of a row to the start of the next. The domain in (4) and the definition of the intermediate spectrum use `\lt` for less than. The published proof has SHA-256 `eaabb6a8798df11024da2fdde2489254e9c79c8ecbad208af0efb9a83d3cd4a5`.

## Points to check in the proof

* The exceptional value of the autocorrelation is $`N/|B|`$. It is included in both the fourth moment and the high moment estimate. Bounding the autocorrelation at zero by the ordinary difference bound would give an incorrect argument.
* In the lower bound for the even moment only the first half of the frequency list needs to be pairwise distinct. The second half is a permutation of the negatives. Every chosen ordered list and permutation contributes a different term.
* The two opposite lists of four cube vertices are both independent and uniform within each list. The lists are dependent on one another. The estimate uses Cauchy–Schwarz between them.
* The large-spectrum approximation is nonnegative and bounded in second moment. Truncation gives a bounded function of mean at least one half. The exponent comparison at the last step is $`9/400\lt 1/32`$.
* For more roots the number of forbidden increments can depend on the fixed root count. This is why the estimate is stated for fixed $k$.

## Finite cross-checks

The [companion Python script](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-866-pairwise-sums/verify-spectral.py) uses integer arithmetic. It compares the exclusion rule to direct tests for distinct roots and distinct labels, then reconstructs all the labels including those involving prior shifts. On the cyclic group of order four, it enumerates nonzero functions with values in $`\{0,1,2,3\}`$ and checks the transform identities, moment bounds and final positive lower bound. Gaussian integers are represented by pairs of integers. These tests check the algebra in small cases only.
