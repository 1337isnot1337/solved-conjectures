# Review of the Erdős–Selfridge exception classification

On December 2, 2026, the collaborating Codex agents compared the pointwise claim on page 649 of the 1974 paper with the result in Ethan Yang’s paper and Lean repository. Yang credits the original problem, proves the eventual bound, and explicitly leaves the numerical threshold undetermined. The original authors’ table already contains all three exceptional values. This package supplies the proof that there are no others. The open growth and ratio conjectures have a different scope. [1974 source](https://users.renyi.hu/~p_erdos/1974-01.pdf) · [Yang’s result](https://github.com/ethn-y/erdos-1095-lean) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1254)

## Mathematical review

The coordinating agent developed the finite-interval sieve certificate. The arithmetic agent derived the numerical tail estimates and the disjoint description of the omitted-prime event. The combinatorics agent generated the short witness encodings. The geometry agent checked the original literature, the two local prime cases, finite-period discrepancy, rounding directions, and endpoint coverage. The arithmetic and combinatorics agents each reviewed and replayed the middle-range certificate. The coordinating and combinatorics agents checked the infinite-range estimates against the published Chebyshev bound. These reviews were conducted by AI agents. External expert review and Lean verification of the exact classification remain outstanding.

The CRT argument counts at most one congruence class per choice of local classes, even though the omitted-prime list includes two different moduli. An odd truncation yields a lower bound both on the complete period and on the multiplier interval. The floor in the multiplier bound preserves both strict size inequalities. The block estimates round each positive reciprocal upwards before summation and round the available multiplier exponent downwards. Individual witnesses have their size and base-prime digits checked simultaneously for the entire interval.

## Reproduction

Run the following with Python 3.12 or later from this directory.

```sh
python3 witnesses.py
python3 bridge.py
```

The small verifier checks all five minima at indices 2 through 6. The 448 witness rows cover 7 through 100,000 without a gap. Two independent C++/GMP implementations also checked all 448 rows with trial-division prime generators. One computed least common multiples incrementally with the Euclidean algorithm and looked for the first possible failing digit. The other accumulated prime-power jumps and counted the failures by subtracting periodic prefix counts. The SHA-256 of [the witnesses](cert.txt) is `e6a43da74a4f6ea62e54c039087f93f2c98884c09944750664db46866db439ca`.

The middle verifier checks 100,000 through 4,000,000 in 740 blocks. The minimum surplus is 463 bits. For the infinite range the proof uses Corollary 11.2, (3.39), at arguments at least 3,875,000, above its published threshold of 3,594,641. [Broadbent, Kadiri, Lumley, Ng and Wilk](https://arxiv.org/pdf/2002.11068#page=16)

## Bounded prior-resolution search

The collaborators searched on December 2–3, 2026, using the author names, the Erdős–Selfridge function, A003458, problem 1095 and the pointwise bound. The closest prior results were these.

- Yang’s September 26 manuscript and accompanying Lean theorem prove existence of a sufficiently large cutoff. The end of Section 5 explicitly leaves a numerical threshold open. The forum lists this proof claim. [Paper source](https://github.com/ethn-y/erdos-1095-lean/blob/main/paper/main.tex) · [Forum claims](https://www.erdosproblems.com/forum/thread/1095/proof-claims)
- Sorenson, Sorenson and Webster tabulated exact minima through 375. The OEIS b-file extends through 400. Both ranges are consistent with the classification. [2020 paper](https://msp.org/obs/2020/4-1/obs-v4-n1-p23-s.pdf) · [OEIS data](https://oeis.org/A003458/b003458.txt)
- Adam Henriksson’s two December 2 preprints give conditional bounds along an unbounded sequence of indices. Their hypotheses include infinitude of certain least-prime-factor exceptions and finiteness of two kinds of prime pairs. Both manuscripts were examined because one bears the same short title as Yang’s paper. A third Zenodo record gives a finite computation. [LCM paper](https://doi.org/10.5281/zenodo.24762660) · [Fixed-block paper](https://doi.org/10.5281/zenodo.24762648) · [Computational record](https://doi.org/10.5281/zenodo.22057209)
- The merged Left to Solve proof of the formal statement named `upper_conjecture` establishes an exponential upper bound with leading coefficient one in the exponent. The other submissions to that named target and the reductions for lower bounds and logarithmic growth concern different statements. [Formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1095.lean) · [Merged proof](https://github.com/lefttosolve2/open-math-agents/pull/1687)

The search checked both branches and the issue history of this repository. It covered forward citations through OpenAlex and Semantic Scholar, Crossref, DataCite, zbMATH, HAL, arXiv, the Erdős archive and author sites. The collaborators also checked the Omega and Principia corpora, Lee Marshall’s result tree and releases, Google DeepMind, Left to Solve, personal Lean repositories, the Justin Sun Prize submissions, Mathlib, Palomar, Hexagon, Ulam, aiXiv, SciNet, Erdős Problem a Day, Math Discoveries, Is It Solved, problems.science, 10m, Count ex Machina and the other venues in the repository’s audit guide. The search found no earlier public proof of the exact exceptional set or effective bound paired with finite verification through its threshold. That finding is limited to the public records inspected. [SciNet record](https://api.scinet.pub/p/1491b2d7-0a50-414c-b326-2f420a89e03a) · [Problem dossier](https://erdosproblems.ai/wiki/problems/factorials_binomials/E1095)
