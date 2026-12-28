# Review and sources for Parker vectors of generalised wreath products

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3559)

## Exact target

[Problem 28, "Parker vector of generalised wreath product", on Peter J. Cameron's problem page](https://cameroncounts.github.io/web/problems/oldprob_sta.html):

> Is it true that, if the factors of a generalized wreath product have pairwise coprime orders, then the Parker vector is independent of the poset used in the construction but depends only on the factors?

The [proof page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/parker-vectors-wreath/PROOF.md) shows that this is true. It also shows that the condition on the orders is necessary, and gives a formula for the Parker vector without any condition.

## What was known before

- Daniele A. Gewurz, *Sui vettori di Parker e concetti correlati*, thesis, December 1998 ([copy](https://www.academia.edu/45399208/Sui_vettori_di_Parker_e_concetti_correlati)). Proposition 1.2.1 gives the Parker vectors of direct products and wreath products, and the paragraph after it notes that they agree for coprime orders. The first reviewing session read these pages and told us about them. We could not open the thesis ourselves. The same two formulas are quoted in [Gewurz and Merola, *Sequences realized as Parker vectors of oligomorphic permutation groups*](https://cs.uwaterloo.ca/journals/JIS/VOL6/Gewurz/gewurz5.pdf), Section 2, which we read.
- By repeated use these formulas answer Cameron's question for every partially ordered set that is built from single points by disjoint unions and ordinal sums. What is new here is the general case, the formula with chains and the necessity of the condition.
- Cameron attributes to Julian Gilbey the observation that $`G\wr H`$ and $`H\wr G`$ have the same Parker vector.

## Proof review

- An OpenAI Codex session that took no part in the work passed the first version (SHA-256 `3af5d9c725bff7a301d517a4bd68d35332438020ea4520a57c159d0a2a2adf0e`), which proved part 2 of the theorem. It found the thesis above and suggested the formula in part 1.
- Since the first reviewer had contributed, a second Codex session read the whole new version and passed it (SHA-256 `67a379662d981300fb10098f05bf7f7739702ab366a1ba68d711ca9ec3c0c41e`). It checked the proof of Parker's lemma, the independence of the random elements at different levels, the induction over chains, and both directions of part 2.
- After that reading the author changed only the notation for the least common multiple in one formula, from `\operatorname{lcm}` to `\mathrm{lcm}`, because GitHub does not display the first form. No other byte changed. The published file has SHA-256 `9b3d9ead4095ac6b3571ac8661bf6c84867f22e82ab3e2f06c3baf164aa814ee`.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Computer checks

The proof uses no computation. [check_exact.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/parker-vectors-wreath/check_exact.py) lists all elements of generalised wreath products of small groups over partial orders on two, three and four labelled points. It compares the Parker vector with the formula in part 1, and it checks that the product formula holds exactly when incomparable factors have coprime orders. For small groups it also counts the orbits on cycles directly. Partial orders whose group is too large are skipped, and the script prints how many were checked. The four-element partially ordered set that Gewurz's formulas do not reach is included. We planted three errors, one at a time: a minimum over chains instead of a maximum, a wrong condition in part 2, and a wrong group action. Each made the script fail, both normally and under `python3 -O`. The reviewing sessions did not run the script.

## Relation to the cycle index

The [cycle index of a generalised wreath product](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/wreath-cycle-index/README.md) contains the Parker vector as one family of coefficients. The two results share their main idea.

## Search for earlier resolutions

The author searched on 27 December 2026. The search covered Cameron's problem page and blog, web searches, DataCite including Zenodo, Crossref, GitHub code search, public collections of recent AI-assisted results and the issues of this repository. The first reviewing session searched separately and also looked at the text of Gewurz's thesis and at papers of Gewurz and Merola. Neither search found an answer for arbitrary partially ordered sets.

**Limits.** A bounded search cannot prove that no other solution exists.
