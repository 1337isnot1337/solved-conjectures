# Review and sources for the cycle index of generalised wreath products

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3575)

## Exact target

Peter J. Cameron, Daniele A. Gewurz and Francesca Merola, [*Product action*](https://doi.org/10.1016/j.disc.2006.11.054), Discrete Mathematics 308 (2008), 386–394. We read the [preprint of 30 January 2004](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/product.pdf#page=16), not the journal version. Section 5 first asks:

> The obvious question now is to calculate, if possible, the cycle index, or at least the orbit-counting series, for a generalised wreath product.

After the two known orbit counts it continues:

> The main problem we wish to pose is to find a common generalisation of these two results to count orbits on $`n`$-tuples of an arbitrary generalised wreath product, or (better) to calculate its cycle index.

[Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/wreath-cycle-index/PROOF.md) counts the orbits on $`n`$-tuples for arbitrary factors and contains both earlier counts as special cases. Theorem 2 and Lemma 1 calculate the cycle index of a finite generalised wreath product and the modified cycle index of an oligomorphic one.

**What "calculate" means here.** The answer is an explicit finite sum over order-preserving maps into a partition lattice, not a closed formula. The number of terms grows quickly, and we make no claim about efficient computation.

## Proof review

- An OpenAI Codex session that took no part in the work passed the first version (SHA-256 `e0859316f15fc69846996451b0285ed37f06d2d7e58a6a3a822e14d8fe47d34f`), which proved Theorem 2 for finite groups. It then suggested a proof of Theorem 2 that counts fixed orbits and also covers oligomorphic groups. The page now uses that proof.
- Since the first reviewer had contributed, a second Codex session read the whole new version and passed it (SHA-256 `5cba082ac5fbba9f08decc94a1101c768bf8704c45f80a2c347a03cc24906132`). It checked the bijection between tuples and families of local maps, the independence of the group elements at different levels, the reduction of a cycle of blocks to a power of $`\tau`$, both parts of Lemma 1, and the special case of Parker vectors.
- After that reading the author changed only the notation for the least common multiple in two formulas, from `\operatorname{lcm}` to `\mathrm{lcm}`, because GitHub does not display the first form. No other byte changed. The published file has SHA-256 `3aeb1df7ee2e5d07d29d6671a09b25a00a551d4c7c7cc4960fce3cf9dfcfddbd`.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Computer checks

The proof uses no computation. [check_exact.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/wreath-cycle-index/check_exact.py) tests the formulas for finite groups. It lists all elements of the generalised wreath product and compares the result with the sums over order-preserving maps.

- The whole cycle index agrees for four pairs of small groups on all partial orders on two labelled points, and for three groups of order 2 on all five partial orders on three points up to isomorphism.
- For the four-element partially ordered set N the numbers $`M_\tau`$ agree for all $`\tau`$ on at most 6 points with four groups of order 2, and on at most 5 points with orders 2, 3, 2 and 2.
- Theorem 1 agrees for $`n\le3`$ in all these cases.

We planted four errors, one at a time: ignoring the action of $`\tau`$ on blocks, dropping one relation from the refinement above a point, a wrong sign in the expansion, and a wrong group action. Each made the script fail, both normally and under `python3 -O`. The script does not test the oligomorphic case, and the reviewing sessions did not run it.

## Earlier work

- [Bailey, Praeger, Rowley and Speed (1983)](https://doi.org/10.1112/plms/s3-47.1.69) introduced generalised wreath products of permutation groups and counted the orbits on pairs. [Praeger, Rowley and Speed (1985)](https://doi.org/10.1017/S1446788700026173) counted the orbits on $`n`$-tuples for $`n`$-transitive factors.
- The formulas for the cycle index of a direct product in its product action and of a wreath product in its imprimitive action are classical. Cameron, Gewurz and Merola explain how they give the cycle index for partially ordered sets that do not contain N.
- [Gewurz and Merola](https://cs.uwaterloo.ca/journals/JIS/VOL6/Gewurz/gewurz5.pdf) give the formulas for Parker vectors of direct and wreath products, which are special cases.

## Relation to Cameron's Problem 28

Our answer to [Problem 28 on Cameron's page](https://github.com/1337isnot1337/solved-conjectures/issues/3559) concerns one coefficient of the cycle index and uses the same idea. It is a separate published question with its own short proof, but the two results are not independent of each other.

## Search for earlier resolutions

The author searched on 27 December 2026. The search covered the titles of the papers that cite *Product action* or the 1983 paper on Semantic Scholar, web searches with several phrasings, DataCite including Zenodo, Crossref, GitHub code search, public collections of recent AI-assisted results, and the issues of this repository. We also looked at a [paper of September 2026](https://arxiv.org/abs/2609.34067) on the same groups, which does not count orbits. The first reviewing session searched the web separately. Neither search found an earlier answer for arbitrary partially ordered sets.

**Limits.** We did not read all citing papers. A bounded search cannot prove that no other solution exists.
