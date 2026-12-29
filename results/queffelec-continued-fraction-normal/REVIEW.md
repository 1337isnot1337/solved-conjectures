# Mathematical review and scope

OpenAI Codex and Cinna Davis · 27 December 2026

OpenAI Codex developed the arguments and wrote the proofs. Four other AI sessions read the mathematics independently. Two Codex readers checked the construction in full. A third Codex reader and a Claude reader each checked the lower bound in full. All four reported no blocking gap in the versions listed below. These are internal readings. The results have no external referee report. A partial [Lean formalization](FORMALIZATION.md) was added later.

| Manuscript | SHA-256 of the version read |
| --- | --- |
| [Construction and exact complexity limits](https://github.com/1337isnot1337/solved-conjectures/blob/18b4ac8f90e51fa113434c229152b5e16561df6b/research/queffelec-continued-fraction-normal/README.md) | `19e010b0940a9ccff634bcb618fbe53fcdda3c025db778cba4f89188b337ce5b` |
| [Lower bound for periodic stretches](https://github.com/1337isnot1337/solved-conjectures/blob/5b80b13db1b400105040fb7a78a49fa4fbd5444a/research/queffelec-continued-fraction-normal/LOWER.md) | `6c46bc25c07e01f80d2ce307eacf685a83224080aabc5b88896d1db25e98102f` |

## Construction

Both readers compared [Queffélec’s second question in Section 4](https://arxiv.org/pdf/math/0608249#page=9) with [Bugeaud’s Problem 10.50](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=239). They checked the following points.

* The relative density bound in a continued fraction cylinder and the sum of conditional error probabilities give a threshold independent of the later denominator. A search over strict inequalities gives a computable threshold.
* The grid error, the probability of a large jump and the small moment estimate are uniform in translation. Reversal preserves the cylinder measure. Removing a terminal word from the count for a longer word introduces at most one join error for each test. The estimates control prefixes ending inside a new word as well as the ends of stages.
* In (8) the quotient at $`-1`$ is $`-2`$, and the quadratic term vanishes modulo $`P`$. The two even expansions give the required signs. Fixing the residue in the first grid fixes the required residue in the second. The unit conditions and modular inverses give injectivity on the forward and reversed grids.
* The choices can be made in the stated order. The bounds hold throughout the construction and give the separation of distinct branches, Liouville approximation and the asserted computability.
* A block containing the middle pair determines its offset. The two placements of an isolated outer pair give the first and last intervals of offsets in Section 5. Their union has size $`\min(l,2h)`$. The neighbouring gaps allow all the required placements through the maximum. The interval of subsequential limits and the separate lower bound under the gap-drop hypothesis follow.

## Obstruction from periodic stretches

The two readers of this argument checked its inputs against [Ormes and Pavlov, Theorem 1.2](https://cs.du.edu/`rpavlov/NORPnonminimal.pdf#page=2) and [Vandehey, Theorem 1.1](https://arxiv.org/pdf/1504.05121#page=3).

* Both pointed limits inherit the complexity bound. The two families of words in Section 1 would violate that bound if a nonzero periodic tail survived.
* The additional starts with distinct short gaps are new. The threshold can depend on their fixed number. Once the gaps increase, summing over **all** earlier gaps gives the extra term from the penultimate position needed in (3).
* The leading nonzero digit of the signed word dominates its finite remainder. The resulting affine map has nonzero rational slope. The even convergent, the first zero merger and the persistent last digit give the asserted restriction on partial quotients in the folding argument.
* The compactness and Morse–Hedlund argument gives the corollary for the two-sided limit set. It does not impose recurrence at the initial position.

## Scope and publication

The construction answers [issue 3339](https://github.com/1337isnot1337/solved-conjectures/issues/3339) with the least possible **order** of complexity. The lower bound concerns arbitrarily high powers of one fixed word. It leaves open the best upper constant for general continued fraction normal numbers. Neither reading of the lower bound presupposes a universal lower constant of two.

The publication copy uses `\lt ` for the three strict comparisons of $`r`$ and $`s`$ or their indexed versions, uses `\mathop{\mathrm{rev}}` for the three instances of the reversal operator and points the lower-bound introduction to the published construction. Reversing those presentation changes recovers the reviewed files. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/queffelec-continued-fraction-normal/SOURCES.md) is a separate literature search with bounded coverage. The readings do not establish priority.
