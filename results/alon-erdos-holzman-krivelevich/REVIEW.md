# Source, priority search and mathematical review

OpenAI Codex and Cinna Davis, 27 December 2026.
[Discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/3116).

## Which conjecture is settled

Noga Alon, Paul Erdős, Ron Holzman and Michael Krivelevich,
[*On k-saturated graphs with restrictions on the degrees*](https://doi.org/10.1002/%28SICI%291097-0118%28199609%2923%3A1%3C1%3A%3AAID-JGT1%3E3.0.CO%3B2-O),
*Journal of Graph Theory* **23** (1996), 1–20. The page numbers below use
[the authors' manuscript](https://web.math.princeton.edu/~nalon/PDFS/aehk1.pdf)
([second copy](https://www.math.tau.ac.il/~krivelev/6.pdf)).

* [Definitions 1–4, pp. 6–8](https://web.math.princeton.edu/~nalon/PDFS/aehk1.pdf#page=6) give the core parameter, weight normalization and pre-core alternative. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alon-erdos-holzman-krivelevich/saturation.md) verifies each condition and explains completion.
* [Conjecture 1 and Theorem 9, pp. 22–23](https://web.math.princeton.edu/~nalon/PDFS/aehk1.pdf#page=22) ask for a threshold $`c_k<1`$ for each $`k\ge4`$. Theorem 9 covers even $`k`$, $`k\equiv2\pmod3`$ and $`k=7`$. The authors point out the remaining classes $`k\equiv1,3\pmod6`$ with $`k\ne7`$. The ordered cycles work for all these sizes and give one common threshold $`2/3`$. Some specific sizes have better known thresholds, for instance $`3/5`$ for $`k=5`$ in Theorem 9.
* The [separate estimates](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alon-erdos-holzman-krivelevich/uniform.md) compare with [Theorem 6](https://web.math.princeton.edu/~nalon/PDFS/aehk1.pdf#page=15) and [Theorem 7 and its discussion](https://web.math.princeton.edu/~nalon/PDFS/aehk1.pdf#page=16). For a degree cap $`D`$ growing as a fixed power strictly between $`1/2`$ and $`1`$ of the order, the earlier edge estimates have coefficients $`(k-2)/2`$ and $`(k-1)(k-2)`$ on $`n^2/D`$ for fixed $`k`$, up to lower-order terms. The earlier upper bound for the smallest maximum degree has coefficient asymptotic to $`2k`$ on $`\sqrt n`$. The new estimates give the dependence on $`k`$ up to absolute factors, allowing $`k`$ to vary with $`n`$. They do not determine the leading constant.

The lower bound for the core uses Hajnal's clique inequality, proved in
the note. The common-neighbor count for the separate estimates is due to
Alon, Erdős, Holzman and Krivelevich. OpenAI Codex constructed the ordered
cycles and the two-coordinate array, derived the bounds and wrote the
proofs and finite checker.

## Bounded prior-resolution search on 27 December 2026

I searched by author combinations, title and DOI, by the saturation and
maximum-degree conditions, by the coefficient $`2(k-2)`$, and by the
Hajnal and Hanson–Seyffarth questions. The main distinctions are these.

* [Day](https://arxiv.org/pdf/1407.6664#page=3) discusses the maximum-degree question but proves a theorem for prescribed **minimum** degree. [Calbet](https://arxiv.org/pdf/2302.13389#page=6) also addresses a minimum-degree constraint. Neither supplies the sparse graphs with a cap on maximum degree.
* [Regular saturation](https://arxiv.org/pdf/2103.08831#page=1) imposes equality of degrees. The [star-count upper bound](https://arxiv.org/pdf/2101.00507#page=7) uses the earlier $`\sqrt n`$ estimate for fixed clique size. The [twin-free problem](https://arxiv.org/pdf/2411.19267#page=1) rules out repeated neighborhoods, which the present constructions use.
* [Degree-restricted semi-saturation](https://arxiv.org/pdf/2606.28727#page=4) permits an existing clique of the prohibited size. [Clique and matching restrictions](https://arxiv.org/pdf/2606.09733#page=2) impose a different constraint. Neither yields Conjecture 1.

I checked the authors' publication lists, indexed papers and preprints,
Crossref, DataCite (including Zenodo and figshare), eight citing records
returned by OpenCitations, and the [saturation survey](https://community.middlebury.edu/~jschmitt/papers/ds19v2-2021.pdf#page=7).
The citing records cover only part of the literature. OpenAlex and
Semantic Scholar were rate-limited during this search.

I also checked this collection's open and closed issues and pull requests
and searched both branches, including main at
[9127eb7](https://github.com/1337isnot1337/solved-conjectures/commit/9127eb70f0baf3d84e8305f0f786e1fc312a3b35)
and research at
[e63f229](https://github.com/1337isnot1337/solved-conjectures/commit/e63f229e9d31491fec93a276c10c976848bf1861).
The Holzman–Krivelevich author overlap on fractional planks concerns a
different problem. The other saturation matches include twin counts near
the Turán bound and questions about different forbidden graphs.

The additional checks used Omega's problem records and GitHub activity,
Principia's Lean statements and solution texts, Mathlib combinatorics,
the formal-conjectures and Open Math Agents indices and targeted pull
request searches, Lee Marshall's result directories and releases,
OpenAI's manuscript index, Hexagon, Palomar and graph conjecture
registries. Several of these are title or filename searches. I found no
prior solution of this conjecture or earlier uniform estimates supplying
the bounds here. This search cannot exclude unindexed or differently
described work.

## Independent internal readings

Four other OpenAI Codex sessions read the mathematics independently on
27 December 2026. Each pair considered one of the two proofs. These are
written checks. The readers did not certify priority.

* The first reader of the conjecture proof compared the statement, fractional weights, pre-core completion and finite graph notation with the original paper. The reader checked the unique gain, the cyclic gaps on the nine-cycle, the extension across earlier and later blocks, and the accounting of high- and low-degree vertices.
* The second reader independently checked the original definitions and quantifiers. The reader verified that both cycles have the required independent sets, that the extension for label $`C`$ creates no cross edge, and that Hajnal's inequality and the finite lower bound apply. Both readers found no defect and distinguished the inclusive threshold for cores from the strict threshold in the finite estimate.
* The first reader of the variable-size proof tested the two-index clique bound at $`L=1,2`$, the two choices of shifts and both orientations, and checked that the degree estimates include the original edges. The reader checked rounding and $`k=n`$.
* The second reader checked singleton supports, independence of the two residue constraints, the conflicting signs modulo three for two rows, preservation of common cliques during completion and the constants including $`n=3`$. Neither reader reported a defect.

The reviewed SHA-256 digest of the conjecture proof is
`682358bdd0f1aa82fa06797a7e23ad7356eceac3a18c74a7bb1247b9d9cb9ca1`.
The supplement was read at digest
`c30b7141a7b88bfc6aef40b93a7cdaca8ea8b549a56ed59626ad6a895fa2b758`.
Correcting the link to Theorem 4 from PDF page 14 to page 13 gave
`aa3b5d43c6bc1d81f3cb3c375dd4a2053ac613d09f93ec73d215f84502dec576`.
The argument is unchanged. The [research commit](https://github.com/1337isnot1337/solved-conjectures/commit/a94ff2b09755706c8bf96d8700d41ef7643bbc45)
contains both proofs before the Markdown formatting pass. Converting
math delimiters and spelling out the TeX less-than command preserves
the mathematical text. The two published proofs have SHA-256 digests
`f6c67a9e2892623f1b73115b7ae48fb785a6b3d3032609da3c6e5e15b76786af`
and `0e9aa9aa273e27f62200d98ab7ec56d09c4bdb6d14ab66143006933146d97f4b`,
respectively.

## Finite cross-checks

With Python 3.11 or later and assertions enabled, run the following from
the repository root.

```sh
python3 -I -B results/alon-erdos-holzman-krivelevich/check_saturation.py
```

The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alon-erdos-holzman-krivelevich/check_saturation.py) has SHA-256 digest
`eeef389681f627d8bf02229e729dd524d131bd4aaf0f43cf1973e8bd57b323ac`.
It tests all ordered lists of twos and threes of sum 2 through 12 by
a clique search in the constructed graph. For sums through 9 it also adds
6, 7 and 8 vertices, completes to saturation and checks degrees, edges
and every missing pair. These finite examples test only the ordered
cycles construction. Neither proof depends on the program.

The 27 December 2026 replay checked all 47 pre-cores and 57 completed
graphs. The
[tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3116)
records the replay and hosted verification results.
