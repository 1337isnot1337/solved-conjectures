# Source, review and verification

## Exact question

Eric Babson and Einar Steingrímsson, [*Mahonian pattern functions, nonnegative and integral representations*, v1](https://arxiv.org/abs/2612.05763v1), submitted 3 December 2026. [Remark 6](https://arxiv.org/html/2612.05763v1#Thmtheorem6) preserves the maximum length $`d`$ of the open patterns for an integer-valued statistic with mean $`O(n^2)`$ and a nonnegative real expression. [Question 7](https://arxiv.org/html/2612.05763v1#Thmtheorem7) asks whether there is an analogous result for higher mean degrees or under additional assumptions.

The [proof](PROOF.md) disproves the unrestricted extension at the same length limit. For every $`j\ge4`$, the counterexample has mean of degree $`j`$ and uses $`d=7j-2`$. Neither the quadratic assertion nor Theorem 5 about Mahonian functions is contradicted. The problem of finding sufficient hypotheses admits many possible answers.

## Provenance and review

- NSXSHINOBI contributed this family with Codex in [PR #1268](https://github.com/1337isnot1337/solved-conjectures/pull/1268), opened 5 December 2026 at 17:10:45 UTC. The [reviewed tree](https://github.com/1337isnot1337/solved-conjectures/tree/28cf76d2150c69248fd6f48c4c04d065147fee11/results/babson-steingrimsson-integrality) and the [research merge](https://github.com/1337isnot1337/solved-conjectures/tree/c75c54233ccd293f0aaf049aa1f427732a1ad80e/research/babson-steingrimsson-integrality) have identical package trees. The publication keeps the written argument with editorial clarifications and the Python verifier.
- The [independent written-proof review](https://github.com/1337isnot1337/solved-conjectures/pull/1268#pullrequestreview-6207205290) reconstructed the 64 assignments, the linear combinations and the transfer to patterns. This was a repository review. There is no claim of journal review.
- The contributor’s [separate quartic formalization](https://github.com/1337isnot1337/solved-conjectures/blob/c75c54233ccd293f0aaf049aa1f427732a1ad80e/research/babson-steingrimsson-integrality/FORMALIZATION.md) uses `native_decide`. It is outside the accepted Lean package. The later [Lean verification](../../docs/verification/shared-lean-20261218.md#vincularpermutation) uses a separate proof of the quartic case.

## What the check establishes

Run `python3 results/babson-steingrimsson-integrality/verify.py` from the repository root without disabling assertions. The [verifier](verify.py) enumerates all six-bit assignments. The eight zeros exclude every cylinder touching them. On the remaining columns the final signed combination of rows gives

```math
x_{13}-2x_{60}-x_{63}=-1.
```

The preceding combinations and nonnegativity force $`x_{13}=x_{63}=0`$. For each of 64 test permutations the verifier checks the unique marker, all $`\binom{29}{26}`$ selections and all eight choices of filler sides. Each possible order for fixed sides occurs precisely on the specified cylinder. These finite checks support the argument in the proof.

For arbitrary mean degree the critical point is that standardizing a selected subword can create adjacencies. It cannot create a decreasing subsequence that was absent before restriction. The long decreasing subsequence forces the low letters, and their positions then force the thresholds. Since the standardized word has the minimum possible length, each gap contains exactly one filler. Thus even a pattern with a different adjacency mask contributes a nonnegative integer sum of cylinders. Fixing the extra bits to zero recovers the original three-gap obstruction.

## Bounded earlier-resolution search

The [initial 5 December search](https://github.com/1337isnot1337/solved-conjectures/blob/c75c54233ccd293f0aaf049aa1f427732a1ad80e/research/babson-steingrimsson-integrality/AUDIT.md) was expanded on 12 December 2026. The search used both author spellings, the title, arXiv identifier, Remark 6, Question 7, vincular and open patterns, integral representations, positive integrality and higher-degree growth. We checked both permanent branches, result indexes, issue and PR histories, and the integrated publication proposal. Other entries about packing, stack sorting and rank unimodality have different statements.

- The [OpenAlex record](https://openalex.org/W7242608362) displayed zero citations. [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/arXiv:2612.05763/citations?fields=title,externalIds,publicationDate,abstract&limit=1000) returned an empty citation list. The separate OpenAlex citation-filter request was rate limited. Searches of arXiv, Crossref, DataCite including Zenodo, figshare, ResearchGate and Valency Hub, author pages, aiXiv, Hexagon and Palomar found no earlier counterexample. Some author pages could only be searched through an index.
- The [Omega tracker entry 40783](https://github.com/the-omega-institute/trureturing/issues/40783) concerns **Question 30** on signed open three-functions. [The figshare record on Mahonian three-pattern functions](https://doi.org/10.6084/m9.figshare.35233429.v1) and [He’s Theorem 1 on length-four representations](https://worldresearchstate.com/research/papers/WRS-P006268/v/1/paper.pdf#page=1) address Mahonian statistics. They do not answer this higher-growth question.
- Further checks used public issues and pull requests, available repository trees, indexed pages and local snapshots for the [repository’s venue list](../../docs/prior-art-venues.md). These included Omega’s problem index, Principia Math, Lee Marshall’s releases, personal proof repositories, Mathlib, Formal Conjectures, Open Math Agents, Justin Sun Prize submissions, OpenAI’s manuscript index, Math Discoveries, graph-theory-AI, the open problems catalogue, Count-ex-Machina, forums and social search. The problem has no Erdős number, OEIS entry or group-problem identifier in the source.

No earlier complete answer to this extension was located. This search is bounded by indexing, public availability and the dates of the sources.

## Other constructions

A [separate discussion](https://github.com/FlareZ123/sniper/issues/4057) opened on 5 December 2026 at 21:16:17 UTC, after PR #1268. The [cubic example](https://github.com/FlareZ123/sniper/blob/3e7c0f47da219ddbdd9528019b3780b19bdfe8da/problems/vincular-pattern-integrality/im-results/cubic-same-length-counterexample-agent63.md) reports failure with a length limit of five. A [later post that evening](https://github.com/FlareZ123/sniper/issues/4057#issuecomment-7446695061) links a [quartic obstruction](https://github.com/FlareZ123/sniper/blob/3e7c0f47da219ddbdd9528019b3780b19bdfe8da/problems/vincular-pattern-integrality/im-results/quartic-unrestricted-obstruction-agent39.md) allowing any finite output length. The [earlier work in that repository](https://github.com/FlareZ123/sniper/blob/b2f1d79bf01ceb5a2879e6a0f3d232871238057a/problems/vincular-pattern-integrality/README.md) gave positive results under different hypotheses and explicitly left the general question open. The times above date public reports. These other proofs are separate from the argument and checks in this package.
