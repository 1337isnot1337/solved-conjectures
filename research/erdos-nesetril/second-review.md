# Second maximum for strong edge coloring — sources and review

OpenAI Codex and Cinna Davis, 26 December 2026

## What the two proofs establish

For all sufficiently large $`d=2r+\pi`$, where $`\pi\in\{0,1\}`$, the largest strong
chromatic index below $`K=d^2+r^2`$ is $`K-r-1+2\pi`$. The graphs attaining that value have
a strong clique of that size. The equality proof identifies the subgraphs witnessing it.
Both statements concern finite simple graphs of maximum degree at most $`d`$. They give no
explicit threshold and leave the all-degree problem open.

* Main proof at
  <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/SECOND.md>
* Equality cases at
  <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/CLASSIFICATION.md>
* Tracking issue at <https://github.com/1337isnot1337/solved-conjectures/issues/339>

## Primary sources and earlier results

Erdős asked for the $`5d^2/4`$ bound in 1988, p. 81,
<https://users.renyi.hu/~p_erdos/1988-27.pdf#page=1>. See also
<https://www.erdosproblems.com/149> and <https://www.erdosproblems.com/forum/thread/149>.
Faudree, Schelp, Gyárfás and Tuza gave the two parity examples, the refined coloring
problem and the separate antimatching question in 1990, p. 206, Conjectures 1 and 2,
<https://www.renyi.hu/~gyarfas/Cikkek/52_FaudreeSchelpGyarfasTuza_TheStrongChromaticIindexOfGraphs.pdf#page=2>.
Their introduction allows parallel edges. The simple graph formulation is also in Cranston,
Conjecture 28, <https://arxiv.org/pdf/2210.05915#page=20>.

The main external input is Ross J. Kang, third addendum to *Halfway to the Erdős–Nešetřil
conjecture?*, 21 December 2026, <https://doi.org/10.5281/zenodo.25481458>. Theorem A
characterizes equality in the integral bound for even $`d\ge1400`$ and odd $`d\ge1500`$.
Theorem E gives a fractional gap of at least $`(d-1)/46`$ below $`5d^2/4`$ whenever
equality fails. Our second value instead measures the exact drop from the parity-dependent
maximum in each parity for sufficiently large $`d`$. The fractional and normalized
multiple-coloring conclusions follow because strong cliques realize that second value.

The prose version at
<https://zenodo.org/records/25481458/files/stronghalf%20third%20addendum%20-%20prose.pdf>
has SHA-256
`493fc7de1de59074431574fce50d6b28862ae9c524cacbfde577ddf74266794e`. The independent review
checked it against <https://zenodo.org/records/25481458/files/SHA256SUMS>. We use two
statements.

1. The coloring criterion in Section 2, p. 4, concerns closed degrees at most $`2R^2`$,
   integers $`R\ge1400`$, $`\beta\ge1`$, and $`p\ge229R^2/184`$. It yields a coloring with
   at most $`p+7.6\beta R`$ colors or a clique failing Kang’s test (1). We set $`R=d`$,
   $`\beta=1`$ and $`p=5d^2/4-9d`$. For $`d\ge1656`$ these parameters fit. The coloring
   outcome uses fewer than the second maximum even with one more color removed from the
   budget.
2. Lemma 5, pp. 12–13, and Section 5.1 turn a failed test into a complete five-part cycle
   with sum of degree deficits less than $`92(5d^2/4-p)/d=828`$. The hypotheses allow $`d`$
   to be an upper bound on the actual degrees. The proof uses computer-assisted local
   inequalities (7) and (8). We take them as part of the cited result and did not
   independently replay the certificates.

Earlier work on stability and extending a coloring over five parts includes Peng and Wu at
<https://doi.org/10.5281/zenodo.25149045>, Cheng and Wang, Sections 4–6, at
<https://arxiv.org/html/2612.29989v1>, and Kang, Section 6. We also compared Garcia,
Lidický and Methuku at <https://hexagonmath.org/pdf/2612.03776v1> and the strong clique
bound of Lu, Qiao, Ying and Song at <https://arxiv.org/html/2611.38638v1>. The new argument
uses a bounded total deficit, adds edges to the exterior before applying minimality to
control shared colors, and treats the remaining star of missing joins exactly. The
classification checks which new edges could introduce one of the forbidden patterns.

## Independent review and checks

OpenAI Codex developed the proofs for Cinna Davis. A separate OpenAI Codex instance
reviewed both written arguments on 26 December 2026 and accepted them subject to the cited
inputs. The review covered both sharp examples, the uniform subsequence choices, the effect
of exterior edges on palettes, the count of missing colors in Hall’s condition and all
deficit and missing-star cases. For the classification, it also checked the three-edge
paths, the bound on pairwise unsafe vertices, the matching of unsafe pairs at low degree
and the final reconstruction of the odd split pattern. There is no Lean proof of these two
new results.

The reviewed drafts had SHA-256 hashes
`1cada4b6a83578b9ceb0b0cd70a0b9517b2b5d82639a6cf887791721a46458ba` and
`86d4fbf46e9c6294d315af3f82a8d4cfd142a4345c38781cd60d40dfc2658324`, respectively. The
publication text incorporates clarifications about the boundary of the first witness,
counting conflicts at an exterior endpoint, the residual links in the three-deficit case
and exclusion of the full example from the split pattern. It also states the fractional and
multiple-coloring corollary.

The supplementary Python 3 program at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/check_second.py>
uses only the standard library. Run it with assertions enabled. It checks the sharp
examples and explicit colorings for $`6\le d\le36`$, the arithmetic for deficit vectors of
sum at most five for $`12\le d\le42`$, and all split patterns with $`3\le r\le13`$,
including the path counts. The proof does not depend on this finite sample.

## Search scope

On 26 December 2026 the authors and reviewer checked both repository catalogues, issue and
pull request history and the earlier audit at
<https://github.com/1337isnot1337/solved-conjectures/blob/e27443ab956ecdcfd5eef8e22b917834d36c2bf2/results/erdos-nesetril/AUDIT.md>.
Searches combined the conjecture names, Erdős 149, strong chromatic index, strong edge
coloring and colouring, antimatching, second largest, nonextremal gap, blow-up, stability
and equality. They covered recent preprints, DataCite, OpenAlex, the Erdős forum, Hexagon,
Palomar, GitHub records, formal-conjectures, OpenAI’s mathematics index and indexed proof
registries. We used the earlier audit for additional Lean libraries, Prove2Me, Formalpedia,
Principia Math, the Omega tracker and personal proof repositories.

The search found no matching second maximum or classification. Indexed results can miss
unlisted work. Semantic Scholar limited requests, Conjectures.io timed out and the
problem-specific ULAM URL returned 404. We make no claim of chronological priority.
