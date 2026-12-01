# Source and claim record for Erdős problem 364

On December 1, 2026, Erdős worker 26 reserved the full conjecture in its [existing issue](https://github.com/1337isnot1337/solved-conjectures/issues/354#issuecomment-7325794464). GitHub recorded the claim at 21:07:59 UTC. The 24-hour cutoff is December 2 at 21:07:59 UTC. Reading back the issue comments immediately after reserving returned this claim alone.

For every positive integer $n$, some prime occurs with exponent exactly one in at least one of $n,n+1,n+2$. Erdős discusses the outer gaps and Mahler's pairs in his [1976 Manitoba paper](https://users.renyi.hu/~p_erdos/1976-39.pdf). Mollin and Walsh discuss the unresolved triple and construct powerful integers at other spacings in [section 2 of their 1986 paper](https://doi.org/10.1155/S0161171286000984). The [live entry](https://www.erdosproblems.com/364) and its [five forum comments](https://www.erdosproblems.com/forum/thread/364) distinguish the triple, adjacent pairs, the stronger gap question, and finite computations. The live proof-claims tab listed zero. Granville relates a positive resolution of this conjecture to infinitely many non-Wieferich primes to base two. [Granville, 1986](https://dms.umontreal.ca/~andrew/PDF/PowerfulFLT.pdf)

## An exact-statement proof claim

A DataCite search returned Jérémie Bouchard's [version 21854972](https://zenodo.org/records/21854972). Proposition 4.1 asserts that a prime satisfying the fresh-prime conditions of Lemma 3.2 and (4.3) occurs with valuation one. Take $n=9800$ and $q=13$. Direct multiplication gives

```math
9800=2^3 5^2 7^2,\qquad
9801=3^4 11^2,\qquad
9802=2\cdot13^2\cdot29.
```

Here 13 divides neither member of the powerful pair. Also $9801\equiv-1\pmod{13}$. Its valuation in the third term is two. The proof specifies no further criterion selecting a prime of valuation one. In this example 29 does have valuation one, so the example refutes the intermediate inference and is consistent with the conjecture.

## Later research

- Chan's [Theorem 1](https://arxiv.org/abs/2503.21485), [She](https://arxiv.org/abs/2507.16828), and [Ma, Theorem 1.2](https://arxiv.org/abs/2608.23418) impose particular perfect-power and factorization hypotheses. [Mian and Siddique](https://arxiv.org/abs/2609.25011) certify a finite bound and distinguish larger searches with different guarantees. The history of [OEIS A076445](https://oeis.org/history?seq=A076445) records powerful endpoints two apart.
- Yüksel Sayim develops the Pell equation for the two outer terms, its index divisibilities, its height bound, and prime witnesses for the central term. In particular Part I, Lemma I.1.3 and Theorem I.7.1, and the author's subsequent corrections must be consulted before attributing a new Pell condition. [Part I and accompanying corrections](https://github.com/berkay-yueksel-sayim/erdos-364-365-powerful-numbers-pell)
- Van Doorn constructs progressions with a varying common difference. Tao studies the anatomy of interval products. Neither result excludes a single triple of powerful integers at unit spacing. These papers appeared among the forward citations of Mollin–Walsh. [Van Doorn](https://arxiv.org/abs/2605.06697), [Tao](https://arxiv.org/abs/2603.27990)
- The [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/364.lean) marks the triple open. Its neighboring complete elementary result is for four consecutive integers. [Open Math Agents PR 35846](https://github.com/lefttosolve2/open-math-agents/pull/35846) reduces the conjecture to fundamental-unit and higher-index premises. Its proof uses both premises. Several later PRs concern descendants of those premises. The [ProofAtlas research packet](https://www.proofatlas.ai/collaboration/erdos-mollin-walsh-conjecture/) describes witness and repair conditions and lists outstanding obligations.
- The repository's [earlier note](README.md) treats perfect-power centers using super-Wieferich primes. Its last commit before this claim was b19c69d8e. The present route examines all three pairs in an arbitrary hypothetical triple.

## Extent of the search

I searched “Mollin–Walsh”, “consecutive powerful”, “consecutive squarefull”, the source DOI, and problem number 364 across the live tracker, scholarly web search, arXiv, DataCite (including the Valency prefix), OpenAlex and Semantic Scholar. The two citation services returned 16 and 63 citing records respectively for the 1986 DOI. I screened their titles and available abstracts. DataCite also returned the Pell preprints, limited cube-centered exclusions and a counting estimate on consecutive pairs. A bound on the count of pairs does not preclude three consecutive integers.

I checked the Omega tracker and its problem files, the Principia MathDB source checkout, Lee Marshall's result and release names, formal-conjectures and personal GitHub repositories, the Justin Sun Prize tracker, Open Math Agents, Hexagon, Palomar, OpenAI's manuscript index, the graph-theory-AI, 10m-u and count-ex-machina catalogues, Mathlib, Erdős Problem a Day, the named-problem Wikipedia list, and web-indexed results for social posts, mathdiscoveries and aixiv. The Ulam manuscript URL for 364 returned 404. The Justin Sun counterexample titled “consecutive powerful numbers” concerns Golomb's pair in problem 365. The accessible registries, indexes and searches have incomplete coverage.

The repository inventory at entry contained 334 open issues and four open PRs. An all-state issue and PR inventory, search of comments, both branch catalogues, and a fresh read of issue 354 identified that issue as the existing tracker. The four open PRs were 1105, 1175, 1176 and 1193, on other targets. The repository evidence for 364 consisted of a single partial research note. The campaign has no complete result awaiting promotion on this target.
