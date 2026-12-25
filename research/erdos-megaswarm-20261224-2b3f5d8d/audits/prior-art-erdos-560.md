# Prior-Art & Open-Status Audit — Erdős #560

- **Audit UTC timestamp**: 2026-12-25 00:13:02Z
- **Mode**: CLAIM-TIME (Stage 1 Screen)
- **Live URL**: https://www.erdosproblems.com/560 (Forum: https://www.erdosproblems.com/forum/thread/560)
- **HTTP status**: 200
- **Prize**: None / $0
- **Tags**: graph theory [/tags/graph theory] | 

ramsey theory [/tags/ramsey theory]

## 1. Exact Verbatim Statement (from live erdosproblems.com/560)
```tex
Let $\hat{R}(G)$ denote the size Ramsey number, the minimal number of edges $m$ such that there is a graph $H$ with $m$ edges such that in any $2$-colouring of the edges of $H$ there is a monochromatic copy of $G$. 

Determine $`\hat{R}(K_{n,n}),`$ where $K_{n,n}$ is the complete bipartite graph with $n$ vertices in each component.
```

### Raw LaTeX (`/latex/560`)
```tex
(unavailable)
```

### Primary Erdős Citations
- `[EFRS82]`: [EFRS82]
 Erdős, Paul and Faudree, R. J. and Rousseau, C. C. and Schelp, R. H., Ramsey numbers for brooms.
 
 Proceedings of the thirteenth Southeastern conference on combinatorics, graph theory and computing
 
 (1982), 283-293.
 (See all problems with this reference [/search_bib/EFRS82])
 (Find on Google Scholar [https://scholar.google.com/scholar?q=Ramsey+numbers+for+brooms])

### Additional Notes on erdosproblems.com/560
We know that $`\frac{1}{60}n^22^n<\hat{R}(K_{n,n})< \frac{3}{2}n^32^n.`$ The lower bound (which holds for $n\geq 6$) was proved by Erdős and Rousseau [ErRo93] [#bib-container560]. The upper bound was proved by Erdős, Faudree, Rousseau, and Schelp [EFRS78b] [#bib-container560] and Nešetřil and Rödl [NeRo78] [#bib-container560].

Conlon, Fox, and Wigderson [CFW23] [#bib-container560] have proved that, for any $s\leq t$, $`\hat{R}(K_{s,t})\gg s^{2-\frac{s}{t}}t2^s,`$ and prove that when $t\gg s\log s$ we have $\hat{R}(K_{s,t})\asymp s^2t2^s$. They conjecture that this should hold for all $s\leq t$, and so in particular we should have $\hat{R}(K_{n,n})\asymp n^32^n$. 

This problem is #29 in Ramsey Theory [https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/SizeRamseyKnn.html] in the graphs problem collection.

### Recent Developments Box (2026+)
(none)

### Status Hints on Live Page
- This page was last edited 18 January 2026.
- Formalised statement?
- OEIS

## 2. `teorth/erdosproblems` YAML
```yaml
- number: "560"
  prize: "no"
  informal_status:
    state: "open"
    last_update: "2025-08-31"
  formal_status:
    state: "unformalized"
  status:
    state: "open"
    last_update: "2025-08-31"
  oeis: ["possible"]
  formalized:
    state: "yes"
    last_update: "2026-10-12"
  tags: ["graph theory", "ramsey theory"]
```

## 3. Red Flags Summary (0 live flags)
- None on live page/forum.

## 4. Live Forum Posts (0 total)
## 5. Local Caches (`solved-conjectures`, `teorth` open PRs, OpenAI Math, JSP, LeftToSolve, Claims)
- **teorth_open_prs_issues**: 0 hits
- **tree_main.json**: 0 hits
- **tree_research.json**: 0 hits
- **HISTORY_full.md**: 0 hits
- **resolutions-2026-12-24.md**: 0 hits
- **screening-2026-12-24.md**: 0 hits
- **gh_issues_1000.json**: 0 hits
- **gh_prs_1000.json**: 0 hits
- **gh_issues_open.json**: 0 hits
- **gh_prs_open.json**: 0 hits
- **claims:megaswarm-erdos-20261224/claims.json** (1 hits):
  - "560": {
- **peer_swarm_files**: 0 hits
- **openai_math**: 0 hits
- **justin_sun_prize_prs**: 0 hits
- **lefttosolve_prs**: 0 hits
- **repo_state_erdos_inventory**: 0 hits

## 6. `google-deepmind/formal-conjectures`
- URL: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/560.lean
- Categories: ['@[category research open, question value, AMS 5]', '@[category research solved, AMS 5,\n  formal_proof using lean4 at\n    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000084"]', '@[category research solved, AMS 5,\n  formal_proof using lean4 at\n    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000084"]', '@[category research open, AMS 5]']
- Mentions of solved/proved/arXiv:
  - `The lower bound (which holds for $n\geq 6$) was proved by Erdős and Rousseau [ErRo93]:`
  - `@[category research solved, AMS 5,`
  - `The upper bound was proved by Erdős, Faudree, Rousseau, and Schelp [EFRS78b] and Nešetřil`
  - `@[category research solved, AMS 5,`

## 7. External Venues (Ulam, Palomar, HexagonMath, DataCite, arXiv, OpenAlex)
```json
{
  "ulam_ai": {
    "url": "https://www.ulam.ai/research/erdos560.pdf",
    "http": 404
  },
  "palomar": [
    {
      "id": "PALOMAR-2026-12-15-000013",
      "title": "Analytic Number Theory, Domination, Equidistribution, and Lp Rogers-Shephard",
      "created": null,
      "abstract": "Sorry-free Lean 4.35.0 / Mathlib formalization consolidating 27 checked statements from `google-deepmind/formal-conjectures` across 3 thematic sub-bundles (AnalyticAndSieveNT, FarEdgesDominationQuadraticDivisorsAndRichDistances, EgyptianFractionsSepa",
      "url": ""
    },
    {
      "id": "PALOMAR-2026-12-04-000084",
      "title": "Extremal Graph Theory, Diameter-Critical Graphs, and Size Ramsey Numbers (Erdős #560, #742, #1010, #1079)",
      "created": null,
      "abstract": "Standalone Lean 4 / Mathlib formalizations of five solved theorems in extremal graph theory and size Ramsey numbers from the Erdős problem collection, matching google-deepmind/formal-conjectures verbatim: (1) Erdős #560: the Erdős–Rousseau (1993) low",
      "url": ""
    }
  ],
  "epad": {
    "http": 200,
    "summary": "Erdős Problem #560: Size Ramsey number of bicliques — Open Erdős Problem a Day the open tracker ☰ Board Guide Submit Submissions Our attempts About The board / graph theory / #560 Erdős Problem #560 Asks for the size Ramsey number of the complete bipartite graph with n vertices in each part, meaning the fewest edges in a graph forcing a monochromatic copy in every 2-colouring. Our one-line summary. The formal statement is below. OPEN database updated 2025-08-31 No proof or disproof is known, and it isn't known whether a finite computation could settle it. What the community database records, n"
  },
  "openalex": [],
  "arxiv": [],
  "hexagonmath": [],
  "datacite": [
    {
      "doi": "10.5281/zenodo.24706221",
      "created": "2026-12-01T04:28:34Z",
      "publisher": "Zenodo",
      "title": "Erdos Problem \\#560: An Exact Size-Ramsey Number for Hosts with a Matching Outside \\(2n\\) Vertices",
      "q": "\"Erdos\" \"560\""
    },
    {
      "doi": "10.5281/zenodo.24706222",
      "created": "2026-12-01T04:28:33Z",
      "publisher": "Zenodo",
      "title": "Erdos Problem \\#560: An Exact Size-Ramsey Number for Hosts with a Matching Outside \\(2n\\) Vertices",
      "q": "\"Erdos\" \"560\""
    },
    {
      "doi": "10.5281/zenodo.24701790",
      "created": "2026-12-01T00:10:56Z",
      "publisher": "Zenodo",
      "title": "Erdos Problem 560: The Exact Size-Ramsey Number of \\(K_{n,n\\) for Hosts with Vertex Cover at Most \\(2n\\)",
      "q": "\"Erdos\" \"560\""
    },
    {
      "doi": "10.5281/zenodo.24701791",
      "created": "2026-12-01T00:10:54Z",
      "publisher": "Zenodo",
      "title": "Erdos Problem 560: The Exact Size-Ramsey Number of \\(K_{n,n\\) for Hosts with Vertex Cover at Most \\(2n\\)",
      "q": "\"Erdos\" \"560\""
    },
    {
      "doi": "10.5281/zenodo.6724183",
      "created": "2022-06-24T13:31:28Z",
      "publisher": "Zenodo",
      "title": "Copidosoma Ratzeburg 1844",
      "q": "\"Erdos\" \"560\""
    },
    {
      "doi": "10.5281/zenodo.6724184",
      "created": "2022-06-24T13:31:25Z",
      "publisher": "Zenodo",
      "title": "Copidosoma Ratzeburg 1844",
      "q": "\"Erdos\" \"560\""
    },
    {
      "doi": "10.5281/zenodo.25607010",
      "created": "2026-12-24T16:09:45Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem 560, case n = 3, II: the size Ramsey number of K₃,₃ is at least 82",
      "q": "\"Erdős\" \"560\""
    },
    {
      "doi": "10.5281/zenodo.25607009",
      "created": "2026-12-24T16:09:45Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem 560, case n = 3, II: the size Ramsey number of K₃,₃ is at least 82",
      "q": "\"Erdős\" \"560\""
    },
    {
      "doi": "10.5281/zenodo.25527408",
      "created": "2026-12-22T13:12:23Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem 560: bounds 74 ≤ r̂(K₃,₃) ≤ 135 for the size Ramsey number of K₃,₃",
      "q": "\"size Ramsey\" \"complete bipartite\""
    },
    {
      "doi": "10.5281/zenodo.25527409",
      "created": "2026-12-22T13:12:22Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem 560: bounds 74 ≤ r̂(K₃,₃) ≤ 135 for the size Ramsey number of K₃,₃",
      "q": "\"size Ramsey\" \"complete bipartite\""
    },
    {
      "doi": "10.48550/arxiv.2404.04432",
      "created": "2024-04-09T02:42:20Z",
      "publisher": "arXiv",
      "title": "Size Ramsey numbers of small graphs versus fans or paths",
      "q": "\"size Ramsey\" \"complete bipartite\""
    },
    {
      "doi": "10.48550/arxiv.2307.09736",
      "created": "2023-07-20T01:13:27Z",
      "publisher": "arXiv",
      "title": "Multipartite Ramsey numbers of complete bipartite graphs arising from algebraic combinatorial structures",
      "q": "\"size Ramsey\" \"complete bipartite\""
    },
    {
      "doi": "10.48550/arxiv.2111.05420",
      "created": "2022-02-19T21:51:30Z",
      "publisher": "arXiv",
      "title": "Three early problems on size Ramsey numbers",
      "q": "\"size Ramsey\" \"complete bipartite\""
    },
    {
      "doi": "10.48550/arxiv.math/0101197",
      "created": "2022-03-19T23:49:33Z",
      "publisher": "arXiv",
      "title": "Asymptotic Size Ramsey Results for Bipartite Graphs",
      "q": "\"size Ramsey\" \"complete bipartite\""
    },
    {
      "doi": "10.48550/arxiv.2612.00040",
      "created": "2026-12-02T06:24:34Z",
      "publisher": "arXiv",
      "title": "Improving the stepping-up lemma for hypergraph Ramsey numbers, with proofs verified in Lean",
      "q": "Conlon Fox Wigderson size Ramsey"
    }
  ]
}
```