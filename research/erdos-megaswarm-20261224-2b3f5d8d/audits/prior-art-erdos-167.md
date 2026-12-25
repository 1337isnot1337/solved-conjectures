# Prior-Art & Open-Status Audit — Erdős #167

- **Audit UTC timestamp**: 2026-12-25 00:11:54Z
- **Mode**: CLAIM-TIME (Stage 1 Screen)
- **Live URL**: https://www.erdosproblems.com/167 (Forum: https://www.erdosproblems.com/forum/thread/167)
- **HTTP status**: 200
- **Prize**: None / $0
- **Tags**: graph theory [/tags/graph theory]

## 1. Exact Verbatim Statement (from live erdosproblems.com/167)
```tex
If $G$ is a graph with at most $k$ edge disjoint triangles then can $G$ be made triangle-free after removing at most $2k$ edges?
```

### Raw LaTeX (`/latex/167`)
```tex
(unavailable)
```

### Primary Erdős Citations
- `[Er88]`: [Er88]
 Erdős, P, Problems and results in combinatorial analysis and graph theory.
 
 Discrete Math.
 
 (1988), 81-92.
 (See all problems with this reference [/search_bib/Er88])
 (Find on Google Scholar [https://scholar.google.com/scholar?q=Problems+and+results+in+combinatorial+analysis+and+graph+theory])

### Additional Notes on erdosproblems.com/167
A problem of Tuza. It is trivial that $G$ can be made triangle-free after removing at most $3k$ edges. The examples of $K_4$ and $K_5$ show that $2k$ would be best possible.

The trivial bound of $\leq 3k$ was improved to $\leq (3-\frac{3}{23}+o(1))k$ by Haxell [Ha99] [#bib-container167].

Kahn and Park [KaPa22] [#bib-container167] have proved this is true for random graphs.

### Recent Developments Box (2026+)
(none)

### Status Hints on Live Page
- This page was last edited 13 October 2025.
- Formalised statement?

## 2. `teorth/erdosproblems` YAML
```yaml
- number: "167"
  prize: "no"
  informal_status:
    state: "falsifiable"
    last_update: "2025-09-28"
  formal_status:
    state: "unformalized"
  status:
    state: "falsifiable"
    last_update: "2025-09-28"
  oeis: ["N/A"]
  formalized:
    state: "yes"
    last_update: "2026-12-12"
  forum:
    posts: 1
  tags: ["graph theory"]
```

## 3. Red Flags Summary (1 live flags)
- **FLAG**: POST post-1030 (msellke, 19:49 on 12 Oct 2025) [gpt]: There is notable partial progress on this problem that seems worth mentioning: "Packing and covering triangles in graphs" by Haxell (Discrete Math. 195 (1999), 251–254) gives an upper bound of (66/23)k < 2.87*k.

(The re

## 4. Live Forum Posts (1 total)
### post-1030 — msellke (19:49 on 12 Oct 2025) [flags: gpt]
There is notable partial progress on this problem that seems worth mentioning: "Packing and covering triangles in graphs" by Haxell (Discrete Math. 195 (1999), 251–254) gives an upper bound of (66/23)k < 2.87*k.

(The reference was located by GPT-5.)

 
 
 
(The site has been updated to address this comment.)

## 5. Local Caches (`solved-conjectures`, `teorth` open PRs, OpenAI Math, JSP, LeftToSolve, Claims)
- **teorth_open_prs_issues**: 0 hits
- **tree_main.json**: 0 hits
- **tree_research.json**: 0 hits
- **HISTORY_full.md**: 0 hits
- **resolutions-2026-12-24.md** (1 hits):
  - L38: | [167](https://www.erdosproblems.com/167) | The packing argument did not settle the unrestricted case. We could not read the restricted [proof claim](https://doi.org/10.5281/zenodo.19771943). | No |
- **screening-2026-12-24.md**: 0 hits
- **gh_issues_1000.json**: 0 hits
- **gh_prs_1000.json**: 0 hits
- **gh_issues_open.json**: 0 hits
- **gh_prs_open.json**: 0 hits
- **claims:megaswarm-erdos-20261224/claims.json** (1 hits):
  - "167": {
- **peer_swarm_files**: 0 hits
- **openai_math**: 0 hits
- **justin_sun_prize_prs**: 0 hits
- **lefttosolve_prs**: 0 hits
- **repo_state_erdos_inventory**: 0 hits

## 6. `google-deepmind/formal-conjectures`
- URL: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/167.lean
- Categories: ['@[category research open, AMS 5, question]', '@[category textbook, AMS 5]', '@[category textbook, AMS 5]']

## 7. External Venues (Ulam, Palomar, HexagonMath, DataCite, arXiv, OpenAlex)
```json
{
  "ulam_ai": {
    "url": "https://www.ulam.ai/research/erdos167.pdf",
    "http": 404
  },
  "epad": {
    "http": 200,
    "summary": "Erdős Problem #167: Triangle cover versus triangle packing — Open Erdős Problem a Day the open tracker ☰ Board Guide Submit Submissions Our attempts About The board / graph theory / #167 Erdős Problem #167 FALSIFIABLE database updated 2025-09-28 Still open — but if it is false, a finite counterexample exists, so a computer search could in principle disprove it. A search can't prove it. What the community database records, not our verdict. erdosproblems.com no longer shows statuses ( why ). If \\(G\\) is a graph with at most \\(k\\) edge disjoint triangles then can \\(G\\) be made triangle-free after"
  },
  "palomar": [],
  "hexagonmath": [],
  "arxiv": [],
  "openalex": [],
  "datacite": [
    {
      "doi": "10.5281/zenodo.24760128",
      "created": "2026-12-02T19:39:09Z",
      "publisher": "Zenodo",
      "title": "erdos883-lean: Complete Pure-Kernel Lean 4 Formalization of Erdős Problem #883 (Parts i and ii, JSP-000734)",
      "q": "\"Erdos\" \"167\""
    },
    {
      "doi": "10.5281/zenodo.24760129",
      "created": "2026-12-02T19:39:09Z",
      "publisher": "Zenodo",
      "title": "erdos883-lean: Complete Pure-Kernel Lean 4 Formalization of Erdős Problem #883 (Parts i and ii, JSP-000734)",
      "q": "\"Erdos\" \"167\""
    },
    {
      "doi": "10.5281/zenodo.24665133",
      "created": "2026-11-29T23:10:55Z",
      "publisher": "Zenodo",
      "title": "No distinct covering system with odd moduli at most 163",
      "q": "\"Erdos\" \"167\""
    },
    {
      "doi": "10.5281/zenodo.24674518",
      "created": "2026-11-30T07:32:35Z",
      "publisher": "Zenodo",
      "title": "No distinct covering system with odd moduli at most 163",
      "q": "\"Erdos\" \"167\""
    },
    {
      "doi": "10.5281/zenodo.18358304",
      "created": "2026-01-24T08:22:06Z",
      "publisher": "Dean Allan Kulik",
      "title": "The Nexus Recursive Harmonic Framework   ## Reality as Unbounded, Observerless Computation (SILR / RHA / CST)",
      "q": "\"Erdos\" \"167\""
    },
    {
      "doi": "10.5281/zenodo.19219686",
      "created": "2026-03-25T10:43:43Z",
      "publisher": "Zenodo",
      "title": "The Fractal Correction Engine: A Complete Knowledge Base Across 92 Publications Spanning Classical Mechanics, Quantum Physics, Cosmology, and Pure Mathematics",
      "q": "\"Erdos\" \"167\""
    },
    {
      "doi": "10.5281/zenodo.6016556",
      "created": "2022-02-09T02:26:53Z",
      "publisher": "Zenodo",
      "title": "Diglyphus sabulosus Erdos",
      "q": "\"Erdos\" \"167\""
    },
    {
      "doi": "10.5281/zenodo.6016555",
      "created": "2022-02-09T02:26:55Z",
      "publisher": "Zenodo",
      "title": "Diglyphus sabulosus Erdos",
      "q": "\"Erdos\" \"167\""
    },
    {
      "doi": "10.5281/zenodo.570870",
      "created": "2017-05-06T14:49:16Z",
      "publisher": "Zenodo",
      "title": "Contexts And Opportunities Of E-Health Technology In Medical Care",
      "q": "\"Erdos\" \"167\""
    },
    {
      "doi": "10.5281/zenodo.25323030",
      "created": "2026-12-17T10:02:40Z",
      "publisher": "Zenodo",
      "title": "Casibus Perplexis — Reproducibility audit for three partial results on Erdős problems 167 and 644",
      "q": "\"Erdős\" \"167\""
    },
    {
      "doi": "10.5281/zenodo.25323031",
      "created": "2026-12-17T10:02:39Z",
      "publisher": "Zenodo",
      "title": "Casibus Perplexis — Reproducibility audit for three partial results on Erdős problems 167 and 644",
      "q": "\"Erdős\" \"167\""
    },
    {
      "doi": "10.5281/zenodo.25599934",
      "created": "2026-12-24T12:04:34Z",
      "publisher": "Zenodo",
      "title": "A bound for clique transversals of graphs and a question of Erdős, Gallai and Tuza",
      "q": "\"Tuza\" conjecture"
    },
    {
      "doi": "10.5281/zenodo.25603287",
      "created": "2026-12-24T15:06:27Z",
      "publisher": "Zenodo",
      "title": "A bound for clique transversals of graphs and a question of Erdős, Gallai and Tuza",
      "q": "\"Tuza\" conjecture"
    },
    {
      "doi": "10.5281/zenodo.25599935",
      "created": "2026-12-24T12:04:33Z",
      "publisher": "Zenodo",
      "title": "A bound for clique transversals of graphs and a question of Erdős, Gallai and Tuza",
      "q": "\"Tuza\" conjecture"
    },
    {
      "doi": "10.5281/zenodo.25570988",
      "created": "2026-12-23T14:53:52Z",
      "publisher": "Zenodo",
      "title": "A Universal 569/214 Bound for Tuza's Conjecture via Coupled Link-Donor Accounting and Lean 4 Certificate Verification",
      "q": "\"Tuza\" conjecture"
    },
    {
      "doi": "10.5281/zenodo.25532946",
      "created": "2026-12-22T15:30:02Z",
      "publisher": "Zenodo",
      "title": "Ruélin - A Proof of Fischer and Pott's Conjecture 1 on Fixing Taxon Traceability and Asymptotically Optimal Sampling for Phylogenetic Tree Recovery",
      "q": "\"Tuza\" conjecture"
    },
    {
      "doi": "10.5281/zenodo.25532947",
      "created": "2026-12-22T15:30:01Z",
      "publisher": "Zenodo",
      "title": "Ruélin - A Proof of Fischer and Pott's Conjecture 1 on Fixing Taxon Traceability and Asymptotically Optimal Sampling for Phylogenetic Tree Recovery",
      "q": "\"Tuza\" conjecture"
    },
    {
      "doi": "10.5281/zenodo.25510047",
      "created": "2026-12-22T01:49:52Z",
      "publisher": "Zenodo",
      "title": "Counterexamples for the degree-monotone path conjecture of Caro, Lauri and Zarb and a negative answer to Caro and Tuza",
      "q": "\"Tuza\" conjecture"
    },
    {
      "doi": "10.5281/zenodo.25510048",
      "created": "2026-12-22T01:49:52Z",
      "publisher": "Zenodo",
      "title": "Counterexamples for the degree-monotone path conjecture of Caro, Lauri and Zarb and a negative answer to Caro and Tuza",
      "q": "\"Tuza\" conjecture"
    },
    {
      "doi": "10.5281/zenodo.25456732",
      "created": "2026-12-20T16:05:42Z",
      "publisher": "Zenodo",
      "title": "Slashing the Exact Sharp ceil((r+1)/2) Aharoni-Zerbib Multigraph Threshold from r >= 20 Down to Every Uniformity r >= 8 (Plus r = 4) via Exact-Ratio Coupled Discriminants and Singl",
      "q": "\"Tuza\" conjecture"
    }
  ]
}
```