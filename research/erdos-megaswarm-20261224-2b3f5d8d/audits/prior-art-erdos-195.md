# Prior-Art & Open-Status Audit — Erdős #195

- **Audit UTC timestamp**: 2026-12-25 00:06:27Z
- **Mode**: CLAIM-TIME (Stage 1 Screen)
- **Live URL**: https://www.erdosproblems.com/195 (Forum: https://www.erdosproblems.com/forum/thread/195)
- **HTTP status**: 200
- **Prize**: None / $0
- **Tags**: arithmetic progressions [/tags/arithmetic progressions]

## 1. Exact Verbatim Statement (from live erdosproblems.com/195)
```tex
What is the largest $k$ such that in any permutation of $\mathbb{Z}$ there must exist a monotone $k$-term arithmetic progression $x_1<\cdots<x_k$?
```

### Raw LaTeX (`/latex/195`)
```tex
(unavailable)
```

### Primary Erdős Citations
- `[ErGr79]`: [ErGr79]
 Erdős, P. and Graham, R., Old and new problems and results in combinatorial number theory: van der Waerden's theorem and related topics.
 
 Enseign. Math.
 
 (1979), 325-344.
 (See all problems with this reference [/search_bib/ErGr79])
 (Find on Google Scholar [https://scholar.google.com/scholar?q=Old+and+new+problems+and+results+in+combinatorial+number+theory%3A+van+der+Waerden%27s+theorem+and+related+topics])
 
 (MR 0570317) [https://mathscinet.ams.org/mathscinet/relay-station?mr=0570317]
- `[ErGr80]`: [ErGr80]
 Erdős, P. and Graham, R., Old and new problems and results in combinatorial number theory.
 
 Monographies de L'Enseignement Mathematique
 
 (1980).
 (See all problems with this reference [/search_bib/ErGr80])
 (Find on Google Scholar [https://scholar.google.com/scholar?q=Old+and+new+problems+and+results+in+combinatorial+number+theory])
 
 (MR 0592420) [https://mathscinet.ams.org/mathscinet/relay-station?mr=0592420]

### Additional Notes on erdosproblems.com/195
Geneson [Ge19] [#bib-container195] proved that $k\leq 5$. Adenwalla [Ad22] [#bib-container195] proved that $k\leq 4$.

See also [194] [/194] and [196] [/196].

### Recent Developments Box (2026+)
(none)

### Status Hints on Live Page
- Formalised statement?

## 2. `teorth/erdosproblems` YAML
```yaml
- number: "195"
  prize: "no"
  informal_status:
    state: "open"
    last_update: "2025-08-31"
  formal_status:
    state: "unformalized"
  status:
    state: "open"
    last_update: "2025-08-31"
  oeis: ["N/A"]
  formalized:
    state: "yes"
    last_update: "2026-01-18"
  tags: ["arithmetic progressions"]
```

## 3. Red Flags Summary (0 live flags)
- None on live page/forum.

## 4. Live Forum Posts (0 total)
## 5. Local Caches (`solved-conjectures`, `teorth` open PRs, OpenAI Math, JSP, LeftToSolve, Claims)
- **teorth_open_prs_issues**: 0 hits
- **tree_main.json**: 0 hits
- **tree_research.json** (16 hits):
  - research/erdos-195-signed-monotone-progressions
  - research/erdos-195-signed-monotone-progressions/AFFINE-LIMITS.md
  - research/erdos-195-signed-monotone-progressions/BINARY-BLOCKS.md
  - research/erdos-195-signed-monotone-progressions/CONCENTRATION.md
  - research/erdos-195-signed-monotone-progressions/FOLDING.md
  - research/erdos-195-signed-monotone-progressions/HO-EXTENSION.md
  - research/erdos-195-signed-monotone-progressions/PREFIX-STRUCTURE.md
  - research/erdos-195-signed-monotone-progressions/RADIAL.md
  - research/erdos-195-signed-monotone-progressions/README.md
  - research/erdos-195-signed-monotone-progressions/REFLECTION.md
  - research/erdos-195-signed-monotone-progressions/SPLIT-TAILS.md
  - research/erdos-195-signed-monotone-progressions/TAIL-ORDER.md
  - research/erdos-195-signed-monotone-progressions/TWO-SIGN-MERGES.md
  - research/erdos-195-signed-monotone-progressions/check_concentration.py
  - research/erdos-195-signed-monotone-progressions/check_split_tail.py
  - research/erdos-195-signed-monotone-progressions/check_tail_order.py
- **HISTORY_full.md**: 0 hits
- **gh_issues_1000.json**: 0 hits
- **gh_prs_1000.json**: 0 hits
- **gh_issues_open.json**: 0 hits
- **gh_prs_open.json**: 0 hits
- **claims:megaswarm-erdos-20261224/claims.json** (2 hits):
  - "195": {
  - "note": "Tier-B genuinely open; has research/erdos-195-signed-monotone-progressions & open issue #810",
- **peer_swarm_files** (1 hits):
  - sibling megaswarm workspace
- **openai_math**: 0 hits
- **justin_sun_prize_prs**: 0 hits
- **lefttosolve_prs**: 0 hits
- **repo_state_erdos_inventory**: 0 hits

## 6. `google-deepmind/formal-conjectures`
- URL: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/195.lean
- Categories: ['@[category research open, question value, AMS 5]', '@[category research solved, AMS 5, formal_proof using lean4 at\n  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000018"]', '@[category research solved, AMS 5, formal_proof using lean4 at\n  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000018"]']
- Mentions of solved/proved/arXiv:
  - `arXiv:2211.04451 (2022).`
  - `Geneson [Ge19] proved that k ≤ 5.`
  - `@[category research solved, AMS 5, formal_proof using lean4 at`
  - `Adenwalla [Ad22] proved that k ≤ 4.`
  - `@[category research solved, AMS 5, formal_proof using lean4 at`

## 7. External Venues (Ulam, Palomar, HexagonMath, DataCite, arXiv, OpenAlex)
```json
{
  "ulam_ai": {
    "url": "https://www.ulam.ai/research/erdos195.pdf",
    "http": 404
  },
  "palomar": [
    {
      "id": "PALOMAR-2026-12-15-000018",
      "title": "Additive Complements, Planar Distinct Distances, Cube Sums, and Ramsey Theory",
      "created": null,
      "abstract": "Sorry-free Lean 4.35.0 / Mathlib formalization consolidating 33 checked statements from `google-deepmind/formal-conjectures` across 3 thematic sub-bundles (AdditiveComplementsCubesDivisorsAndColoring, Erdos652PlanarDistinctDistancesAndCrossingLemma, ",
      "url": ""
    },
    {
      "id": "PALOMAR-2026-12-05-000070",
      "title": "Uniform Sub-Two-Thirds Path Decomposition Bounds for Regular and Bounded-Ratio Graphs",
      "created": null,
      "abstract": "Standalone Lean 4.35.0 formalization toward Gallai's Path Decomposition Conjecture (1966; Erdos Problem #583) that improves the linear coefficient 2/3 of the universal floor(2n/3) benchmark of Yan (1998) and Dean-Kouider (2000), giving a uniform impr",
      "url": ""
    }
  ],
  "hexagonmath": [],
  "arxiv": [],
  "openalex": [],
  "datacite": [
    {
      "doi": "10.5281/zenodo.25447485",
      "created": "2026-12-20T10:29:23Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem #195 (Wave 1): Kernel-Verified Partial Results, Ray Reductions, and Structural Obstructions in Lean 4",
      "q": "\"Erdős\" \"195\""
    },
    {
      "doi": "10.5281/zenodo.25447486",
      "created": "2026-12-20T10:29:22Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem #195 (Wave 1): Kernel-Verified Partial Results, Ray Reductions, and Structural Obstructions in Lean 4",
      "q": "\"Erdős\" \"195\""
    },
    {
      "doi": "10.5281/zenodo.24952590",
      "created": "2026-12-07T20:38:43Z",
      "publisher": "Zenodo",
      "title": "Exact Extension of Erdős Problem 819 (Sequence A400702) Through N = 168 and Overflow-Dominant Regime Inversion",
      "q": "\"Erdős\" \"195\""
    },
    {
      "doi": "10.5281/zenodo.24865870",
      "created": "2026-12-05T15:07:20Z",
      "publisher": "Zenodo",
      "title": "Exact Extension of Erdős Problem 819 (Sequence A400702) Through N = 168 and Overflow-Dominant Regime Inversion",
      "q": "\"Erdős\" \"195\""
    },
    {
      "doi": "10.5281/zenodo.18359260",
      "created": "2026-01-24T09:08:26Z",
      "publisher": "Dean Allan Kulik",
      "title": "The Nexus Recursive Harmonic Framework: Reality as Unbounded, Observerless Computation (SILR / RHA / CST) Ver 2",
      "q": "\"Erdős\" \"195\""
    },
    {
      "doi": "10.5281/zenodo.18358304",
      "created": "2026-01-24T08:22:06Z",
      "publisher": "Dean Allan Kulik",
      "title": "The Nexus Recursive Harmonic Framework   ## Reality as Unbounded, Observerless Computation (SILR / RHA / CST)",
      "q": "\"Erdős\" \"195\""
    },
    {
      "doi": "10.5281/zenodo.24732204",
      "created": "2026-12-01T22:13:43Z",
      "publisher": "Zenodo",
      "title": "Erdős–Graham Two-Set Permutation Problem: Nonempty Polynomial Return Tails to Open Torus Sets Obstruct Counterexamples: A Joint Polynomial Return-Time Obstruction for the Erdős–Gra",
      "q": "\"monotone\" \"arithmetic progression\" permutation"
    },
    {
      "doi": "10.5281/zenodo.24732205",
      "created": "2026-12-01T22:13:42Z",
      "publisher": "Zenodo",
      "title": "Erdős–Graham Two-Set Permutation Problem: Nonempty Polynomial Return Tails to Open Torus Sets Obstruct Counterexamples: A Joint Polynomial Return-Time Obstruction for the Erdős–Gra",
      "q": "\"monotone\" \"arithmetic progression\" permutation"
    },
    {
      "doi": "10.5281/zenodo.22720544",
      "created": "2026-09-12T06:08:37Z",
      "publisher": "Zenodo",
      "title": "A permutation of the natural numbers avoiding monotone four-term arithmetic progressions",
      "q": "\"monotone\" \"arithmetic progression\" permutation"
    },
    {
      "doi": "10.5281/zenodo.22720543",
      "created": "2026-09-12T06:08:37Z",
      "publisher": "Zenodo",
      "title": "A permutation of the natural numbers avoiding monotone four-term arithmetic progressions",
      "q": "\"monotone\" \"arithmetic progression\" permutation"
    },
    {
      "doi": "10.48550/arxiv.2609.02939",
      "created": "2026-09-04T01:56:54Z",
      "publisher": "arXiv",
      "title": "Structural rigidity in the Erdős-Graham two-set permutation problem",
      "q": "\"monotone\" \"arithmetic progression\" permutation"
    }
  ]
}
```