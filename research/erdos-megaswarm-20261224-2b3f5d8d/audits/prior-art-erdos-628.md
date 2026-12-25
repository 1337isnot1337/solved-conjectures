# Prior-Art & Open-Status Audit — Erdős #628

- **Audit UTC timestamp**: 2026-12-25 00:05:03Z
- **Mode**: CLAIM-TIME (Stage 1 Screen)
- **Live URL**: https://www.erdosproblems.com/628 (Forum: https://www.erdosproblems.com/forum/thread/628)
- **HTTP status**: 200
- **Prize**: None / $0
- **Tags**: graph theory [/tags/graph theory] | 

chromatic number [/tags/chromatic number]

## 1. Exact Verbatim Statement (from live erdosproblems.com/628)
```tex
Let $G$ be a graph with chromatic number $k$ containing no $K_k$. If $a,b\geq 2$ and $a+b=k+1$ then must there exist two disjoint subgraphs of $G$ with chromatic numbers $\geq a$ and $\geq b$ respectively?
```

### Raw LaTeX (`/latex/628`)
```tex
(unavailable)
```

### Primary Erdős Citations
- `[Er68b]`: [Er68b]
 Erdős, P., Problem 2.
 
 Theory of Graphs
 
 (1968), 361.
 (See all problems with this reference [/search_bib/Er68b])
 (Find on Google Scholar [https://scholar.google.com/scholar?q=Problem+2])

### Additional Notes on erdosproblems.com/628
This property is sometimes called being $(a,b)$-splittable. A question of Erdős and Lovász (often called the Erdős-Lovász Tihany conjecture). Erdős [Er68b] [#bib-container628] originally asked about $a=b=3$ which was proved by Brown and Jung [BrJu69] [#bib-container628] (who in fact prove that $G$ must contain two vertex disjoint odd cycles).

Balogh, Kostochka, Prince, and Stiebitz [BKPS09] [#bib-container628] have proved the full conjecture for quasi-line graphs and graphs with independence number $2$.

For more partial results in this direction see the comprehensive survey of this problem by Song [So22] [#bib-container628].

This problem is #85 in Coloring, Packing, and Covering [https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/DecomposeToIncreaseChromaticNumber.html] in the graphs problem collection.

### Recent Developments Box (2026+)
(none)

### Status Hints on Live Page
- This page was last edited 20 December 2026.
- Formalised statement?

## 2. `teorth/erdosproblems` YAML
```yaml
- number: "628"
  prize: "no"
  informal_status:
    state: "falsifiable"
    last_update: "2025-08-31"
  formal_status:
    state: "unformalized"
  status:
    state: "falsifiable"
    last_update: "2025-08-31"
  oeis: ["N/A"]
  formalized:
    state: "yes"
    last_update: "2026-08-03"
  forum:
    posts: 3
  comments: "Erdős-Lovász Tihany Conjecture"
  tags: ["graph theory", "chromatic number"]
```

## 3. Red Flags Summary (3 live flags)
- **FLAG**: POST post-8498 (BitterLemma, 18:24 on 17 Aug 2026) [arxiv,claude,counterexample,lean,proved,settled]: The order-13 double-critical census, completed at $k = 6$ and $k = 7$.

Prior work. The $a = 2$ case of Erdős–Lovász Tihany ($b = k-1$) reduces to the Double-Critical Graph Conjecture: every connected double-critical $k$
- **FLAG**: POST post-7988 (Alfaiz, 06:30 on 23 Jul 2026) [arxiv,proved,needs_update=3]: Z. Song in [So26] [https://arxiv.org/pdf/2607.20376] has proved that this conjecture holds for all even-hole-free graphs.
- **FLAG**: POST post-1456 (Quanyu_Tang, 18:03 on 25 Oct 2025) [arxiv,needs_update=2]: This problem is usually referred to as the Erdős-Lovász Tihany Conjecture. For an up-to-date overview, see Song's survey "The Erdős-Lovász Tihany Conjecture -- a survey'' (PDF [https://sciences.ucf.edu/math/zxsong/wp-con

## 4. Live Forum Posts (3 total)
### post-8498 — BitterLemma (18:24 on 17 Aug 2026) [flags: arxiv, claude, counterexample, lean, proved, settled]
The order-13 double-critical census, completed at $k = 6$ and $k = 7$.

Prior work. The $a = 2$ case of Erdős–Lovász Tihany ($b = k-1$) reduces to the Double-Critical Graph Conjecture: every connected double-critical $k$-chromatic graph is $K_k$, where double-critical means $`\chi(G-\{x,y\}) = k-2`$ for every edge $xy$. Connectedness is not decoration: $K_k$ plus an isolated vertex is $k$-chromatic and double-critical and is not $K_k$. None of that reduction is ours, and neither is the $\le 12$ result it is checked against.

$k \le 5$, at every order, is Stiebitz, "Subgraphs of colour-critical graphs", Combinatorica 7 (1987) 303–312.

"No noncomplete connected double-critical graph on at most 12 vertices" is usually cited to Kriesell and Pedersen (Discrete Math. Theor. Comput. Sci. 17:2 (2015)), where it is asserted in the introduction, p. 50. The proof is elsewhere: an unpublished two-page note, A. S. Pedersen, "No non-complete double-critical graph on less than 13 vertices", 24 September 2012. Its host URL is dead; the copy we read is at web.archive.org/web/20170829001215/http://imada.sdu.dk/~asp/noSmallNonCompleteDC.pdf [https://web.archive.org/web/20170829001215/http://imada.sdu.dk/~asp/noSmallNonCompleteDC.pdf]. That note is not a census, and the present computation is not a bigger version of it. It combines Stiebitz's $k \le 5$; the Kawarabayashi–Pedersen–Toft bound that a 6-chromatic example needs at least 12 vertices; one SAGE check against Royle's catalogue of 12-verte

### post-7988 — Alfaiz (06:30 on 23 Jul 2026) [flags: arxiv, proved, needs_update=3]
Z. Song in [So26] [https://arxiv.org/pdf/2607.20376] has proved that this conjecture holds for all even-hole-free graphs.

### post-1456 — Quanyu_Tang (18:03 on 25 Oct 2025) [flags: arxiv, needs_update=2]
This problem is usually referred to as the Erdős-Lovász Tihany Conjecture. For an up-to-date overview, see Song's survey "The Erdős-Lovász Tihany Conjecture -- a survey'' (PDF [https://sciences.ucf.edu/math/zxsong/wp-content/uploads/sites/13/2022/02/Survey_V1.pdf]). The survey records many additional positive cases beyond the ones already listed on this page. For example, this conjecture holds for every graph $`G`$ with independence number $`\alpha(G)\ge 3`$ that has no hole of length $`\ell`$ with $`4\le \ell \le 2\alpha(G)-1`$; see (arXiv:1805.11437 [https://arxiv.org/abs/1805.11437]) for this result.
A recent progress not covered in the survey is due to Longbrake and Tariq (arXiv:2406.15164 [https://arxiv.org/abs/2406.15164]).

 
 
 
(The site has been updated to address this comment.)

## 5. Local Caches (`solved-conjectures`, `teorth` open PRs, OpenAI Math, JSP, LeftToSolve, Claims)
- **teorth_open_prs_issues**: 0 hits
- **tree_main.json**: 0 hits
- **tree_research.json**: 0 hits
- **HISTORY_full.md**: 0 hits
- **gh_issues_1000.json**: 0 hits
- **gh_prs_1000.json**: 0 hits
- **gh_issues_open.json**: 0 hits
- **gh_prs_open.json**: 0 hits
- **peer_swarm_files**: 0 hits
- **openai_math**: 0 hits
- **justin_sun_prize_prs**: 0 hits
- **lefttosolve_prs**: 0 hits
- **repo_state_erdos_inventory**: 0 hits

## 6. `google-deepmind/formal-conjectures`
- URL: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/628.lean
- Categories: ['@[category research open, AMS 5]', '@[category research solved, AMS 5,\n  formal_proof using lean4 at\n    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000029&version=1"]', '@[category research solved, AMS 5]', '@[category research solved, AMS 5,\n  formal_proof using lean4 at\n    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000032&version=1"]']
- Mentions of solved/proved/arXiv:
  - `Erdős [Er68b] originally asked about $a=b=3$ which was proved by Brown and Jung [BrJu69] (who in fact prove that $G$ must contain two vertex`
  - `@[category research solved, AMS 5,`
  - `Balogh, Kostochka, Prince, and Stiebitz [BKPS09] proved the conjecture for quasi-line graphs.`
  - `@[category research solved, AMS 5]`
  - `Balogh, Kostochka, Prince, and Stiebitz [BKPS09] proved the conjecture for graphs with independence number 2.`
  - `@[category research solved, AMS 5,`

## 7. External Venues (Ulam, Palomar, HexagonMath, DataCite, arXiv, OpenAlex)
```json
{
  "ulam_ai": {
    "url": "https://www.ulam.ai/research/erdos628.pdf",
    "http": 404
  },
  "palomar": [
    {
      "id": "PALOMAR-2026-11-29-000032",
      "title": "Erdős Problem 628 (Independence Number 2): BKPS Theorem (2009) in Lean 4",
      "created": null,
      "abstract": "A complete, sorry-free Lean 4 / Mathlib formalization of the Balogh–Kostochka–Prince–Stiebitz (2009) theorem establishing the Erdős–Lovász Tihany conjecture for graphs with independence number 2: every finite K_k-free graph G with alpha(G) = 2 and ch",
      "url": ""
    },
    {
      "id": "PALOMAR-2026-11-29-000029",
      "title": "Erdős Problem 628 (k = 5, a = b = 3): Brown–Jung Theorem (1969) in Lean 4",
      "created": null,
      "abstract": "A complete, sorry-free Lean 4 / Mathlib formalization of the k = 5, a = b = 3 case of the Erdős–Lovász Tihany conjecture, proved by W. G. Brown and H. A. Jung (1969): every finite K_5-free graph G with chromatic number 5 admits a vertex partition V =",
      "url": ""
    }
  ],
  "arxiv": [],
  "openalex": [],
  "hexagonmath": [],
  "datacite": [
    {
      "doi": "10.5281/zenodo.25234623",
      "created": "2026-12-15T11:12:42Z",
      "publisher": "Zenodo",
      "title": "Computer-Free Proof and Lean 4 Formalization of the Erdos-Lovasz-Tihany Conjecture for (4, 5) with alpha(G) <= 3, All (s, t) with alpha(G) <= 2, and (K5, I4)-Free Chromatic Rigidit",
      "q": "\"Erdos\" \"628\""
    },
    {
      "doi": "10.5281/zenodo.24765184",
      "created": "2026-12-03T00:24:47Z",
      "publisher": "Zenodo",
      "title": "Eight Classical Graph Conjectures in Lean 4: Kernel-Checked Partial Results, Certificates and Reductions",
      "q": "\"Tihany\" conjecture"
    },
    {
      "doi": "10.5281/zenodo.24765185",
      "created": "2026-12-03T00:24:47Z",
      "publisher": "Zenodo",
      "title": "Eight Classical Graph Conjectures in Lean 4: Kernel-Checked Partial Results, Certificates and Reductions",
      "q": "\"Tihany\" conjecture"
    },
    {
      "doi": "10.48550/arxiv.2607.20376",
      "created": "2026-07-23T02:01:38Z",
      "publisher": "arXiv",
      "title": "The Erdős-Lovász Tihany Conjecture holds for all even-hole-free graphs",
      "q": "\"Tihany\" conjecture"
    },
    {
      "doi": "10.7916/d87m0637",
      "created": "2014-07-14T19:38:20Z",
      "publisher": "Columbia University",
      "title": " Graph Structure and Coloring",
      "q": "\"Tihany\" conjecture"
    },
    {
      "doi": "10.48550/arxiv.2406.15164",
      "created": "2024-06-24T01:45:21Z",
      "publisher": "arXiv",
      "title": "Some Cases of the Erdős-Lovász Tihany Conjecture for Claw-free Graphs",
      "q": "\"Tihany\" conjecture"
    },
    {
      "doi": "10.48550/arxiv.2008.08015",
      "created": "2022-02-25T09:38:35Z",
      "publisher": "arXiv",
      "title": "Enhancing the Erdős-Lovász Tihany Conjecture for line graphs of multigraphs",
      "q": "\"Tihany\" conjecture"
    },
    {
      "doi": "10.48550/arxiv.hep-ph/0102127",
      "created": "2022-03-19T22:24:04Z",
      "publisher": "arXiv",
      "title": "Pomeron and AdS/CFT Correspondence for QCD",
      "q": "\"Tihany\" conjecture"
    },
    {
      "doi": "10.48550/arxiv.1309.1020",
      "created": "2022-03-10T14:52:08Z",
      "publisher": "arXiv",
      "title": "On the Erdös-Lovász Tihany Conjecture for Claw-Free Graphs",
      "q": "\"Tihany\" conjecture"
    },
    {
      "doi": "10.48550/arxiv.1805.11437",
      "created": "2022-03-02T08:51:34Z",
      "publisher": "arXiv",
      "title": "Erdős-Lovász Tihany Conjecture for graphs with forbidden holes",
      "q": "\"Tihany\" conjecture"
    },
    {
      "doi": "10.48550/arxiv.2008.08017",
      "created": "2022-02-25T09:38:44Z",
      "publisher": "arXiv",
      "title": "Enhancing the Erdős-Lovász Tihany Conjecture for graphs with independence number two",
      "q": "\"Tihany\" conjecture"
    },
    {
      "doi": "10.48550/arxiv.2106.01136",
      "created": "2022-02-23T07:46:29Z",
      "publisher": "arXiv",
      "title": "Some remarks on even-hole-free graphs",
      "q": "\"Tihany\" conjecture"
    },
    {
      "doi": "10.5281/zenodo.25595060",
      "created": "2026-12-24T09:11:24Z",
      "publisher": "Zenodo",
      "title": "Double-Critical Edge Graphs: Two Conjectures Disproved",
      "q": "\"double-critical\" graph"
    },
    {
      "doi": "10.5281/zenodo.25595063",
      "created": "2026-12-24T09:11:22Z",
      "publisher": "Zenodo",
      "title": "Double-Critical Edge Graphs: Two Conjectures Disproved",
      "q": "\"double-critical\" graph"
    },
    {
      "doi": "10.5281/zenodo.25025160",
      "created": "2026-12-09T21:48:00Z",
      "publisher": "Zenodo",
      "title": "Prescribed Erdős–Lovász Tihany Splits in Claw-Free, Locally Bipartite, and Small-Stability Graphs",
      "q": "\"double-critical\" graph"
    },
    {
      "doi": "10.5281/zenodo.25025159",
      "created": "2026-12-09T21:48:00Z",
      "publisher": "Zenodo",
      "title": "Prescribed Erdős–Lovász Tihany Splits in Claw-Free, Locally Bipartite, and Small-Stability Graphs",
      "q": "\"double-critical\" graph"
    },
    {
      "doi": "10.48550/arxiv.2609.07988",
      "created": "2026-09-09T05:20:17Z",
      "publisher": "arXiv",
      "title": "Local Clique Covers and Chromatic Number",
      "q": "\"double-critical\" graph"
    },
    {
      "doi": "10.48550/arxiv.1108.1036",
      "created": "2022-03-12T19:15:58Z",
      "publisher": "arXiv",
      "title": "On graphs double-critical with respect to the colouring number",
      "q": "\"double-critical\" graph"
    },
    {
      "doi": "10.48550/arxiv.1007.5400",
      "created": "2022-03-14T07:27:39Z",
      "publisher": "arXiv",
      "title": "Complete and almost complete minors in double-critical 8-chromatic graphs",
      "q": "\"double-critical\" graph"
    },
    {
      "doi": "10.48550/arxiv.0810.3133",
      "created": "2022-03-15T17:22:08Z",
      "publisher": "arXiv",
      "title": "Double-critical graphs and complete minors",
      "q": "\"double-critical\" graph"
    }
  ]
}
```