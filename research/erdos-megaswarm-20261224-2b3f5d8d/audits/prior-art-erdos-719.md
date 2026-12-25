# Prior-Art & Open-Status Audit — Erdős #719

- **Auditor**: `prior-art-b-2`
- **Audit UTC timestamp**: 2026-12-25 00:14:05Z
- **Stage**: Stage 1 Claim-Time Screen
- **Live URL**: https://www.erdosproblems.com/719 (Forum: https://www.erdosproblems.com/forum/thread/719)
- **HTTP status**: 200
- **YAML Status**: `status=open` | `informal_status=open` | `formal_status=unformalized`
- **Prize**: no
- **Tags**: graph theory [/tags/graph theory] | 

hypergraphs [/tags/hypergraphs]
- **OEIS**: none

## 1. Exact Verbatim Statement (live erdosproblems.com/719)
```tex
Let $\mathrm{ex}_r(n;K_{r+1}^r)$ be the maximum number of $r$-edges that can be placed on $n$ vertices without forming a $K_{r+1}^r$ (the $r$-uniform complete graph on $r+1$ vertices).

Is every $r$-hypergraph $G$ on $n$ vertices the union of at most $\mathrm{ex}_{r}(n;K_{r+1}^r)$ many copies of $K_r^r$ and $K_{r+1}^r$, no two of which share a $K_r^r$?
```

### Raw LaTeX (`/latex/719`)
```tex
719 | Erdős Problems

document.addEventListener('click', (e) => {
 // Toggle reply form
 const toggle = e.target.closest('.reply-toggle');
 if (toggle) {
 const id = toggle.getAttribute('data-target');
 const form = document.getElementById(id);
 if (form) form.classList.toggle('hidden');
 }
 // Reply with quote
 const quoteBtn = e.target.closest('.reply-quote');
 if (quoteBtn) {
 const id = quoteBtn.getAttribute('data-target');
 const form = document.getElementById(id);
 if (!form) return;
 const ta = form.querySelector('textarea');
 const raw = quoteBtn.getAttribute('data-raw') || '';
 const quoted = raw.split('\n').map(l => '> ' + l).join('\n') + '\n\n';
 ta.value = quoted;
 form.classList.remove('hidden');
 ta.focus();
 const len = ta.value.length;
 ta.setSelectionRange(len, len);
 }
});

function addNewBox(key, problem_id, shouldScroll = false) {
 const local_id = 'bib-container' + String(problem_id);
 const container = document.getElementById(local_id);
 if (!container) return;

 container.innerHTML = "";

 fetch(`/bibs/${encodeURIComponent(key)}`)
 .then(res => {
 if (!res.ok) throw new Error(`HTTP ${res.status}`);
 return res.text();
 })
 .then(html => {
 container.innerHTML = html;

 if (shouldScroll) {
 requestAnimationFrame(() => {
 container.scrollIntoView({
 behavior: "smooth",
 block: "start"
 });
 });
 }
 })
 .catch(err => {
 console.error("Failed to load bib:", err);
 container.textContent = "Unable to load reference.";

 if (shouldScroll) {
 container.scrollIntoView({
 behavior: "smooth",
 block: "start"
 });
 }
 });
}

const filledSVG = `

 

 `;
const outlineSVG = `

 

 `;

document.addEventListener("click", async (e) => {
 const btn = e.target.closest(".fav-btn");
 if (!btn) return;

 e.preventDefault();
 const problemId = btn.dataset.problemId;

 try {
 const res = await fetch(`/forum/toggle_favourite/${problemId}`, { method: "POST" });
 const data = await res.json();

 btn.dataset.favourited = data.favourited ? "true" : "false";
 btn.innerHTML 
```

### Primary Erdős Citations
- `[Er81]`: [Er81]
 Erdős, P., On the combinatorial problems which I would most like to see solved.
 
 Combinatorica
 
 (1981), 25-42.
 (See all problems with this reference [/search_bib/Er81])
 (Find on Google Scholar [https://scholar.google.com/scholar?q=On+the+combinatorial+problems+which+I+would+most+like+to+see+solved])
 
 (MR 602413) [https://mathscinet.ams.org/mathscinet/relay-station?mr=602413]

### Additional Notes on erdosproblems.com/719
A conjecture of Erdős and Sauer.

### Recent Developments Box
This project [https://github.com/Javilop/erdos-719-large-rank] claims an affirmative proof for all sufficiently large $r$ (and all $n$).

### Status Hints on Live Page
- This page was last edited 24 December 2026.
- Formalised statement?
- OEIS

## 2. `teorth/erdosproblems` YAML Entry
```yaml
- number: "719"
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
    last_update: "2026-10-07"
  forum:
    posts: 1
    proof_claims: 1
  tags: ["graph theory", "hypergraphs"]
```

## 3. Red Flags Summary (2 live flags)
- **FLAG**: RECENT_DEVELOPMENTS: This project [https://github.com/Javilop/erdos-719-large-rank] claims an affirmative proof for all sufficiently large $r$ (and all $n$).
- **FLAG**: POST post-4241 (Rafikzeraoulia2025, 23:43 on 08 Feb 2026) [counterexample]: For $r=3$, if $m=|E(G)|$ and $\nu(G)$ is the maximum number of edge-disjoint
copies of $K_4^3$ in $G$, then the optimal decomposition into edge-disjoint
$K_4^3$'s plus single edges uses exactly $m-3\nu(G)$ parts.

I exhaustively checked all

## 4. Live Forum Comments (1 total)
### post-4241 — Rafikzeraoulia2025 (23:43 on 08 Feb 2026) [flags: counterexample]
For $r=3$, if $m=|E(G)|$ and $\nu(G)$ is the maximum number of edge-disjoint
copies of $K_4^3$ in $G$, then the optimal decomposition into edge-disjoint
$K_4^3$'s plus single edges uses exactly $m-3\nu(G)$ parts.

I exhaustively checked all $2^{\binom{6}{3}}=2^{20}$ $3$-graphs on $n=6$ vertices:
$\mathrm{ex}_3(6;K_4^3)=14$, and for every $G$ on $6$ vertices one has
$m-3\nu(G)\le 14$ (so no counterexample exists for $`(r,n)=(3,6)`$). Code available
on request.

Also $(r,n)=(7,8)$ is immediate: on $8$ vertices there are exactly $8$ $7$-edges,
so $\mathrm{ex}_7(8;K_8^7)=7$, and any $7$-graph on $8$ vertices decomposes into
$\le 7$ single edges if $m\le 7$, or into one $K_8^7$ if $m=8$.

## 5. Local Caches (`solved-conjectures`, `teorth`, Formalpedia, Principia, OpenAI Math, JSP, OMA, Omega, EPAD, Screening, Claims)
- **sc_repo_inventory** (1 hits):
  - origin/research: research/erdos-719-clique-decomposition
- **sc_origin_research_files.txt** (15 hits):
  - L3403: research/erdos-719-clique-decomposition/BOUNDED-FACE-DEGREE.md
  - L3404: research/erdos-719-clique-decomposition/CAPPED-PACKING.md
  - L3405: research/erdos-719-clique-decomposition/EXCHANGES.md
  - L3406: research/erdos-719-clique-decomposition/INDISPENSABLE-FACES.md
  - L3407: research/erdos-719-clique-decomposition/LINK-REDUCTION.md
  - L3408: research/erdos-719-clique-decomposition/LOCAL-REPAIR-OBSTRUCTION.md
  - L3409: research/erdos-719-clique-decomposition/MULTI-CONTACT.md
  - L3410: research/erdos-719-clique-decomposition/MULTIPLICITY-AUDIT.md
  - L3411: research/erdos-719-clique-decomposition/MULTIPLICITY.md
  - L3412: research/erdos-719-clique-decomposition/PACKING-ORIENTATIONS.md
  - L3413: research/erdos-719-clique-decomposition/SOURCES-719.md
  - L3414: research/erdos-719-clique-decomposition/THREE-OVERLAPS.md
  - L3415: research/erdos-719-clique-decomposition/TWO-FACE-CORE-GROUPS.md
  - L3416: research/erdos-719-clique-decomposition/check_exchanges.py
  - L3417: research/erdos-719-clique-decomposition/check_multiplicity.py
- **open_problems_json** (1 hits):
  - bucket=partly_settled_open: {'number': 719, 'url': 'https://www.erdosproblems.com/719', 'yaml_status': 'open', 'yaml_last_update': '2025-08-31', 'field': 'Graph theory: other', 'tags': ['graph theory', 'hyper
- **dec22_status_tsv** (1 hits):
  - 719	Graph theory: other	partly settled	graph theory, hypergraphs	no		LEFT: uniformity r with r+1 < 2^1024 | PALOMAR-2026-12-04-000016: Formalized Results on Written on the Wall II, Erdos Problems 561 and 719, Tree Hitting-Time Asymmetr	https://www.erdosproblems.com/719
- **teorth_open_tsv** (1 hits):
  - L22: 719	PR	2026-12-07T00:35:45Z	Link Lean proofs from Left to Solve for 49 problems (14 url additions, 35 formal_status updates)
- **epad_home** (1 hits):
  - L577: <div class="smap-row callout"><div class="smap-label"><h3><span class="sq g-open"></span>Open</h3><p>No proof or disproof is known.</p></div><div class="smap-cell"><span class="colname">no machine-che
- **0-hit local caches**: sc_origin_main_files.txt, sc_CONTENTS_full, sc_HISTORY_full, sc_gh_issues_1000.json, sc_gh_prs_1000.json, sc_gh_issues_open.json, sc_gh_prs_open.json, teorth_recent_commits, teorth_recent_prs, teorth_open_issues, fc_recent_prs, jsp_prs, oma_recent_prs, omega_recent_issues, omega_recent_prs, openai_math, principia_tree, formalpedia_tree, open_problems_catalog, count_ex_machina

## 6. `google-deepmind/formal-conjectures`
- URL: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/719.lean
- Categories: ['@[category research open, question, AMS 5]', '@[category research solved, AMS 5, formal_proof using lean4 at\n  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016&version=1"]', '@[category research solved, AMS 5, formal_proof using lean4 at\n  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016&version=1"]']
  - `[PALOMAR-2026-12-04-000016](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016).`
  - `@[category research solved, AMS 5, formal_proof using lean4 at`
  - `"https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016&version=1"]`
  - `@[category research solved, AMS 5, formal_proof using lean4 at`
  - `"https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016&version=1"]`

## 7. External Venues (Ulam, Palomar, HexagonMath, DataCite, arXiv, OpenAlex, MathOverflow, OEIS)
```json
{
  "ulam_ai": {
    "url": "https://www.ulam.ai/research/erdos719.pdf",
    "http": 404
  },
  "palomar": [
    {
      "id": "PALOMAR-2026-12-19-000164",
      "title": "Erdős Problem #719 in bounded ranges: n ≤ 2r + 1, a linear range 40n ≤ 127r − 393, and a quadratic range 8(n − 1) ≤ (r + 1)(r − 2)",
      "created": null,
      "url": "",
      "q": "Erdos 719"
    },
    {
      "id": "PALOMAR-2026-12-04-000016",
      "title": "Formalized Results on Written on the Wall II, Erdos Problems 561 and 719, Tree Hitting-Time Asymmetry, and OEIS A217785 in Lean 4",
      "created": null,
      "url": "",
      "q": "Erdos 719"
    },
    {
      "id": "PALOMAR-2026-11-29-000106",
      "title": "Erdős Problem 1009: Sauer's example",
      "created": null,
      "url": "",
      "q": "Erdos-Sauer"
    },
    {
      "id": "PALOMAR-2026-10-21-000017",
      "title": "Induced Erdős–Sauer: an n log log n bound",
      "created": null,
      "url": "",
      "q": "Erdos-Sauer"
    },
    {
      "id": "PALOMAR-2026-12-24-000107",
      "title": "Explicit Counterexamples to Linial's Conjecture for All δ ≥ 9",
      "created": null,
      "url": "",
      "q": "clique decomposition"
    },
    {
      "id": "PALOMAR-2026-12-20-000093",
      "title": "Even-hole-free graphs always had bisimplicial vertices",
      "created": null,
      "url": "",
      "q": "clique decomposition"
    },
    {
      "id": "PALOMAR-2026-12-19-000289",
      "title": "Block allocation for sparse semidefinite images: rational optimization and Poisson matching laws",
      "created": null,
      "url": "",
      "q": "clique decomposition"
    },
    {
      "id": "PALOMAR-2026-12-18-000057",
      "title": "Powerful Numbers, Greatest Prime Factors, Ramsey Partitioning, and WOWII Graph Disproofs IV",
      "created": null,
      "url": "",
      "q": "clique decomposition"
    },
    {
      "id": "PALOMAR-2026-12-13-000011",
      "title": "Induced Subgraphs, Perfect Difference Sets, Non-Dividing Sets, and Analysis",
      "created": null,
      "url": "",
      "q": "clique decomposition"
    },
    {
      "id": "PALOMAR-2026-12-04-000008",
      "title": "Clique decompositions of multipartite graphs and completion of mutually orthogonal Latin squares",
      "created": null,
      "url": "",
      "q": "clique decomposition"
    },
    {
      "id": "PALOMAR-2026-11-06-000006",
      "title": "The Strong Perfect Graph Theorem",
      "created": null,
      "url": "",
      "q": "clique decomposition"
    },
    {
      "id": "PALOMAR-2026-11-03-000019",
      "title": "Fractional clique decompositions of dense partite graphs",
      "created": null,
      "url": "",
      "q": "clique decomposition"
    }
  ],
  "hexagonmath": [],
  "datacite": {
    "error": "TimeoutError: "
  },
  "arxiv": [
    {
      "http_error": 429,
      "q": "all:\"Erdos\" AND all:\"719\""
    },
    {
      "http_error": 429,
      "q": "all:\"Erdos-Sauer\""
    },
    {
      "http_error": 429,
      "q": "all:\"clique decomposition\""
    }
  ],
  "openalex": [
    {
      "http_error": 429,
      "q": "Erdos problem 719"
    },
    {
      "http_error": 429,
      "q": "Erdos-Sauer"
    },
    {
      "http_error": 429,
      "q": "clique decomposition"
    }
  ],
  "mathoverflow": [
    {
      "title": "Important formulas in combinatorics",
      "link": "https://mathoverflow.net/questions/214927/important-formulas-in-combinatorics",
      "is_answered": true,
      "answer_count": 66,
      "q": "Erdos-Sauer"
    },
    {
      "title": "Bounds for number of (Erdős–Rado) sunflowers of a family of k-sets?",
      "link": "https://mathoverflow.net/questions/488358/bounds-for-number-of-erd%c5%91s-rado-sunflowers-of-a-family-of-k-sets",
      "is_answered": false,
      "answer_count": 0,
      "q": "Erdos-Sauer"
    },
    {
      "title": "What is the best lower bound for 3-sunflowers?",
      "link": "https://mathoverflow.net/questions/163689/what-is-the-best-lower-bound-for-3-sunflowers",
      "is_answered": true,
      "answer_count": 2,
      "q": "Erdos-Sauer"
    },
    {
      "title": "Minimal clique decompositions",
      "link": "https://mathoverflow.net/questions/259486/minimal-clique-decompositions",
      "is_answered": true,
      "answer_count": 2,
      "q": "clique decomposition"
    },
    {
      "title": "Coloring cliques of a clique decomposition of the complete graph",
      "link": "https://mathoverflow.net/questions/331273/coloring-cliques-of-a-clique-decomposition-of-the-complete-graph",
      "is_answered": true,
      "answer_count": 1,
      "q": "clique decomposition"
    },
    {
      "title": "Clique decompositions that are maximal with respect to refinement",
      "link": "https://mathoverflow.net/questions/259575/clique-decompositions-that-are-maximal-with-respect-to-refinement",
      "is_answered": true,
      "answer_count": 1,
      "q": "clique decomposition"
    },
    {
      "title": "Simple balance incomplete block design, (complete graph clique decomposition)",
      "link": "https://mathoverflow.net/questions/346583/simple-balance-incomplete-block-design-complete-graph-clique-decomposition",
      "is_answered": true,
      "answer_count": 1,
      "q": "clique decomposition"
    },
    {
      "title": "Clique number of a regular graph with respect to that of a certain edge decomposition",
      "link": "https://mathoverflow.net/questions/289385/clique-number-of-a-regular-graph-with-respect-to-that-of-a-certain-edge-decompos",
      "is_answered": true,
      "answer_count": 2,
      "q": "clique decomposition"
    },
    {
      "title": "What is the relation between size of maximum clique and branchwidth?",
      "link": "https://mathoverflow.net/questions/226005/what-is-the-relation-between-size-of-maximum-clique-and-branchwidth",
      "is_answered": true,
      "answer_count": 1,
      "q": "clique decomposition"
    },
    {
      "title": "Maximal clique intersection graphs",
      "link": "https://mathoverflow.net/questions/55002/maximal-clique-intersection-graphs",
      "is_answered": true,
      "answer_count": 3,
      "q": "clique decomposition"
    }
  ],
  "oeis": []
}
```