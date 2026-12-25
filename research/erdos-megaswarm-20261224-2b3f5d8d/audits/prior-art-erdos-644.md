# Prior-Art & Open-Status Audit — Erdős #644

- **Audit UTC timestamp**: 2026-12-25 00:00:19Z
- **Mode**: CLAIM-TIME (Stage 1 Screen)
- **Live URL**: https://www.erdosproblems.com/644 (Forum: https://www.erdosproblems.com/forum/thread/644)
- **HTTP status**: 200
- **Prize**: None / $0
- **Tags**: combinatorics [/tags/combinatorics]

## 1. Exact Verbatim Statement (from live erdosproblems.com/644)
```tex
Let $f(k,r)$ be minimal such that if $A_1,A_2,\ldots$ is a family of sets, all of size $k$, such that for every collection of $r$ of the $A_is$ there is some pair $\{x,y\}$ which intersects all of the $A_j$, then there is some set of size $f(k,r)$ which intersects all of the sets $A_i$. Is it true that\[f(k,7)=(1+o(1))\frac{3}{4}k?\]Is it true that for any $r\geq 3$ there exists some constant $c_r$ such that\[f(k,r)=(1+o(1))c_rk?\]
```

### Raw LaTeX (`/latex/644`)
```tex
644 | Erdős Problems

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

 tr
```

### Primary Erdős Citations
- `[EFKT92]`: [EFKT92]
 Erdős, P. and Fon-Der-Flaass, D. and Kostochka, A. V. and
Tuza, Zs., Small transversals in uniform hypergraphs.
 
 Siberian Adv. Math.
 
 (1992), 82-88.
 (See all problems with this reference [/search_bib/EFKT92])
 (Find on Google Scholar [https://scholar.google.com/scholar?q=Small+transversals+in+uniform+hypergraphs])
 
 (MR 1157424) [https://mathscinet.ams.org/mathscinet/relay-station?mr=1157424]
- `[Er97d]`: [Er97d]
 Erdős, Paul, Some recent problems and results in graph theory.
 
 Discrete Math.
 
 (1997), 81-85.
 (See all problems with this reference [/search_bib/Er97d])
 (Find on Google Scholar [https://scholar.google.com/scholar?q=Some+recent+problems+and+results+in+graph+theory])
 
 (MR 1432220) [https://mathscinet.ams.org/mathscinet/relay-station?mr=1432220]

### Additional Notes on erdosproblems.com/644
A problem of Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] [#bib-container644], who proved that $f(k,3)=2k$ and $f(k,4)=\lfloor 3k/2\rfloor$ and $f(k,5)=\lfloor 5k/4\rfloor$, and further that $f(k,6)=k$.

### Recent Developments Box (2026+)
(none)

### Status Hints on Live Page
- Formalised statement?
- OEIS

## 2. `teorth/erdosproblems` YAML
```yaml
- number: "644"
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
  tags: ["combinatorics"]
```

## 3. Red Flags Summary (0 live flags)
- None on live page/forum.

## 4. Live Forum Posts (1 total)
### post-451 — memeister27 (11:34 on 11 Sep 2025) [flags: none]
For small fixed $r$, the functions $f(k,r)$ align with these following linear forms in $k$ that already appear in the OEIS:

$f(k,3)=2k$ -> [A005843](https://oeis.org/A005843) (even numbers).

$f(k,4)=\lfloor 3k/2 \rfloor$ ->[A032766](https://oeis.org/A032766) (numbers congruent to 0 or 1 mod 3, equivalently $\lfloor 3n/2\rfloor$).

$f(k,5)=\lfloor 5k/4 \rfloor$ -> [A032769](https://oeis.org/A032769), essentially $\lfloor 5n/4\rfloor$ up to a periodic shift, so this is not a word for word match but I think a close match.

$f(k,6)=k$ -> [A000027](https://oeis.org/A000027).

These are possible connections rather than exact formulations of the extremal problem. I do think besides $r=5$ they could be exact (up to indexing). For $r=7$ and beyond, the conjectured asymptotic $(3/4+o(1))k$ does not yet appear to have a corresponding OEIS entry, or at least one that I could find.

As a side note, from reading the OEIS links above it seems that the known values of $f(k,r)$ align with simple rational multiples of $k$ could suggest the general constants $c_r$ are rational and arise from clean modular set constructions.

## 5. Local Caches (`solved-conjectures`, `teorth` open PRs, OpenAI Math, JSP, LeftToSolve, Claims)
- **teorth_open_prs_issues**: 0 hits
- **tree_main.json**: 0 hits
- **tree_research.json**: 0 hits
- **HISTORY_full.md** (1 hits):
  - L33: New Lean modules by [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) in [PR #2870](https://github.com/1337isnot1337/solved-conjectures/pull/2870) prove the [sharp large-sample asymptotic](
- **gh_issues_1000.json**: 0 hits
- **gh_prs_1000.json** (1 hits):
  - #1819 [MERGED] Prove the fixed-seven bound for families with local scores (Erdős 644 partial)
- **gh_issues_open.json**: 0 hits
- **gh_prs_open.json**: 0 hits
- **peer_swarm_files**: 0 hits
- **openai_math**: 0 hits
- **justin_sun_prize_prs**: 0 hits
- **lefttosolve_prs**: 0 hits
- **repo_state_erdos_inventory**: 0 hits

## 6. `google-deepmind/formal-conjectures`
- URL: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/644.lean
- Categories: ['@[category textbook, AMS 5]', '@[category test, AMS 5]', '@[category research open, question, AMS 5]', '@[category research open, question, AMS 5]']

## 7. External Venues (Ulam, Palomar, HexagonMath, DataCite, arXiv, OpenAlex)
```json
{
  "ulam_ai": {
    "url": "https://www.ulam.ai/research/erdos644.pdf",
    "http": 404
  },
  "palomar": [],
  "hexagonmath": [],
  "openalex": [],
  "arxiv": [
    {
      "id": "http://arxiv.org/abs/2612.39607v1",
      "published": "2026-12-23T17:50:20Z",
      "title": "Cycles through one part of a highly connected bipartite graph",
      "summary": "Let $G$ be a $k$-connected bipartite graph with bipartition $(X,Y)$, where $k\\ge3$ and every vertex of $X$ has degree at least $δ\\ge|X|$. We prove that if no cycle of $G$ contains all the vertices of $X$, then $|Y|\\ge(k+1)δ-k^2$, and we characterise the graphs"
    },
    {
      "id": "http://arxiv.org/abs/2612.39535v1",
      "published": "2026-12-23T17:14:31Z",
      "title": "A partition proof of the Borodin-Kostochka conjecture",
      "summary": "We give a proof, formalized in Lean 4, that every finite simple graph $G$ with $Δ(G)\\ge 9$ satisfies $χ(G)\\le\\max\\{ω(G),Δ(G)-1\\}$. The main step is to partition a $K_9$-free graph of maximum degree at most nine into two $4$-colorable subgraphs. We do this by e"
    },
    {
      "id": "http://arxiv.org/abs/2612.38135v1",
      "published": "2026-12-23T01:23:26Z",
      "title": "Massively Collaborative Mathematics in the AI Era: Open Communities as a Path to the Frontier",
      "summary": "AI now writes formal proofs, and laboratories and single experts have proved major theorems with it. What can people prove together with AI? Our Goldbach is an open community in which anyone can take part with an AI system of their own, a proof checker alone d"
    },
    {
      "id": "http://arxiv.org/abs/2612.37885v1",
      "published": "2026-12-22T20:21:58Z",
      "title": "Improved Bounds for Spanning Tree Embeddings and Tree-Wheel Ramsey Numbers",
      "summary": "For a general graph $H$, the $H$-goodness of a tree $T_n$ with unbounded maximum degree does not always hold. In 2004, Chen et al. suggested that $T_n$ is $W_{2m}$-good when $Δ(T_n)$ is not very large. Hafidh and Baskoro formulated this conjecture with the exp"
    },
    {
      "id": "http://arxiv.org/abs/2612.37026v1",
      "published": "2026-12-22T13:25:16Z",
      "title": "Ramsey numbers for color-avoiding monotone paths",
      "summary": "The classical monotone subsequence theorem of Erdos and Szekeres can be viewed as a Ramsey-type result for monochromatic monotone paths in ordered graphs. We study a color-avoiding generalization to ordered hypergraphs. Let $N_k(n;q,p)$ be the least $N$ such t"
    },
    {
      "id": "http://arxiv.org/abs/2612.35370v1",
      "published": "2026-12-21T18:04:30Z",
      "title": "A new perspective on the Erdos-Salmhofer-Yau algorithm",
      "summary": "We introduce a new graph formulation of the algorithm developed by Erdos, Salmhofer and Yau, that they used to estimate diagrams in the derivation of a quantum diffusion kinetic equation. Our approach relies on a representation of Erdos, Salmhofer and Yau towe"
    },
    {
      "id": "http://arxiv.org/abs/2612.34600v1",
      "published": "2026-12-21T11:49:55Z",
      "title": "Hamiltonicity of Induced Subgraphs versus Longest Cycles and Paths",
      "summary": "In this paper, we prove that for every fixed integer $k\\ge 2$, there exist graphs of arbitrarily large order $n$ with longest cycles (respectively, longest paths) of order exactly $n-k$, such that deleting any $k$ vertices leaves a Hamiltonian graph (respectiv"
    },
    {
      "id": "http://arxiv.org/abs/2612.33470v1",
      "published": "2026-12-20T16:43:05Z",
      "title": "A proof of the Borodin--Kostochka conjecture",
      "summary": "In 1977 Borodin and Kostochka conjectured that every finite simple graph of maximum degree $Δ\\ge9$ with no clique of order $Δ$ is $(Δ-1)$-colorable. We prove this conjecture."
    },
    {
      "id": "http://arxiv.org/abs/2612.33225v1",
      "published": "2026-12-20T13:03:22Z",
      "title": "Perimeter law for eigenvalues of complex i.i.d. matrices",
      "summary": "We consider an $N\\times N$ matrix $X$ with independent, identically distributed complex entries with zero mean and variance $1/N$. We prove that the number of eigenvalues in a fixed simply connected domain $Ω$ with $C^2$ boundary and closure in the open unit d"
    },
    {
      "id": "http://arxiv.org/abs/2612.30281v1",
      "published": "2026-12-18T08:19:42Z",
      "title": "$P$-stability outside fully graphic regions",
      "summary": "We disprove a conjecture of Erdős, Miklós and Soukup on the existence of a common polynomial bound for all $P$-stable simple degree-sequence regions. The counterexamples exclude both zero and full degrees. For every real $α>2$, we show that there is a sparse $"
    }
  ],
  "datacite": [
    {
      "doi": "10.5281/zenodo.25382787",
      "created": "2026-12-18T12:32:05Z",
      "publisher": "Zenodo",
      "title": "A Four-Test Upper Bound on Transversal Numbers of k-Uniform Hypergraphs with Property (7, 2)",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25449552",
      "created": "2026-12-20T11:40:21Z",
      "publisher": "Zenodo",
      "title": "A Four-Test Upper Bound on Transversal Numbers of k-Uniform Hypergraphs with Property (7, 2)",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25390600",
      "created": "2026-12-18T16:04:18Z",
      "publisher": "Zenodo",
      "title": "A Four-Test Upper Bound on Transversal Numbers of k-Uniform Hypergraphs with Property (7, 2)",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25384162",
      "created": "2026-12-18T13:11:15Z",
      "publisher": "Zenodo",
      "title": "An Exterior-Query Upper Bound on Transversal Numbers of k-Uniform Hypergraphs with Property (7, 2)",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25382788",
      "created": "2026-12-18T12:32:05Z",
      "publisher": "Zenodo",
      "title": "An Adaptive Sixth-Edge Upper Bound on Transversal Numbers of k-Uniform Hypergraphs with Property (7, 2)",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25379819",
      "created": "2026-12-18T11:09:06Z",
      "publisher": "Zenodo",
      "title": "Upper Bounds on Transversal Numbers of k-Uniform Hypergraphs with Property (r, 2) for r in {8, 9, 10}",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25379820",
      "created": "2026-12-18T11:09:04Z",
      "publisher": "Zenodo",
      "title": "Upper Bounds on Transversal Numbers of k-Uniform Hypergraphs with Property (r, 2) for r in {8, 9, 10}",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25223343",
      "created": "2026-12-15T05:26:40Z",
      "publisher": "Zenodo",
      "title": "Bounds and exact values for 2-transversals in uniform hypergraphs with property (7,2)",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25224235",
      "created": "2026-12-15T06:58:29Z",
      "publisher": "Zenodo",
      "title": "Bounds and exact values for 2-transversals in uniform hypergraphs with property (7,2)",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25223441",
      "created": "2026-12-15T05:29:47Z",
      "publisher": "Zenodo",
      "title": "erdos-644-transversals-lean4: Pure-Kernel Lean 4 Formalization for Erdos Problem 644",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25223442",
      "created": "2026-12-15T05:29:45Z",
      "publisher": "Zenodo",
      "title": "erdos-644-transversals-lean4: Pure-Kernel Lean 4 Formalization for Erdos Problem 644",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25223344",
      "created": "2026-12-15T05:26:40Z",
      "publisher": "Zenodo",
      "title": "Local-to-Global 2-Transversals in Uniform Hypergraphs: Complete Extremal Families, Four-Candidate Cover Bounds, and Monotonicity on Erdos Problem 644",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25101123",
      "created": "2026-12-11T18:32:47Z",
      "publisher": "Zenodo",
      "title": "Kernel-Verified Transversal Upper Bounds for Uniform Hypergraphs with Properties (7,2) and (8,2)",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25101124",
      "created": "2026-12-11T18:32:45Z",
      "publisher": "Zenodo",
      "title": "Kernel-Verified Transversal Upper Bounds for Uniform Hypergraphs with Properties (7,2) and (8,2)",
      "q": "\"Erdos\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25495604",
      "created": "2026-12-21T15:49:49Z",
      "publisher": "Zenodo",
      "title": "Unified Transversal Bounds for Erdős Problem #644 and Three-Bin Hitting-Set Dichotomies in Pure-Core Lean 4",
      "q": "\"Erdős\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25495605",
      "created": "2026-12-21T15:49:49Z",
      "publisher": "Zenodo",
      "title": "Unified Transversal Bounds for Erdős Problem #644 and Three-Bin Hitting-Set Dichotomies in Pure-Core Lean 4",
      "q": "\"Erdős\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25552997",
      "created": "2026-12-23T05:22:22Z",
      "publisher": "Zenodo",
      "title": "An Exact Linear-Programming Barrier at 115/137 for a Local Configuration System Related to Erdős Problem #644",
      "q": "\"Erdős\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25560268",
      "created": "2026-12-23T09:43:17Z",
      "publisher": "Zenodo",
      "title": "An Exact Linear-Programming Barrier at 115/137 for a Local Configuration System Related to Erdős Problem #644",
      "q": "\"Erdős\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25552998",
      "created": "2026-12-23T05:22:21Z",
      "publisher": "Zenodo",
      "title": "An Exact Linear-Programming Barrier at 115/137 for a Local Configuration System Related to Erdős Problem #644",
      "q": "\"Erdős\" \"644\""
    },
    {
      "doi": "10.5281/zenodo.25323030",
      "created": "2026-12-17T10:02:40Z",
      "publisher": "Zenodo",
      "title": "Casibus Perplexis — Reproducibility audit for three partial results on Erdős problems 167 and 644",
      "q": "\"Erdős\" \"644\""
    }
  ]
}
```