# Prior-Art & Open-Status Audit — Erdős #660

- **Auditor**: `prior-art-b-2`
- **Audit UTC timestamp**: 2026-12-25 00:15:36Z
- **Stage**: Stage 1 Claim-Time Screen
- **Live URL**: https://www.erdosproblems.com/660 (Forum: https://www.erdosproblems.com/forum/thread/660)
- **HTTP status**: 200
- **YAML Status**: `status=open` | `informal_status=open` | `formal_status=unformalized`
- **Prize**: no
- **Tags**: geometry [/tags/geometry] | 

distances [/tags/distances] | 

convex [/tags/convex]
- **OEIS**: none

## 1. Exact Verbatim Statement (live erdosproblems.com/660)
```tex
Let $x_1,\ldots,x_n\in \mathbb{R}^3$ be the vertices of a convex polyhedron. Are there at least\[(1-o(1))\frac{n}{2}\]many distinct distances between the $x_i$?
```

### Raw LaTeX (`/latex/660`)
```tex
660 | Erdős Problems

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
- `[Er97e]`: [Er97e]
 Erdős, Paul, Some of my favourite unsolved problems.
 
 Math. Japon.
 
 (1997), 527-537.
 (See all problems with this reference [/search_bib/Er97e])
 (Find on Google Scholar [https://scholar.google.com/scholar?q=Some+of+my+favourite+unsolved+problems])
 
 (MR 1487304) [https://mathscinet.ams.org/mathscinet/relay-station?mr=1487304]

### Additional Notes on erdosproblems.com/660
For the similar problem in $\mathbb{R}^2$ there are always at least $n/2$ distances, as proved by Altman [Al63] [#bib-container660] (see [93] [/93]). In [Er75f] [#bib-container660] Erdős claims that Altman proved that the vertices determine $\gg n$ many distinct distances, but gives no reference.

### Recent Developments Box
(none)

### Status Hints on Live Page
- This page was last edited 01 January 2026.
- Formalised statement?
- OEIS

## 2. `teorth/erdosproblems` YAML Entry
```yaml
- number: "660"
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
    last_update: "2026-08-09"
  forum:
    posts: 3
  comments: "ambiguous statement"
  tags: ["geometry", "distances", "convex"]
```

## 3. Red Flags Summary (0 live flags)
- None on live page/forum.

## 4. Live Forum Comments (1 total)
### post-1396 — kiwomuc (13:32 on 23 Oct 2025) [flags: none]
Is this the correct problem formulation? It would seem that a pyramid with a regular (n-1)-gon as its base would already have at least (n-1)/2 distances (follows from Problem 93). Then by making the height arbitrarily large, one would get one more distinct distance and since (n-1)/2 + 1 > n/2 > (1-c)n/2 the problem is trivial.

 
 
 
(The site has been updated to address this comment.)

## 5. Local Caches (`solved-conjectures`, `teorth`, Formalpedia, Principia, OpenAI Math, JSP, OMA, Omega, EPAD, Screening, Claims)
- **sc_repo_inventory** (1 hits):
  - origin/research: research/erdos-660-convex-polyhedron-distances
- **sc_origin_research_files.txt** (15 hits):
  - L3275: research/erdos-660-convex-polyhedron-distances/README.md
  - L3276: research/erdos-660-convex-polyhedron-distances/coaxial-circles.md
  - L3277: research/erdos-660-convex-polyhedron-distances/cycle-supports.md
  - L3278: research/erdos-660-convex-polyhedron-distances/cyclotomic-height-separation.md
  - L3279: research/erdos-660-convex-polyhedron-distances/displacement-directions.md
  - L3280: research/erdos-660-convex-polyhedron-distances/ellipsoid-angular-rank.md
  - L3281: research/erdos-660-convex-polyhedron-distances/large-circle.md
  - L3282: research/erdos-660-convex-polyhedron-distances/pinned-deficit-constraints.md
  - L3283: research/erdos-660-convex-polyhedron-distances/prior-art.md
  - L3284: research/erdos-660-convex-polyhedron-distances/screw-orbits.md
  - L3285: research/erdos-660-convex-polyhedron-distances/spherical-two-quadratic-forms.md
  - L3286: research/erdos-660-convex-polyhedron-distances/two-form-cross-sign-orbits.md
  - L3287: research/erdos-660-convex-polyhedron-distances/two-form-even-sign-expansion.md
  - L3288: research/erdos-660-convex-polyhedron-distances/two-form-inversion-sign-orbits.md
  - L3289: research/erdos-660-convex-polyhedron-distances/two-form-macroscopic-inversion.md
- **claims:claims.json** (1 hits):
  - L70: "660": {
- **open_problems_json** (1 hits):
  - bucket=repo_tracked_unsolved_open: {'number': 660, 'url': 'https://www.erdosproblems.com/660', 'yaml_status': 'open', 'yaml_last_update': '2025-08-31', 'field': 'Geometry', 'tags': ['geometry', 'distances', 'convex'
- **screening_resolutions-2026-12-24.md** (1 hits):
  - L53: | [660](https://www.erdosproblems.com/660) | Large planar sections do not cover all convex polyhedra. | No |
- **dec22_status_tsv** (1 hits):
  - 660	Geometry	available	geometry, distances, convex	no			https://www.erdosproblems.com/660
- **epad_home** (1 hits):
  - L577: <div class="smap-row callout"><div class="smap-label"><h3><span class="sq g-open"></span>Open</h3><p>No proof or disproof is known.</p></div><div class="smap-cell"><span class="colname">no machine-che
- **openai_math_kw** (3 hits):
  - L3915: **166. The higher-dimensional Erdős distinct-distances conjecture.** For every fixed <i>d</i> ≥ 3, any <i>n</i> ≥ 2 distinct points in ℝ<sup><i>d</i></sup> determine at least $`c_d
  - L3924: For every fixed integer <i>d</i> ≥ 3, we prove that every set of <i>n</i> ≥ 2 distinct points in ℝ<sup><i>d</i></sup> determines at least $`c_d n^{2/d}`$ distinct distances, where 
  - L3931: **167. Planar distinct distances and unit-distance bounds.** Proves the weak pinned Erdős distance conjecture: for every fixed <i>ε</i> &gt; 0, all but $`o(n)`$ points of any <i>n<
- **0-hit local caches**: sc_origin_main_files.txt, sc_CONTENTS_full, sc_HISTORY_full, sc_gh_issues_1000.json, sc_gh_prs_1000.json, sc_gh_issues_open.json, sc_gh_prs_open.json, teorth_open_tsv, teorth_recent_commits, teorth_recent_prs, teorth_open_issues, fc_recent_prs, jsp_prs, oma_recent_prs, omega_recent_issues, omega_recent_prs, openai_math, principia_tree, formalpedia_tree, open_problems_catalog, count_ex_machina

## 6. `google-deepmind/formal-conjectures`
- URL: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/660.lean
- Categories: ['@[category research open, question, AMS 51 52]', '@[category research solved, AMS 51 52]', '@[category research open, question, AMS 51 52]']
  - `\mathbb{R}^2$ there are always at least $n/2$ distances, as proved by`
  - `@[category research solved, AMS 51 52]`
  - `In [Er75f] Erdős claims that Altman proved that the vertices determine $\gg n$ many distinct`

## 7. External Venues (Ulam, Palomar, HexagonMath, DataCite, arXiv, OpenAlex, MathOverflow, OEIS)
```json
{
  "ulam_ai": {
    "url": "https://www.ulam.ai/research/erdos660.pdf",
    "http": 404
  },
  "palomar": [
    {
      "id": "PALOMAR-2026-12-21-000018",
      "title": "Erdős Problem #64 (Power-of-Two Cycles): Explicit Cubic Extremal Bounds f(5) <= 378 and f(6) <= 8980",
      "created": null,
      "url": "",
      "q": "Erdos 660"
    },
    {
      "id": "PALOMAR-2026-12-24-000083",
      "title": "A homogeneous mono-monostatic polyhedron with 245 edges",
      "created": null,
      "url": "",
      "q": "convex polyhedron"
    },
    {
      "id": "PALOMAR-2026-12-19-000054",
      "title": "Complexity of edge unfolding for rational convex polyhedra with rational area triangular faces",
      "created": null,
      "url": "",
      "q": "convex polyhedron"
    },
    {
      "id": "PALOMAR-2026-11-27-000021",
      "title": "Counterexamples to Dürer's conjecture and its flat variants",
      "created": null,
      "url": "",
      "q": "convex polyhedron"
    },
    {
      "id": "PALOMAR-2026-12-19-000045",
      "title": "The Anti-Dürer Theorem",
      "created": null,
      "url": "",
      "q": "convex polyhedron"
    },
    {
      "id": "PALOMAR-2026-11-26-000029",
      "title": "Aristotle's Error, Machine-Checked: Regular Tetrahedra Do Not Fill Space",
      "created": null,
      "url": "",
      "q": "convex polyhedron"
    },
    {
      "id": "PALOMAR-2026-11-20-000013",
      "title": "Grünbaum's zone question at k = 10",
      "created": null,
      "url": "",
      "q": "convex polyhedron"
    },
    {
      "id": "PALOMAR-2026-12-24-000264",
      "title": "Three-way chromatin cooperativity: bounds for Gaussian polymers, and tests",
      "created": null,
      "url": "",
      "q": "distinct distances"
    },
    {
      "id": "PALOMAR-2026-12-24-000243",
      "title": "Finite work bounds for the early-break Hausdorff scan",
      "created": null,
      "url": "",
      "q": "distinct distances"
    },
    {
      "id": "PALOMAR-2026-12-24-000241",
      "title": "Distinct distances in planar sets with no isosceles triples",
      "created": null,
      "url": "",
      "q": "distinct distances"
    },
    {
      "id": "PALOMAR-2026-12-24-000240",
      "title": "Distinct distances in general position and finiteness of planar crescent sizes",
      "created": null,
      "url": "",
      "q": "distinct distances"
    },
    {
      "id": "PALOMAR-2026-12-24-000146",
      "title": "Optimal Quantum Information Protection in Truncated Prime-Register Systems",
      "created": null,
      "url": "",
      "q": "distinct distances"
    }
  ],
  "hexagonmath": [
    {
      "id": "2612.06538",
      "title": "A homogeneous mono-monostatic polyhedron with 245 edges",
      "createdAt": "2026-12-23 12:05:52",
      "publishedAt": "2026-12-23T12:23:36.995Z",
      "abstract": "A convex solid of uniform density is called mono-monostatic if it has exactly one stable and exactly one unstable equilibrium on a horizontal plane. The paper gives a mono-monostatic convex polyhedron with $128$ faces, $245$ edges and $119$",
      "q": "convex polyhedron"
    },
    {
      "id": "2612.02973",
      "title": "Dimension-Independent Thales-Grünbaum Lower Bounds for Homogeneous Mono-Unstable Polyhedra (V >= 8), Sharpness at N = 8, a Thickness Obstruction and an Exact Barrier at F = 100",
      "createdAt": "2026-12-16 16:40:37",
      "publishedAt": "2026-12-16T18:18:54.000Z",
      "abstract": "We develop a unified, purely geometric and dimension-independent Thales-Grünbaum method for establishing strict lower bounds on the vertex and face counts of homogeneous equilibrium polyhedra, while simultaneously clarifying the reach of sy",
      "q": "convex polyhedron"
    },
    {
      "id": "2612.01635",
      "title": "A Homogeneous Mono-Monostatic Convex Polyhedron with 112 Faces: Coupled Centre-of-Mass Optimisation, Exact Rational Certification and the Barrier at F = 111",
      "createdAt": "2026-12-13 08:49:47",
      "publishedAt": "2026-12-14T15:12:52.311Z",
      "abstract": "We construct and certify an explicit, simple, strictly non-degenerate homogeneous mono-monostatic convex polyhedron \\(P_{112} \\subset \\mathbb{R}^3\\) with exactly \\(F = 112\\) faces, \\(E = 330\\) edges and \\(V = 220\\) vertices (\\(3V = 2E\\), \\(",
      "q": "convex polyhedron"
    },
    {
      "id": "2612.01593",
      "title": "Eleven separated vertices in a homogeneous mono-unstable polyhedron",
      "createdAt": "2026-12-13 05:56:05",
      "publishedAt": "2026-12-13T06:30:42.000Z",
      "abstract": "A homogeneous convex polyhedron in three dimensions is mono-unstable if the distance to its volume centroid has exactly one strict local maximum on the boundary. We prove by integer certificates that such a polyhedron has at least eleven ve",
      "q": "convex polyhedron"
    },
    {
      "id": "2612.01131",
      "title": "All 92 Johnson solids have Hamiltonian unfoldings",
      "createdAt": "2026-12-10 19:53:27",
      "publishedAt": "2026-12-10T20:21:23.540Z",
      "abstract": "A Hamiltonian (or zipper) unfolding of a convex polyhedron cuts its surface along a Hamiltonian path of its edges and unfolds it into a single non-overlapping planar polygon, so that the polyhedron could be closed with a single zipper. Dema",
      "q": "convex polyhedron"
    },
    {
      "id": "2612.06811",
      "title": "An elementary proof of the Guth-Katz distinct distances bound",
      "createdAt": "2026-12-23 23:44:58",
      "publishedAt": "2026-12-23T23:53:11.579Z",
      "abstract": "We give a short proof of the Guth-Katz theorem on the number of distinct distances determined by a finite set of points in the plane.  The proof combines a bound based on the degree of a determinant, viewed as a polynomial in one complex va",
      "q": "distinct distances"
    },
    {
      "id": "2612.05373",
      "title": "Distinct distances in planar sets with no isosceles triples",
      "createdAt": "2026-12-21 09:26:34",
      "publishedAt": "2026-12-21T09:38:31.537Z",
      "abstract": "Suppose every three distinct points of a finite set in the Euclidean plane determine three different distances, including when they are collinear. We report a Lean proof that, for every fixed $C>0$, every sufficiently large such set of $n$ ",
      "q": "distinct distances"
    },
    {
      "id": "2612.05244",
      "title": "Distinct distances determined by planar sets in general position",
      "createdAt": "2026-12-21 04:03:22",
      "publishedAt": "2026-12-21T04:43:04.652Z",
      "abstract": "Let $h(n)$ be the minimum number of distinct distances determined by $n$ points in the Euclidean plane with no three collinear and no four concyclic. We give a proposed proof of $h(n)/n\\to\\infty$, the assertion in Erdős problem 98. Under a ",
      "q": "distinct distances"
    },
    {
      "id": "2612.04304",
      "title": "Arithmetic rigidity of planar sets with few distinct distances",
      "createdAt": "2026-12-19 11:56:40",
      "publishedAt": "2026-12-19T17:26:56.807Z",
      "abstract": "Conditionally on a recent unrefereed manuscript of Goel, which builds on one of Price (or on one explicit hypothesis read from Price's manuscript alone), we prove the conjecture of Erd\\H{o}s and Fishburn for all sufficiently large $k$: ever",
      "q": "distinct distances"
    },
    {
      "id": "2612.04101",
      "title": "Planar Sets with Few Distinct Distances Have Number-Field Structure, Rich Lines and Sharp Line Covers",
      "createdAt": "2026-12-19 00:15:41",
      "publishedAt": "2026-12-19T08:58:11.915Z",
      "abstract": "Erdős showed in 1946 that n points of the square grid determine O(n/√(log n)) distinct distances, and conjectured that no set of n points in the plane does better by more than a constant factor; this was recently proved by Price. Erdős aske",
      "q": "distinct distances"
    },
    {
      "id": "2612.03846",
      "title": "Proofs of Erdős Problem #982 and the Fishburn Conjecture for Sufficiently Large Convex Polygons",
      "createdAt": "2026-12-18 10:55:12",
      "publishedAt": "2026-12-18T11:14:11.000Z",
      "abstract": "For each vertex $p$ of a strictly convex planar $n$-gon, let $D_p$ denote the number of distinct positive distances from $p$ to the other vertices. We present a proposed proof that $\\sum_p D_p \\ge n(n-1)/2$ for all sufficiently large $n$. A",
      "q": "distinct distances"
    },
    {
      "id": "2612.03581",
      "title": "A proof of the planar Erdős distinct distances conjecture",
      "createdAt": "2026-12-17 19:24:02",
      "publishedAt": "2026-12-18T00:13:31.000Z",
      "abstract": "We prove that every set of $n\\ge2$ distinct points in the Euclidean plane determines at least $c n/\\sqrt{\\log n}$ distinct positive distances, for an absolute constant $c>0$. The square lattice gives the matching upper bound. We use equal-l",
      "q": "distinct distances"
    }
  ],
  "datacite": {
    "error": "TimeoutError: "
  },
  "arxiv": [
    {
      "http_error": 429,
      "q": "all:\"Erdos\" AND all:\"660\""
    },
    {
      "http_error": 429,
      "q": "all:\"convex polyhedron\""
    },
    {
      "http_error": 429,
      "q": "all:\"distinct distances\""
    }
  ],
  "openalex": [
    {
      "http_error": 429,
      "q": "Erdos problem 660"
    },
    {
      "http_error": 429,
      "q": "convex polyhedron"
    },
    {
      "http_error": 429,
      "q": "distinct distances"
    }
  ],
  "mathoverflow": [
    {
      "title": "Convex polyhedron in lattice points",
      "link": "https://mathoverflow.net/questions/423354/convex-polyhedron-in-lattice-points",
      "is_answered": false,
      "answer_count": 0,
      "q": "convex polyhedron"
    },
    {
      "title": "Convex polyhedron and its Gauß-curvature",
      "link": "https://mathoverflow.net/questions/210473/convex-polyhedron-and-its-gau%c3%9f-curvature",
      "is_answered": true,
      "answer_count": 1,
      "q": "convex polyhedron"
    },
    {
      "title": "Making a convex polyhedron with two sheets of paper",
      "link": "https://mathoverflow.net/questions/158500/making-a-convex-polyhedron-with-two-sheets-of-paper",
      "is_answered": false,
      "answer_count": 0,
      "q": "convex polyhedron"
    },
    {
      "title": "Wrapping a convex polyhedron with string",
      "link": "https://mathoverflow.net/questions/99196/wrapping-a-convex-polyhedron-with-string",
      "is_answered": true,
      "answer_count": 3,
      "q": "convex polyhedron"
    },
    {
      "title": "Endpoints of intrinsic diameter of a convex polyhedron",
      "link": "https://mathoverflow.net/questions/428356/endpoints-of-intrinsic-diameter-of-a-convex-polyhedron",
      "is_answered": false,
      "answer_count": 0,
      "q": "convex polyhedron"
    },
    {
      "title": "Does every convex polyhedron have a combinatorially isomorphic counterpart whose faces all have rational areas?",
      "link": "https://mathoverflow.net/questions/129677/does-every-convex-polyhedron-have-a-combinatorially-isomorphic-counterpart-whose",
      "is_answered": true,
      "answer_count": 3,
      "q": "convex polyhedron"
    },
    {
      "title": "Is a convex polyhedron determined by its edge lengths and angular defects?",
      "link": "https://mathoverflow.net/questions/466455/is-a-convex-polyhedron-determined-by-its-edge-lengths-and-angular-defects",
      "is_answered": false,
      "answer_count": 0,
      "q": "convex polyhedron"
    },
    {
      "title": "When does there exist a convex polyhedron with given edge lengths?",
      "link": "https://mathoverflow.net/questions/236422/when-does-there-exist-a-convex-polyhedron-with-given-edge-lengths",
      "is_answered": true,
      "answer_count": 1,
      "q": "convex polyhedron"
    },
    {
      "title": "On point sets with many distinct distances",
      "link": "https://mathoverflow.net/questions/269997/on-point-sets-with-many-distinct-distances",
      "is_answered": false,
      "answer_count": 0,
      "q": "distinct distances"
    },
    {
      "title": "An extension of Erdos' distinct distances problem based on circles of various radii",
      "link": "https://mathoverflow.net/questions/352099/an-extension-of-erdos-distinct-distances-problem-based-on-circles-of-various-ra",
      "is_answered": false,
      "answer_count": 0,
      "q": "distinct distances"
    }
  ],
  "oeis": []
}
```