# Prior-Art & Open-Status Audit — Erdős #153

- **Audit UTC timestamp**: 2026-12-25 00:02:39Z
- **Mode**: CLAIM-TIME (Stage 1 Screen)
- **Live URL**: https://www.erdosproblems.com/153 (Forum: https://www.erdosproblems.com/forum/thread/153)
- **HTTP status**: 200
- **Prize**: None / $0
- **Tags**: sidon sets [/tags/sidon sets]

## 1. Exact Verbatim Statement (from live erdosproblems.com/153)
```tex
Let $A$ be a finite Sidon set and $A+A=\{s_1<\cdots<s_t\}$. Is it true that\[\frac{1}{t}\sum_{1\leq i<t}(s_{i+1}-s_i)^2 \to \infty\]as $\lvert A\rvert\to \infty$?
```

### Raw LaTeX (`/latex/153`)
```tex
(unavailable)
```

### Primary Erdős Citations
- `[ESS94]`: [ESS94]
 Erdős, P. and Sárközy, A. and Sós, T., On Sum Sets of Sidon Sets, I.
 
 Journal of Number Theory
 
 (1994), 329-347.
 (See all problems with this reference [/search_bib/ESS94])
 (Find on Google Scholar [https://scholar.google.com/scholar?q=On+Sum+Sets+of+Sidon+Sets%2C+I])

### Additional Notes on erdosproblems.com/153
A similar problem can be asked for infinite Sidon sets.

### Recent Developments Box (2026+)
(none)

### Status Hints on Live Page
- Formalised statement?

## 2. `teorth/erdosproblems` YAML
```yaml
- number: "153"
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
    last_update: "2026-01-08"
  forum:
    posts: 7
    proof_claims: 1
  tags: ["sidon sets"]
```

## 3. Red Flags Summary (2 live flags)
- **FLAG**: POST post-6528 (leon2k2k2k, 00:13 on 20 May 2026) [gpt]: A partial result survives for asymptotically maximum Sidon sets (those with $`\mathop{\mathrm{diam}}(A) = (1+o(1))|A|^2`$). Corrected writeup at https://leon2k2k2k.github.io/erdos153_corrected.pdf [https://leon2k2k2k.github.i
- **FLAG**: POST post-6478 (leon2k2k2k, 00:34 on 16 May 2026) [gpt]: Edit: The proof below is incorrect. Here is a short proof of the statement using the shifted-intersection bound $|(A+A) \cap (A+A+d)| \leq 2|A|^{3/2}$ that Bloom extracted from the proof of Theorem 2 of [ESS94] on the #1

## 4. Live Forum Posts (4 total)
### post-6528 — leon2k2k2k (00:13 on 20 May 2026) [flags: gpt]
A partial result survives for asymptotically maximum Sidon sets (those with $`\mathop{\mathrm{diam}}(A) = (1+o(1))|A|^2`$). Corrected writeup at https://leon2k2k2k.github.io/erdos153_corrected.pdf [https://leon2k2k2k.github.io/erdos153_corrected.pdf].

The idea: by Pikhurko's uniformity lemma, an asymptotically maximum Sidon set is equidistributed in its ambient interval, which forces $A+A$ to have triangular density $\varphi(u) = \min(u, 1-u)$ in $[0, 2D]$. Near the boundary this density vanishes linearly, so $A+A$ is sparse and the gaps grow. A localization inequality (Cauchy–Schwarz on disjoint windows) turns this sparsity into a lower bound on $\sum d_i^2$: the contribution from the edge is a Riemann sum for $\int_\varepsilon^{1/2} du/u = \log(1/(2\varepsilon)) \to \infty$.

The case $`\liminf \mathop{\mathrm{diam}}(A_n)/n^2 > 1`$ remains open — Pikhurko uniformity requires asymptotic maximality. Found with the help of GPT-5.5 + Rethlas; verified by hand.

### post-6478 — leon2k2k2k (00:34 on 16 May 2026) [flags: gpt]
Edit: The proof below is incorrect. Here is a short proof of the statement using the shifted-intersection bound $|(A+A) \cap (A+A+d)| \leq 2|A|^{3/2}$ that Bloom extracted from the proof of Theorem 2 of [ESS94] on the #152 forum thread. 

Write $A+A = {s_1 < \cdots < s_t}$, $d_i = s_{i+1}-s_i$, $n = |A|$, so $t = n(n+1)/2$. Fix $R \geq 1$. Each index $i$ with $d_i = d$ gives a distinct element $s_{i+1} \in (A+A) \cap (A+A+d)$, so summing the Bloom–ESS94 bound over $`d \in \{1, \ldots, R\}`$ yields $`\#\{i : 1 \leq d_i \leq R\} \leq 2R\,n^{3/2} = o(t)`$ as $n \to \infty$. Hence at least $`(1-o(1))\,t`$ gaps satisfy $d_i > R$, so $Q(A) \geq R^2(1-o(1))$; taking $R \to \infty$ gives $Q(A_n) \to \infty$. 

Writeup at https://leon2k2k2k.github.io/erdos153.pdf [https://leon2k2k2k.github.io/erdos153.pdf]. Found with the help of GPT-5.5 + Rethlas; verified by hand.

---

### post-6483 — TFBloom (13:33 on 16 May 2026) [flags: none]
This would be correct, except that the bound I claimed in [152] [/152] is extremely (and obviously!) false. See my recent comment in that thread.

### post-4306 — Sayan_Dutta (16:13 on 15 Feb 2026) [flags: none]
Not sure if this is interesting enough to comment, but this conjecture is immediate in the “very sparse relative to its span” regime, and does not use the Sidon property at all. Let $A$ be any finite set of integers, $|A|=k$, and write $`A+A=\{s_1<\dots<s_t\}`$ with gaps $d_i=s_{i+1}-s_i$. Let $`D:=\mathop{\mathrm{Diam}}(A)=\max(A)-\min(A)`$. Then $s_t-s_1=2D$. We have
```math
\frac1t\sum_{i=1}^{t-1} d_i^2 \ge \frac{16D^2}{k^2(k+1)^2}
```
by Cauchy–Schwarz. In particular, if $D\gg k^2$ (e.g. for $A\subset[1,n]$ with $`\mathop{\mathrm{Diam}}(A)\asymp n`$ and $`k=o(\sqrt n)`$), then the mean square consecutive gap $\to\infty$.

## 5. Local Caches (`solved-conjectures`, `teorth` open PRs, OpenAI Math, JSP, LeftToSolve, Claims)
- **teorth_open_prs_issues**: 0 hits
- **tree_main.json** (11 hits):
  - results/erdos-153-sidon-gaps
  - results/erdos-153-sidon-gaps/EXPONENTIAL-PATTERNS.md
  - results/erdos-153-sidon-gaps/GAP-TAIL.md
  - results/erdos-153-sidon-gaps/README.md
  - results/erdos-153-sidon-gaps/TRANSFER.md
  - results/erdos-153-sidon-gaps/check_patterns.py
  - results/erdos-153-sidon-gaps/check_tail.py
  - results/erdos-153-sidon-gaps/check_transfer.py
  - results/erdos-153-sidon-gaps/pattern-review.md
  - results/erdos-153-sidon-gaps/tail-review.md
  - results/erdos-153-sidon-gaps/transfer-review.md
- **tree_research.json** (20 hits):
  - research/erdos-153-sidon-gaps
  - research/erdos-153-sidon-gaps/CORRELATION-BARRIER.md
  - research/erdos-153-sidon-gaps/CYCLIC-GAP-TEMPLATE.md
  - research/erdos-153-sidon-gaps/DELETION-BARRIER.md
  - research/erdos-153-sidon-gaps/EXPONENTIAL-PATTERNS.md
  - research/erdos-153-sidon-gaps/GAP-MOMENTS.md
  - research/erdos-153-sidon-gaps/GAP-TAIL.md
  - research/erdos-153-sidon-gaps/GENUINE-SUMSET-RELAXATION.md
  - research/erdos-153-sidon-gaps/LATTICE-PROFILES.md
  - research/erdos-153-sidon-gaps/LOGARITHMIC-UPPER.md
  - research/erdos-153-sidon-gaps/MODULAR-EXTENSIONS.md
  - research/erdos-153-sidon-gaps/PROFILES.md
  - research/erdos-153-sidon-gaps/README.md
  - research/erdos-153-sidon-gaps/RUZSA-CYCLIC-SIDON.md
  - research/erdos-153-sidon-gaps/RUZSA-INTEGER-INTERIOR.md
  - research/erdos-153-sidon-gaps/TRANSFER.md
  - research/erdos-153-sidon-gaps/TWO-ENDPOINT-BUDGET.md
  - research/erdos-153-sidon-gaps/WEAK-SIDON-LIFTS.md
  - research/erdos-153-sidon-gaps/WHOLE-SPAN-UPPER.md
  - research/erdos-153-sidon-gaps/check_lattice_identities.py
- **HISTORY_full.md** (1 hits):
  - L2005: The [record](docs/history-2026-12-12.md) covers Malen’s sphere question, both Yan–Peng conjectures, Chen’s supplement, [exponential functionals](docs/history-2026-12-12.md#exponential-functionals), [f
- **gh_issues_1000.json**: 0 hits
- **gh_prs_1000.json** (1 hits):
  - #1912 [MERGED] Give simultaneous Sidon sumset gap tails and two structural lower bounds (Erdős 153)
- **gh_issues_open.json**: 0 hits
- **gh_prs_open.json**: 0 hits
- **peer_swarm_files**: 0 hits
- **openai_math**: 0 hits
- **justin_sun_prize_prs**: 0 hits
- **lefttosolve_prs**: 0 hits
- **repo_state_erdos_inventory**: 0 hits

## 6. `google-deepmind/formal-conjectures`
- URL: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/153.lean
- Categories: ['@[category research open, question, AMS 5]']

## 7. External Venues (Ulam, Palomar, HexagonMath, DataCite, arXiv, OpenAlex)
```json
{
  "ulam_ai": {
    "url": "https://www.ulam.ai/research/erdos153.pdf",
    "http": 404
  },
  "openalex": [],
  "palomar": [
    {
      "id": "PALOMAR-2026-09-02-000006",
      "title": "Erdős Problem 625: chromatic versus cochromatic number of a random graph",
      "created": null,
      "abstract": "A Lean 4 formalization of the full-sequence quantitative theorem for G(n,1/2): with probability tending to one, the chromatic number minus the cochromatic number is at least ((log 2)^2/4) log(200/153) times n/(log n)^3. The formal statement uses the ",
      "url": ""
    }
  ],
  "arxiv": [],
  "hexagonmath": [],
  "datacite": [
    {
      "doi": "10.5281/zenodo.24733041",
      "created": "2026-12-01T22:58:23Z",
      "publisher": "Zenodo",
      "title": "Sidon sets, nearly complete subset sums, and progression-free reciprocal sums",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24733042",
      "created": "2026-12-01T22:58:22Z",
      "publisher": "Zenodo",
      "title": "Sidon sets, nearly complete subset sums, and progression-free reciprocal sums",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.25365174",
      "created": "2026-12-18T02:10:44Z",
      "publisher": "Zenodo",
      "title": "Three Consecutive Powerful Numbers: 406 Everywhere-Locally-Admissible Infinite-n Closures, Explicit Classification of 129 Family 2E Local Obstructions, Deterministic 10^24 Dual-Sie",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24902864",
      "created": "2026-12-06T19:13:06Z",
      "publisher": "Zenodo",
      "title": "Three Consecutive Powerful Numbers: 406 Everywhere-Locally-Admissible Infinite-n Closures, Explicit Classification of 129 Family 2E Local Obstructions, Deterministic 10^24 Dual-Sie",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.6084/m9.figshare.35306311",
      "created": "2026-12-12T18:36:26Z",
      "publisher": "figshare",
      "title": "Certified Analytic Bounds, Extremal Combinatorial Constructions, and Kernel-Checked Lean 4 Formalizations Across Open Mathematical Problems (Archive v1.8.0)",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.6084/m9.figshare.35306311.v1",
      "created": "2026-12-12T18:36:26Z",
      "publisher": "figshare",
      "title": "Certified Analytic Bounds, Extremal Combinatorial Constructions, and Kernel-Checked Lean 4 Formalizations Across Open Mathematical Problems (Archive v1.8.0)",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24713497",
      "created": "2026-12-01T10:08:34Z",
      "publisher": "Zenodo",
      "title": "Original Mathematical World Records, Open Conjecture Proofs, and Lean 4 Formalizations (Erdős #1011 & #301, Sorting Networks, OEIS, Ramsey/VdW, Fast Matrix Multiplication, Cubes in",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.25102078",
      "created": "2026-12-11T19:07:04Z",
      "publisher": "Zenodo",
      "title": "Original Mathematical World Records, Open Conjecture Proofs, and Lean 4 Formalizations (Erdős #1011 & #301, Sorting Networks, OEIS, Ramsey/VdW, Fast Matrix Multiplication, Cubes in",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24816686",
      "created": "2026-12-04T06:53:03Z",
      "publisher": "Zenodo",
      "title": "Unconditional Elliptic Classification of Four Infinite Families of Erdős Problem 677 via Thirteen Minimal Curves",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24816687",
      "created": "2026-12-04T06:53:01Z",
      "publisher": "Zenodo",
      "title": "Unconditional Elliptic Classification of Four Infinite Families of Erdős Problem 677 via Thirteen Minimal Curves",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24701351",
      "created": "2026-12-01T00:03:11Z",
      "publisher": "Zenodo",
      "title": "Erdos Problem \\#153: Lower Bounds for Sidon Sumset Gaps and an Exponential Tail for Modular Cuts",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24701350",
      "created": "2026-12-01T00:03:11Z",
      "publisher": "Zenodo",
      "title": "Erdos Problem \\#153: Lower Bounds for Sidon Sumset Gaps and an Exponential Tail for Modular Cuts",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24699815",
      "created": "2026-11-30T23:20:46Z",
      "publisher": "Zenodo",
      "title": "Erdos Problem \\#153: Logarithmic Sidon Sumset Gap Bounds Near Maximal Density and for Modular Cuts",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24699816",
      "created": "2026-11-30T23:20:45Z",
      "publisher": "Zenodo",
      "title": "Erdos Problem \\#153: Logarithmic Sidon Sumset Gap Bounds Near Maximal Density and for Modular Cuts",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24698482",
      "created": "2026-11-30T22:19:09Z",
      "publisher": "Zenodo",
      "title": "Erdos Problem \\#153 for Cyclic Cuts of Modular Sidon Sets:  An Expected 8 n - O(1) Bound on Mean Squared Sumset Gaps",
      "q": "\"Erdos\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.25120677",
      "created": "2026-12-12T10:26:38Z",
      "publisher": "Zenodo",
      "title": "Unconditional Elliptic and Cubic Thue Closures, Certified 10^24 Powerful-Pair Frontiers, and Strict abc-Quality Bounds for Erdős Problem 364",
      "q": "\"Erdős\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24994750",
      "created": "2026-12-09T05:47:56Z",
      "publisher": "Zenodo",
      "title": "Unconditional Elliptic and Cubic Thue Closures, Certified 10^24 Powerful-Pair Frontiers, and Strict abc-Quality Bounds for Erdős Problem 364",
      "q": "\"Erdős\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24954234",
      "created": "2026-12-07T21:24:26Z",
      "publisher": "Zenodo",
      "title": "Unconditional Elliptic and Cubic Thue Closures, Certified 10^24 Powerful-Pair Frontiers, and Strict abc-Quality Bounds for Erdős Problem 364",
      "q": "\"Erdős\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24904270",
      "created": "2026-12-06T19:44:23Z",
      "publisher": "Zenodo",
      "title": "2-adische Vollbeweise für T²(C) und T³(C), gekoppelte Hexagon-Kontraktion von Q⁽¹⁾ und unbedingte Kern-2-Elimination (W ≤ 5, P = 6, 4N³ < 9 S_Q S_2) für Erdős #422",
      "q": "\"Erdős\" \"153\""
    },
    {
      "doi": "10.5281/zenodo.24904269",
      "created": "2026-12-06T19:44:23Z",
      "publisher": "Zenodo",
      "title": "2-adische Vollbeweise für T²(C) und T³(C), gekoppelte Hexagon-Kontraktion von Q⁽¹⁾ und unbedingte Kern-2-Elimination (W ≤ 5, P = 6, 4N³ < 9 S_Q S_2) für Erdős #422",
      "q": "\"Erdős\" \"153\""
    }
  ]
}
```