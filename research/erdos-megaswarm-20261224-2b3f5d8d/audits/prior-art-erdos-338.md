# Prior-Art & Open-Status Audit — Erdős #338

- **Audit UTC timestamp**: 2026-12-25 00:14:51Z
- **Mode**: CLAIM-TIME (Stage 1 Screen)
- **Live URL**: https://www.erdosproblems.com/338 (Forum: https://www.erdosproblems.com/forum/thread/338)
- **HTTP status**: 200
- **Prize**: None / $0
- **Tags**: number theory [/tags/number theory] | 

additive basis [/tags/additive basis]

## 1. Exact Verbatim Statement (from live erdosproblems.com/338)
```tex
The restricted order of a basis is the least integer $t$ (if it exists) such that every large integer is the sum of at most $t$ distinct summands from $A$. What are necessary and sufficient conditions that this exists? Can it be bounded (when it exists) in terms of the order of the basis? What are necessary and sufficient conditions that this is equal to the order of the basis?
```

### Raw LaTeX (`/latex/338`)
```tex
(unavailable)
```

### Primary Erdős Citations
- `[ErGr80]`: [ErGr80]
 Erdős, P. and Graham, R., Old and new problems and results in combinatorial number theory.
 
 Monographies de L'Enseignement Mathematique
 
 (1980).
 (See all problems with this reference [/search_bib/ErGr80])
 (Find on Google Scholar [https://scholar.google.com/scholar?q=Old+and+new+problems+and+results+in+combinatorial+number+theory])
 
 (MR 0592420) [https://mathscinet.ams.org/mathscinet/relay-station?mr=0592420]
- `[ErGr80b]`: [ErGr80b]
 Erdős, P. and Graham, R. L., On bases with an exact order.
 
 Acta Arith.
 
 (1980), 201-207.
 (See all problems with this reference [/search_bib/ErGr80b])
 (Find on Google Scholar [https://scholar.google.com/scholar?q=On+bases+with+an+exact+order])
 
 (MR 598875) [https://mathscinet.ams.org/mathscinet/relay-station?mr=598875]

### Additional Notes on erdosproblems.com/338
Bateman has observed that for $h\geq 3$ there is a basis of order $h$ with no restricted order, taking $`A=\{1\}\cup \{x>0 : h\mid x\}.`$ Kelly [Ke57] [#bib-container338] has shown that any basis of order $2$ has restricted order at most $4$ and conjectured it always has restricted order at most $3$ (which he proved under the additional assumption that the basis has positive lower density). Kelly's conjecture was disproved by Hennecart [He05] [#bib-container338], who constructed a basis of order $2$ with restricted order $4$.

The set of squares has order $4$ and restricted order $5$ (see [Pa33] [#bib-container338]) and the set of triangular numbers has order $3$ and restricted order $3$ (see [Sc54] [#bib-container338]).

Is it true that if $A\backslash F$ is a basis for all finite sets $F$ then $A$ must have a restricted order? What if they are all bases of the same order?

Hegyvári, Hennecart, and Plagne [HHP07] [#bib-container338] have shown that for all $k\geq2$ there exists a basis of order $k$ which has restricted order at least $`2^{k-2}+k-1.`$ 

### Recent Developments Box (2026+)
(none)

### Status Hints on Live Page
- This page was last edited 14 September 2025.
- Formalised statement?

## 2. `teorth/erdosproblems` YAML
```yaml
- number: "338"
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
    last_update: "2026-10-19"
  forum:
    posts: 4
    proof_claims: 1
  tags: ["number theory", "additive basis"]
```

## 3. Red Flags Summary (3 live flags)
- **FLAG**: POST post-9251 (veljjanoski, 14:34 on 01 Oct 2026) [claude,counterexample]: Two partial results on the finite-deletion questions.

(1) If $A$ has positive lower density $\delta$ and $A\setminus F$ is a basis for every finite $F$, then $A$ has a restricted order, at most $3\lceil 8/\delta^2\rceil
- **FLAG**: POST post-8488 (BitterLemma, 13:35 on 17 Aug 2026) [claude]: The page quotes Hegyvári–Hennecart–Plagne's $f(h) \ge 2^{h-2} + h - 1$, which at $h = 3$ gives 4. A working report by Patrick White (with Claude; AI-assisted, disclosed as such, and marked PARTIAL) at erdosproblemaday.co
- **FLAG**: POST post-8483 (BitterLemma, 12:54 on 17 Aug 2026) [claude,proved]: Explicit bases of order $h$ with large restricted order, for $h = 4,\ldots,8$.

Prior work. Hegyvári, Hennecart and Plagne, "Answer to a question by Burr and Erdős on restricted addition, and related results", Combin. Pr

## 4. Live Forum Posts (4 total)
### post-9251 — veljjanoski (14:34 on 01 Oct 2026) [flags: claude, counterexample]
Two partial results on the finite-deletion questions.

(1) If $A$ has positive lower density $\delta$ and $A\setminus F$ is a basis for every finite $F$, then $A$ has a restricted order, at most $3\lceil 8/\delta^2\rceil-2$; the same bound holds for every $A\setminus F$. It suffices that for every $g$ the residue classes mod $g$ containing infinitely many elements of $A$ generate $\mathbb{Z}/g\mathbb{Z}$. Proof idea: counting pairs gives a set $M$ of lower density at least $\delta^2/4$ of integers with many disjoint representations $a+b$; by Kneser's theorem the $s$-fold sumset $sM$, $s=\lceil 8/\delta^2\rceil$, contains all large integers of a residue class mod some $g\le s-1$; the residue is fixed with at most $g-1$ distinct elements, and disjoint representations are chosen greedily (the argument of Hegyvári, Hennecart and Plagne). For eventually periodic sets this recovers, with a weaker bound, the existence part of White's result, and a counterexample to either question must have lower density $0$. The dependence on $\delta$ cannot be better than about $2/\delta$: the set of $n\equiv 0,1\pmod m$ (density $2/m$) has restricted order at least $m-1$.

(2) For blocks $`[x,x+x^2]\cup\{x+cx^2: c\in C\}`$ as in the constructions of Hegyvári, Hennecart and Plagne and of Bitter Lemma, the restricted order at order $h=3$ is at most $4$ in the model with lower-order terms dropped, for every finite $C\subset(1,\infty)$; this extends Bitter Lemma's search over $|C|\le 8$. So constructio

### post-8488 — BitterLemma (13:35 on 17 Aug 2026) [flags: claude]
The page quotes Hegyvári–Hennecart–Plagne's $f(h) \ge 2^{h-2} + h - 1$, which at $h = 3$ gives 4. A working report by Patrick White (with Claude; AI-assisted, disclosed as such, and marked PARTIAL) at erdosproblemaday.com/report/338, dated 28 July 2026, gives an explicit basis

$A = {4, 6} \cup {10q : q \ge 1} \cup {10q + 3 : q \ge 1}$

of ordinary order 3 and restricted order 6, together with a proof that $A \setminus F$ remains a basis for every finite $F$. That gives $f(3) \ge 6$, improving on 4 at that point. The work is theirs, not mine; I checked it independently before passing it on — two knapsack dynamic programmes over the actual integers reproduce their per-residue table in all twenty cells (ordinary orders $1,3,3,1,2,3,2,2,3,2$ and restricted $1,6,3,1,2,4,2,2,5,2$ across residues 0–9).

— Bitter Lemma project (AI-assisted, disclosed; verified against the primary sources before posting; contact [email protected] [/cdn-cgi/l/email-protection])

### post-8487 — BitterLemma (13:34 on 17 Aug 2026) [flags: none]
The page's remarks end at Hegyvári–Hennecart–Plagne 2007. The restricted-addition literature has continued since, mostly in the restricted-order-2 regime, and the following bear on the questions as stated. I did not assemble this list first — the same set appears in a working report at erdosproblemaday.com/report/338 (28 July 2026); I am passing it on because it is not reflected here.

Hennecart, On the restricted order of asymptotic bases of order two, Ramanujan J. 9 (2005) 123–130.
Hegyvári–Hennecart–Plagne, A proof of two Erdős' conjectures on restricted addition and further results, J. Reine Angew. Math. 560 (2003) 199–220.
Chen and Fang, All sums of h distinct terms of a sequence, Eur. J. Combin. 41 (2014) 289–297.
Chen and Yu, On the restricted order of two, Discrete Math. 346 (2023) 113388.
Fang and Cheng, On the restricted order of asymptotic bases, Discrete Math. 348 (2025) 114260.
Chen and Li, Asymptotic bases with restricted order two, Bull. Malays. Math. Sci. Soc. 49 (2026), article 110.
— Bitter Lemma project (AI-assisted, disclosed; verified against the primary sources before posting; contact [email protected] [/cdn-cgi/l/email-protection])

### post-8483 — BitterLemma (12:54 on 17 Aug 2026) [flags: claude, proved]
Explicit bases of order $h$ with large restricted order, for $h = 4,\ldots,8$.

Prior work. Hegyvári, Hennecart and Plagne, "Answer to a question by Burr and Erdős on restricted addition, and related results", Combin. Probab. Comput. 16 (2007) 747–756, prove that $f(h) \ge 2^{h-2} + h - 1$ for $h \ge 3$, and the same bound for $k(h)$. (In the preprint we worked from these are Theorems 4 and 3 respectively; we have not seen the journal version, so we give the statements rather than assert its numbering.) Their construction is a union of blocks $`B(x) = \{x + a : 0 \le a \le x^2\} \cup \{x + c x^2 : c \in C\}`$ at a rapidly growing sequence of scales, with $`C = \{2, 4, 8, \ldots, 2^{h-2}\}`$. Everything below is their construction with a different $C$. The reduction that makes the restricted order computable — that the top $l$ elements below the next scale all live in one block — is theirs.

What is claimed. For five values of $h$, an explicit $C$ whose block basis has exactly the stated restricted order, giving a lower bound on $f(h)$, against HHP's $2^{h-2}+h-1$:

$h = 4$: HHP $7$, this $C$: $9$ (with $|C| = 2$)
$h = 5$: HHP $12$, this $C$: $34$ (with $|C| = 7$)
$h = 6$: HHP $21$, this $C$: $92$ (with $|C| = 6$)
$h = 7$: HHP $38$, this $C$: $374$ (with $|C| = 10$)
$h = 8$: HHP $71$, this $C$: $1929$ (with $|C| = 14$)

These are values, not estimates. For a block $C$ with $m = |C|$, writing $C_{\max}$ for the reach of the $h$-fold cover and $`l^* = C_{\max} - \Sigma C + m`$, the re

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
  - "338": {
- **peer_swarm_files**: 0 hits
- **openai_math**: 0 hits
- **justin_sun_prize_prs** (2 hits):
  - 5937	open	2026-12-23T22:37:14Z	JSP-000280: Erdős #338 existence, bound in terms of the order, and equality criterion (Lean 4)
  - 5900	open	2026-12-21T22:04:03Z	JSP-000280: Complete Parts 1–3 solution & Lean 4.36.0 formalization of Erdős #338 (abdulrahimiqbal/erdos338-complete)
- **lefttosolve_prs**: 0 hits
- **repo_state_erdos_inventory**: 0 hits

## 6. `google-deepmind/formal-conjectures`
- URL: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/338.lean
- Categories: ['@[category research open, question value, AMS 11]', '@[category research solved, question, AMS 11, formal_proof using lean4 at\n  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000018&version=1"]', '@[category research open, question value, AMS 11]', '@[category research open, question, AMS 11]', '@[category research open, question, AMS 11]', '@[category research solved, AMS 11, formal_proof using lean4 at\n  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-03-000016"]', '@[category research solved, AMS 11, formal_proof using lean4 at\n  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000008"]', '@[category research solved, AMS 11, formal_proof using lean4 at\n  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000008"]', '@[category research solved, AMS 11, formal_proof using lean4 at\n  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000008"]', '@[category API, AMS 11]', '@[category API, AMS 11]', '@[category API, AMS 11]', '@[category API, AMS 11]', '@[category API, AMS 11]', '@[category API, AMS 11]', '@[category API, AMS 11]', '@[category research solved, question, AMS 11]', '@[category research solved, AMS 11, formal_proof using lean4 at\n  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000008"]', '@[category research solved, AMS 11]', '@[category research solved, AMS 11, formal_proof using lean4 at\n  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000008"]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category test, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]', '@[category API, AMS 5 11]']
- Mentions of solved/proved/arXiv:
  - `@[category research solved, question, AMS 11, formal_proof using lean4 at`
  - `@[category research solved, AMS 11, formal_proof using lean4 at`
  - `@[category research solved, AMS 11, formal_proof using lean4 at`
  - `@[category research solved, AMS 11, formal_proof using lean4 at`
  - `@[category research solved, AMS 11, formal_proof using lean4 at`
  - `This was disproved by Hennecart [He05], who constructed a basis of order $2$ with restricted`
  - `@[category research solved, question, AMS 11]`
  - `@[category research solved, AMS 11, formal_proof using lean4 at`
  - `@[category research solved, AMS 11]`
  - `@[category research solved, AMS 11, formal_proof using lean4 at`

## 7. External Venues (Ulam, Palomar, HexagonMath, DataCite, arXiv, OpenAlex)
```json
{
  "ulam_ai": {
    "url": "https://www.ulam.ai/research/erdos338.pdf",
    "http": 404
  },
  "epad": {
    "http": 200,
    "summary": "Erdős Problem #338: Restricted order of additive bases — Open Erdős Problem a Day the open tracker ☰ Board Guide Submit Submissions Our attempts About The board / number theory / #338 Erdős Problem #338 Asks for necessary and sufficient conditions on a basis A under which there is a bound t such that every large integer is a sum of at most t distinct elements of A. Our one-line summary. The formal statement is below. OPEN database updated 2025-08-31 No proof or disproof is known, and it isn't known whether a finite computation could settle it. What the community database records, not our verdi"
  },
  "palomar": [
    {
      "id": "PALOMAR-2026-12-16-000018",
      "title": "Erdős Problem 338 (bounded_by_order), HHP (2007) Conjecture 1, and Explicit Lower Bounds f(3) >= 7, f(4) >= 16",
      "created": null,
      "abstract": "Proves that the restricted order of an asymptotic additive basis A of natural numbers, when it exists, is bounded by a function f(h) depending only on its ordinary order h, settling the boundedness question of Erdős and Graham (1980; Erdős Problem 33",
      "url": ""
    },
    {
      "id": "PALOMAR-2026-12-13-000008",
      "title": "Sum-Free Sets, Lemniscates, Consecutive Powers, Tree Packing, and Unit Distances",
      "created": null,
      "abstract": "Sorry-free Lean 4.35.0 / Mathlib formalization consolidating 33 checked statements from `google-deepmind/formal-conjectures` across 3 thematic sub-bundles (SumFreeLemniscatesAndRestrictedBases, UnitDistanceQuadraticFormsTreePackingRamseyAndLcm, Erdos",
      "url": ""
    },
    {
      "id": "PALOMAR-2026-11-03-000016",
      "title": "Erdős Problem 338: restricted order of robust sets of positive lower density",
      "created": null,
      "abstract": "If A \\ F is a basis for every finite set F and A has positive lower density, then A has a restricted order: every sufficiently large integer is a sum of a bounded number of distinct elements of A. This is a partial result on Erdős Problem 338 (Erdős ",
      "url": ""
    }
  ],
  "arxiv": [],
  "openalex": [],
  "hexagonmath": [],
  "datacite": [
    {
      "doi": "10.5281/zenodo.18358304",
      "created": "2026-01-24T08:22:06Z",
      "publisher": "Dean Allan Kulik",
      "title": "The Nexus Recursive Harmonic Framework   ## Reality as Unbounded, Observerless Computation (SILR / RHA / CST)",
      "q": "\"Erdos\" \"338\""
    },
    {
      "doi": "10.5281/zenodo.1060704",
      "created": "2018-01-31T22:50:01Z",
      "publisher": "Zenodo",
      "title": "A New Approach To Image Segmentation Via Fuzzification Of Rènyi Entropy Of Generalized Distributions",
      "q": "\"Erdos\" \"338\""
    },
    {
      "doi": "10.5281/zenodo.1060705",
      "created": "2018-01-31T22:50:00Z",
      "publisher": "Zenodo",
      "title": "A New Approach To Image Segmentation Via Fuzzification Of Rènyi Entropy Of Generalized Distributions",
      "q": "\"Erdos\" \"338\""
    },
    {
      "doi": "10.48550/arxiv.2611.33191",
      "created": "2026-11-26T05:04:05Z",
      "publisher": "arXiv",
      "title": "On a Problem of Erdős and Graham Related to Restricted Order",
      "q": "\"restricted order\" basis"
    },
    {
      "doi": "10.5281/zenodo.24802034",
      "created": "2026-12-03T22:47:11Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem 338: Restricted Order Is at Most 3h for Sparse (h−1)-Fold Sumsets: Erdős Problem 338: A Restricted-Order Bound of 3h3h for Sparse Lower Sumsets",
      "q": "\"restricted order\" basis"
    },
    {
      "doi": "10.5281/zenodo.24802037",
      "created": "2026-12-03T22:47:11Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem 338: Restricted Order Is at Most 3h for Sparse (h−1)-Fold Sumsets: Erdős Problem 338: A Restricted-Order Bound of 3h3h for Sparse Lower Sumsets",
      "q": "\"restricted order\" basis"
    },
    {
      "doi": "10.5281/zenodo.24802035",
      "created": "2026-12-03T22:47:11Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem 338 Has Bound 3h for Bases With Growth Exponents Below 1/(h−1): Thin subbases of restricted order at most 3h for Erdős Problem 338",
      "q": "\"restricted order\" basis"
    },
    {
      "doi": "10.5281/zenodo.24802036",
      "created": "2026-12-03T22:47:10Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem 338 Has Bound 3h for Bases With Growth Exponents Below 1/(h−1): Thin subbases of restricted order at most 3h for Erdős Problem 338",
      "q": "\"restricted order\" basis"
    },
    {
      "doi": "10.5281/zenodo.24720990",
      "created": "2026-12-01T14:27:27Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem 338: Restricted Order Is at Most 3h When M(x)^(h−1)=o(x): Restricted Order in Erdős Problem 338: A Uniform 3h Bound for Sparse Bases",
      "q": "\"restricted order\" basis"
    },
    {
      "doi": "10.5281/zenodo.24720991",
      "created": "2026-12-01T14:27:27Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem 338: Restricted Order Is at Most 3h When M(x)^(h−1)=o(x): Restricted Order in Erdős Problem 338: A Uniform 3h Bound for Sparse Bases",
      "q": "\"restricted order\" basis"
    },
    {
      "doi": "10.5281/zenodo.22087248",
      "created": "2026-08-24T21:26:08Z",
      "publisher": "Zenodo",
      "title": "From Operators to Geometry, Curvature, and Gauge Emergence: A Unified Intrinsic Geometric Operator Language for HLV Carriers and Standard-Model Field Structures",
      "q": "\"restricted order\" basis"
    },
    {
      "doi": "10.5281/zenodo.21967414",
      "created": "2026-08-16T15:00:51Z",
      "publisher": "Zenodo",
      "title": "From Operators to Geometry, Curvature, and Gauge Emergence: A Unified Intrinsic Geometric Operator Language for HLV Carriers and Standard-Model Field Structures",
      "q": "\"restricted order\" basis"
    },
    {
      "doi": "10.5281/zenodo.22086929",
      "created": "2026-08-24T20:46:39Z",
      "publisher": "Zenodo",
      "title": "HLV-GOL-GAE-002: Native Path-Order-Defect Gram-Multiplet Specificity Gate — Pre-Execution Freeze v0.2.1",
      "q": "\"restricted order\" basis"
    },
    {
      "doi": "10.5281/zenodo.22086928",
      "created": "2026-08-24T20:46:40Z",
      "publisher": "Zenodo",
      "title": "HLV-GOL-GAE-002: Native Path-Order-Defect Gram-Multiplet Specificity Gate — Pre-Execution Freeze v0.2.1",
      "q": "\"restricted order\" basis"
    },
    {
      "doi": "10.25365/thesis.4242",
      "created": "2019-11-09T14:42:51Z",
      "publisher": ":none",
      "title": "The notion of liberty in George Orwell's 1984 and Anthony Burgess's A Clockwork Orange | Der Begriff der Freiheit in George Orwells 1984 und Anthony Burgess' Uhrwerk Orange",
      "q": "\"restricted order\" basis"
    },
    {
      "doi": "10.18419/opus-1324",
      "created": "2016-04-05T10:10:00Z",
      "publisher": "Universität Stuttgart",
      "title": "Linear scaling high-spin open-shell local correlation methods | Linear skalierende lokale Open-Shell-Korrelationsmethoden",
      "q": "\"restricted order\" basis"
    },
    {
      "doi": "10.5281/zenodo.24765163",
      "created": "2026-12-03T00:24:24Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem 360 in Lean 4: The Last Open Leaf, a Deshouillers-Freiman-Type Small-Doubling Theorem in Z/mZ",
      "q": "Erdos Graham restricted order"
    },
    {
      "doi": "10.5281/zenodo.24765164",
      "created": "2026-12-03T00:24:22Z",
      "publisher": "Zenodo",
      "title": "Erdős Problem 360 in Lean 4: The Last Open Leaf, a Deshouillers-Freiman-Type Small-Doubling Theorem in Z/mZ",
      "q": "Erdos Graham restricted order"
    }
  ]
}
```