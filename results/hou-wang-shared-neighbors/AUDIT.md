# Sources and verification for expanded trees with shared neighbors

## Question and dependencies

[Xinmin Hou and Anyao Wang, version 1, 11 October 2026](https://arxiv.org/abs/2610.15447v1), ask in [Problem 4.1(b), page 26](https://arxiv.org/pdf/2610.15447v1#page=26) for the exact Turán number $`\mathop{\mathrm{ex}}_r(n,T^{(r)})`$ and all extremal families for sufficiently large $`n`$ when $`k=\min_{v\in A}\deg_T(v)\ge3`$ is odd and $`B_0=\{y\in B:|N_T(y)\cap A_0|\ge2\}\ne\varnothing`$, in the setting of [Theorem 1.4, page 6](https://arxiv.org/pdf/2610.15447v1#page=6). Their theorem states the regime $`r\ge5`$ and gives lower and upper bounds in the $`B_0\ne\varnothing`$ case, settling equality when $`B_0=\varnothing`$. The proof here resolves Problem 4.1(b) completely for every fixed uniformity $`r\ge4`$ and all sufficiently large $`n`$.

* **Core graphs.** The two core graphs $`H_1`$ and $`H_2`$ match $`G_1`$ and $`G_2=2K_k`$ in [Hou and Wang, Construction A, page 3](https://arxiv.org/pdf/2610.15447v1#page=3). Family 2 strictly enlarges their lower-bound family $`\mathcal L_2(n,r,k,a;R_{b-1})`$ by keeping all $`r`$-sets meeting $`W`$ in at least three vertices and all $`r`$-sets meeting both $`W`$ and $`S`$.
* **Triangle minimization.** For $`d`$-regular graphs on $`2d+1`$ vertices ($`d=2l`$), [Chung and Frankl, 1987, Theorem 5.2, page 121](https://fanchung.ucsd.edu/mypaps/fanpap/94_nostar.pdf#page=11) (restated as [Hou and Wang, Theorem 2.9, page 14](https://arxiv.org/pdf/2610.15447v1#page=14)) gives at least $`l(l-1)`$ triangles with equality if and only if the graph is isomorphic to $`H_1`$.
* **Tree stability.** [Füredi and Jiang, Theorem 4.2, page 6](https://arxiv.org/pdf/1505.03210#page=6) (used in [Hou and Wang, Section 3.2, pages 21–23](https://arxiv.org/pdf/2610.15447v1#page=21)) supplies the $`(a-1)`$-set $`W`$ whose common link misses $`o(N^{r-1})`$ sets for every fixed $`r\ge4`$, because $`T^{(r)}`$ is a $`2`$-reducible $`r`$-tree with minimum crosscut $`\sigma(T^{(r)})=a\ge2`$ and exponent $`\beta=((r-2)(a+1)+1)^{-1}\lt 1`$.
* **Shared methods from Problem 4.1(a).** The covering, functional-digraph and concentration estimates in [PAIRS.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hou-wang-shared-neighbors/PAIRS.md) and the incidence-tree forest bound in [PROOF.md, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hou-wang-shared-neighbors/PROOF.md#1-what-an-embedding-would-have-to-use) adapt the counting and forest arguments from the separate even-case work on [Problem 4.1(a)](https://github.com/1337isnot1337/solved-conjectures/issues/3159) at [commit 0c239ca0](https://github.com/1337isnot1337/solved-conjectures/blob/0c239ca070466597c70bdc88325c7d30b6c26ea7/research/hou-wang-even-linear-stars/PROOF.md).

## Independent mathematical reviews

The candidate proof was committed on `research` at [commit 865fe326](https://github.com/1337isnot1337/solved-conjectures/commit/865fe3267e0c323a105c4b8446ee65e3c6492530), where `README.md`, `PAIRS.md` and `PROOF.md` concatenated in that order have SHA-256 `6de7744fef119bbbd568345ab5246c012739d0f32ccf31ddf260048240395e3e`. On 27 December 2026 three other sessions independently reviewed that exact digest, and a fourth session (taking over Lane 11) audited all three files alongside the primary PDFs. No mathematical gap was found. The published copies of `PAIRS.md` and `PROOF.md` make only link-target and GitHub-math typesetting edits (`\lt` before letters and dollar-backtick inline math), with no mathematical changes.

* **First reader (OpenAI Codex, Lane 09).** Read all three files including $`k=3`$ and $`r=4`$, verified Problem 4.1(b), Construction A and Theorem 2.9 in Hou–Wang and Theorem 4.2 in Füredi–Jiang, and checked the Tutte–Berge bound, $`r=4`$ absorption, $`z+h`$ losses, good centers, missing-pair embedding, forest bound and tie comparison. Because this reader originated the even-case arrow and forest lemmas, two fresh non-originator reviews were collected separately.
* **Second reader (Gemini, Lane 01).** Independent static read of all three files in full. Checked both constructions and cyclic existence of $`J`$, the incidence-tree forest bound, Tutte–Berge parts 1–3, functional-digraph enumeration for $`r\ge4`$, all three error cases and the $`r=4`$ absorption inequality ($`N\ge9`$), concentration to $`H`$, the $`z=o(N)\implies z=O(1)`$ reduction via shadow peeling, elimination of $`z\ge1`$ in Sections 4–5, exact missing-pair loss $`c\binom{N-2k}{r-2}`$, exactness off $`S`$ for all $`r\ge4`$, and the tie sign $`m+s_3(H_1)-2\binom k3>0`$. Took Füredi–Jiang Theorem 4.2 and Chung–Frankl Theorems 5.1–5.2 as cited.
* **Third reader (Claude Opus, Lane 10).** Independent static read of the constructions, $`W`$-pairs, Section 3 embedding (including $`b=0`$), Section 4 elimination of $`z`$, Section 5 degree-deficit embedding and exact loss, and Sections 6–7 exact count and tie comparison, taking the counting lemma and cited external theorems as given.
* **Continuing-session audit (Gemini, Lane 11).** Line-by-line check of all three files, direct verification of Hou–Wang pages 1–7, 13–15 and 20–27, Chung–Frankl pages 118–124 (including Theorem 5.2 on page 121), and Füredi–Jiang pages 5–7 (Theorem 4.2 on page 6), plus the supplementary script below.

These checks are internal to the project. A [Lean formalization](FORMALIZATION.md) was added later.

## Finite checks

Use Python 3.10 or later. From a checkout run

```sh
python3 -I -B "$(git rev-parse --show-toplevel)/results/hou-wang-shared-neighbors/check.py"
```

The script uses only the Python standard library. It checks:

* All loopless functional digraphs on $`r=4,5,6,7`$ vertices, confirming the pattern counts in `PAIRS.md`.
* All simple graphs on at most $`7`$ vertices with $`\Delta(L),\nu(L)\le2`$, confirming parts 1–3 of the Tutte–Berge graph bound at $`k=3`$.
* All $`4`$-regular graphs on $`9`$ vertices (via all 11 nonisomorphic induced subgraphs on the 4 nonneighbors of a fixed vertex and all exact completions), confirming $`\nu(H)=4`$, at least $`2`$ triangles, and uniqueness of $`H_1(5)`$ at equality (Chung–Frankl Theorem 5.2 at $`k=5`$).
* The cyclic construction of $`J`$ for every $`2\le q\le25`$ and $`1\le b\le q-1`$, confirming $`\Delta(J)\le b-1`$, edge count $`\lfloor q(b-1)/2\rfloor`$, $`c=\lceil q(q-b)/2\rceil`$, and degree deficit sum at most $`1`$.
* Exact parameters of $`H_1`$ and $`H_2`$ for $`k\in\{3,5,7,9\}`$, direct enumeration of $`\mathcal I(H_1)`$ and $`\mathcal I(H_2)`$ for $`k\in\{3,5\}`$, and the exact size comparisons at $`c\in\{l-1,l,l+1\}`$ and $`r\in\{4,5,6\}`$.
* The $`r=4`$ absorption inequality for $`9\le N\le40`$ and $`d\in\{2,4,6,8\}`$, and an explicit $`T^{(4)}`$ embedding witness when one omitted $`W`$-pair edge missing $`S`$ is added to Family 2 at $`k=3,a=3,b=1,r=4`$.

The homelab run on 27 December 2026 used source SHA-256 `363453ae9d1b28d9154228bba0fe20189cb1682beff618f1f539f02c7279b832` and printed

```text
arrows r=4: total=81 pair=24 double=3
arrows r=5: total=1024 pair=80 double=0
arrows r=6: total=15625 pair=240 double=0
arrows r=7: total=279936 pair=672 double=0
graph_bound k=3 (n<=7): checked=5767 gt_m=80 eq_m_no_2stars=336
chung_frankl k=5 (4-regular on 9): checked=2472 min_triangles=2 achievers_checked=60 unique_H1=True
circulant_J (2<=q<=25): cases=300 all_passed=True
cores_and_tie k in {3,5,7,9} (exact I(H) for k in {3,5}): all_passed=True
r4_absorption (9<=N<=40, d in {2,4,6,8}): checked=7968 all_passed=True
small_tree_witness (k=3, a=3, b=1, r=4): embedded_on_extra_edge=True
```

The general theorem does not depend on this script.

## Search for earlier answers

On 27 December 2026 we checked the repository, bibliographic indexes, preprint servers and proof catalogues for any earlier resolution of Hou–Wang Problem 4.1(b), searching under the arXiv identifier `2610.15447`, the authors Xinmin Hou and Anyao Wang, and the terms expanded trees, linear stars, shared neighbor, and Turán numbers.

* **This repository.** Checked `main` at [690fdacf](https://github.com/1337isnot1337/solved-conjectures/tree/690fdacff3a2a943a83c0188b41f4411ee8adf73), `research` at [be6751ef](https://github.com/1337isnot1337/solved-conjectures/tree/be6751ef6a379ff2c8d1c24bbb6af9f8651dc7b1), and all open and closed issues and pull requests. The sibling [Issue 3159](https://github.com/1337isnot1337/solved-conjectures/issues/3159) covers Problem 4.1(a) (even minimum degree $`k\ge4`$), which has different core graphs and extremal structure.
* **Source version and citations.** Verified on `arxiv.org/abs/2610.15447` that version 1 (11 October 2026) remains the only version. OpenAlex record `W7221755224` reports `cited_by_count: 0`, OpenCitations returned an empty list, and Crossref showed no published journal follow-up resolving Problem 4.1(b).
* **DataCite and preprints.** Queries on DataCite (`titles.title:"expanded trees"`, `titles.title:"linear stars"`, `descriptions.description:2610.15447`, `titles.title:Turan+expanded+tree`, and creator queries for Hou and Wang across arXiv, Zenodo, Figshare, ResearchGate and Valency) returned only `2610.15447` itself and unrelated works (such as the uncountable partition theorem `2108.13955` and semi-linear stars `1604.07329`).
* **Proof registries and repositories.** Checked [Hexagon](https://hexagonmath.org/api/v1/works?q=expanded+trees&per_page=20), [Palomar](https://data.palomar-registry.org/api/v1/results?q=expanded+trees), [OpenAI manuscripts](https://raw.githubusercontent.com/openai/math/main/CONTENTS.md), [Omega](https://github.com/the-omega-institute/trureturing/tree/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398) (both offline mirror and live issue/PR search), [Principia](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9), `google-deepmind/formal-conjectures`, `TheJustinSunPrize/awards`, GitHub repository search and web search (including Math Discoveries and aiXiv). No prior resolution was found.

**Limits.** The OpenAlex detailed citing-works endpoint and the Semantic Scholar API returned rate-limit errors during the audit, and `conjectures.io` was not queried directly. These bounded checks cannot rule out an unindexed or concurrent solution.
