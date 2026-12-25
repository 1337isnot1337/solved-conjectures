# Bounded Prior-Resolution & Openness Audit — Erdős Problem #1082

- **Audit timestamp:** 2026-12-25 00:04:33 UTC
- **Mode:** `full`
- **Automated risk flags:** `SOLVED_CONJECTURES_OVERLAP`, `SWARM_CLAIMED`, `YAML_STATUS_FALSIFIABLE`, `FORUM_RESOLUTION_SIGNALS`, `FORMAL_CONJECTURES_HAS_SOLVED_DECL`, `HEXAGON_HITS(12)`, `PALOMAR_HITS(25)`, `DATACITE_HITS(40)`
- **Primary page:** https://www.erdosproblems.com/1082
- **Forum thread:** https://www.erdosproblems.com/forum/thread/1082 (comments: 22)
- **Proof claims:** https://www.erdosproblems.com/forum/thread/1082/proof-claims (claims: 0)
- **problems.yaml status:** `falsifiable` (updated `2025-10-17`), prize `no`, tags `['geometry', 'distances']`

## Exact Problem Statement & Primary References

- **References:** #1082 : [Er75f,p.101] [Er87b] [Er97e]
- **Statement:** Let $A\subset \mathbb{R}^2$ be a set of $n$ points with no three on a line. Does $A$ determine at least $\lfloor n/2\rfloor$ distinct distances? In fact, must there exist a single point from which there are at least $\lfloor n/2\rfloor$ distinct distances?
- **Remarks:** A conjecture of Szemerédi, who proved this with $n/2$ replaced by $n/3$. More generally, Szemerédi gave a simple proof that if there are no $k$ points on a line then some point determines $\gg n/k$ distinct distances (a weak inverse result to the distinct distance problem [89] ). This is a stronger form of [93] . The second question is a stronger form of [982] . Szemerédi's proof is unpublished, but given in [Er75f] . In [Er75f] Erdős asks whether, given $n$ points in $\mathbb{R}^3$ with no three on a line, do they determine $\gg n$ distances? Altman proved the answer is yes if the points form the vertices of a convex polyhedron (see [660] for a stronger form of this), and Szemerédi proved the answer is yes if there are no four points on a plane. The second stronger question has a negative answer: there is a construction of $8$ points such that each point has exactly three distinct distances to the others. This first appeared in the literature in a paper of Erdős and Fishburn [ErFi97b] , where they credit the construction to Harborth. This configuration is studied in detail by Fishburn [Fi02] . (This construction was later found by DeepMind. An earlier construction was also given by Xichuan in the comments, who gave a set of $42$ points in $\mathbb{R}^2$, with no three on a line, such that each point determines only $20$ distinct distances.)
- **Expositions:** 0 · **Last edited:** 11 April 2026 · **OEIS:** none

## Repository, Swarm & Peer Collision Checks

- **`exclusions.json`:** `None`
- **`claims/claims.json`:** `{'claimed_at': '2026-12-25T00:03:41Z', 'history': [{'status': 'active', 'ts': '2026-12-25T00:03:41Z', 'worker': 'solver-11'}], 'owner': 'solver-11', 'problem': 1082, 'status': 'active', 'updated_at': '2026-12-25T00:03:41Z'}`
- **Peer session `agy.d16ab83a0a266c13` (`/srv/backup-usb2/work/neon-erdos-2412`, read-only):** 0 hit(s): `[]`
- **`1337isnot1337/solved-conjectures`:** main dirs=[], research dirs=[], issues=23, pulls=12
  - Issue #2871 (closed): Add a Lean proof of the Builder–Blocker general position complexity goal (None)
  - Issue #2666 (closed): Lean: mobile general position reduction correctness (partial) (None)
  - Issue #1248 (closed): Verify Erdős’s one-third pinned-distance conjecture in general position (None)
  - Issue #1199 (open): Erdős’s distinct distances conjecture for convex polyhedra (None)
  - Issue #1162 (closed): Erdős–Pach’s centred-circle distinct distances problem (None)
  - Issue #924 (closed): Mobile general position complexity (None)
  - Issue #923 (closed): Mobile general position complexity (None)
  - Issue #921 (closed): Permutation digraph general position conjecture (None)
  - PR #2871 (closed): Add a Lean proof of the Builder–Blocker general position complexity goal (None)
  - PR #2666 (closed): Lean: mobile general position reduction correctness (partial) (None)
  - PR #1248 (closed): Verify Erdős’s one-third pinned-distance conjecture in general position (None)
  - PR #924 (closed): Mobile general position complexity (None)
  - PR #921 (closed): Permutation digraph general position conjecture (None)
  - PR #919 (closed): General position number of oriented trees (None)
  - PR #917 (closed): Builder–Blocker general position complexity conjecture (None)
  - PR #912 (closed): Prove Erdős’s pinned-distance conjecture in general position (None)

## Live Forum Comments & Proof Claims

- **[COMMENT]** (sallerk — 03:47 on 31 Aug 2026 👍 1 📝 0 🤖 0): The first question holds for all $n \le 15$. The thread so far concerns the second question (must some single point see $\lfloor n/2 \rfloor$ distinct distances?), which Harborth's $H_8$ refutes; BorisAlexeev notes in this thread that the main conjecture is still open. Worth saying that $H_8$ satisfies the first question, determining $4 = \lfloor 8/2 \rfloor$ distances in total even though no point sees more than $3$. Write $g(k)$ for the largest
- **[COMMENT]** (Sharvil Kesarwani — 17:28 on 25 Feb 2026 👍 6 📝 2 🤖 0): I have found a construction disproving the stronger conjecture in literature here from 2002: https://www.sciencedirect.com/science/article/pii/S0012365X01001340 The construction provided here is identical to the one used by DeepMind, so I wouldn't consider this an original solve by the agent. I was suspect of the originality of the quite simple construction DeepMind had provided, and I also had a gut feeling I had seen this exact construction bef
- **[COMMENT]** (SwaratChaudhuri — 17:58 on 25 Feb 2026 👍 1 📝 0 🤖 0): On behalf of the DeepMind team, thank you for pointing this out!
- **[COMMENT]** (qrdl — 05:29 on 01 Mar 2026 👍 0 📝 0 🤖 0): Thanks for the acknowledgement, SwaratChaudhuri.  Would it be possible to check to see if the article was in the training set?  Solving the attribution problem is quite critical.  As you can see, a lot of deep expert effort is expended on manually solving it for AI agents which significantly reduces the value proposition.  Ofc, if the attribution problem is mostly solved, the utility would be very potent - even if the solutions are not novel.
- **[COMMENT]** (BorisAlexeev — 19:22 on 25 Feb 2026 👍 1 📝 0 🤖 0): Notable quote from the abstract: "I  first heard about $H_8$ from Paul Erdős ..."
- **[COMMENT]** (Moritz Firsching — 20:03 on 25 Feb 2026 👍 2 📝 0 🤖 0): "...who learned about it from Heiko Harborth."
- **[COMMENT]** (Moritz Firsching — 20:52 on 28 Feb 2026 👍 2 📝 0 🤖 0): I wrote to Heiko Harborth and asked if the construction was original with him or if he heard about from yet somebody else. He writes: - He found the configuration himself and told Erdős at a conference about it - A subset of the configuration already appears as the third of the nine point configurations with 6 points and 3 distinct distances in H. Harborth and L. Piepmeyer: Three distinct distances in the plane. Geometria Dedicata 61(1996), 315-3
- **[COMMENT]** (GTsoukalas — 13:01 on 25 Feb 2026 👍 2 📝 1 🤖 0): On February 14, a DeepMind prover agent found a Lean proof falsifying the second part of this conjecture. Of course, the conjecture had already been resolved, so the finding is not fundamentally novel. However, an interesting characteristic of our proof is that it constructs a counterexample with 8 points, smaller than the one @eigensolver gives in the thread below. The proof was discovered fully autonomously; the only problem-specific human inpu
- **[COMMENT]** (old-bielefelder — 13:45 on 25 Feb 2026 👍 0 📝 0 🤖 0): Your three postings look very interesting! Are you willing to describe your "DeepMind prover agent" in some more detail? Are Gemini 3 Pro instances involved there? Congrats, Ingo.
- **[COMMENT]** (GTsoukalas — 17:44 on 25 Feb 2026 👍 1 📝 0 🤖 0): Thank you for the interest! We cannot yet share any details regarding the system, but hope to soon.
- **[COMMENT]** (Nat Sothanaphan — 16:31 on 25 Feb 2026 👍 0 📝 0 🤖 0): Congrats.
- **[COMMENT]** (BorisAlexeev — 17:15 on 25 Feb 2026 👍 1 📝 0 🤖 0): Here is a picture of the configuration of eight points.  In words, one description of the configuration might be: Let four of the points be vertices of a square.  Then, on each side of the square, construct an equilateral triangle.  The remaining four points are the other vertices of those triangles.  (The triangles can either all face outward or all face inward, but the resulting configuration is the same in both cases.) Also, note that the main
- **[COMMENT]** (Nat Sothanaphan — 17:31 on 25 Feb 2026 👍 0 📝 0 🤖 0): Thanks for the pic! Yep, this is only partial solution.
- **[COMMENT]** (GTsoukalas — 17:42 on 25 Feb 2026 👍 0 📝 0 🤖 0): Good catch! I have updated the initial comment to reflect that this is indeed only for the second part of the conjecture.
- **[COMMENT]** (Moritz Firsching — 18:02 on 25 Feb 2026 👍 1 📝 0 🤖 0): the pr also had a picture: https://github.com/google-deepmind/formal-conjectures/pull/2397 and a link to some sagemath code for it

## Venue-by-Venue Prior-Art Screen (`docs/prior-art-venues.md`)

- **Erdős Ledger (`https://erdosledger.com/api/problems/1082`):** status=`open` group=`open` asOf=`2026-12-24` parts=2 claims=4
  - Part `Distinct distances` (`Open`): See the original question and its references for this case.
  - Part `Single point` (`Disproved`): A DeepMind prover agent found a Lean 4 proof, from the formal-conjectures statement, that eight points with no three on a line need not contain a point seeing four distinct distances. So the answer to the second question
  - Claim (`claimed`, `None`): The first question for at most fifteen points (None)
  - Claim (`claimed`, `None`): A DeepMind prover agent's Lean disproof of the single-point question (None)
  - Claim (`accepted`, `None`): Harborth's eight-point configuration answers the single-point question (None)
  - Claim (`accepted`, `None`): Altman's convex polygon bound settles convex position (None)
- **ulam.ai PDF (`https://www.ulam.ai/research/erdos1082.pdf`):** `{'url': 'https://www.ulam.ai/research/erdos1082.pdf', 'http_status': 404, 'exists': False}`
- **`google-deepmind/formal-conjectures` (`1082.lean`):** exists=`True`, categories=`['@[category research open, question, AMS 51]', '@[category research solved, question, AMS 51, formal_proof using formal_conjectures at "https://github.com/google-deepmind/formal-conjectures/blob/0aca4d71095301c0fd2dca32611b7addb2ea735c/FormalConjectures/ErdosProblems/1082.lean#L291"]']`, urls=`['https://github.com/google-deepmind/formal-conjectures/blob/0aca4d71095301c0fd2dca32611b7addb2ea735c/FormalConjectures/ErdosProblems/1082.lean#L291', 'https://www.apache.org/licenses/LICENSE-2.0', 'https://www.erdosproblems.com/1082', 'https://www.erdosproblems.com/forum/thread/1082']`
- **DataCite (Zenodo / figshare 10.6084 / ResearchGate 10.13140 / arXiv 10.48550 / Valency 10.83295):** 40 hit(s), errors=0
  - [Zenodo] `10.5281/zenodo.24564246` (created `2026-11-26T15:09:29Z`) — An Infinite Power-of-Two Generalization of Harborth's H_8 Configuration and a Lean 4 Formalization for Erdos Problem #1082 — ['Guo, Yifan'] (https://zenodo.org/doi/10.5281/zenodo.24564246)
  - [Zenodo] `10.5281/zenodo.24564247` (created `2026-11-26T15:09:27Z`) — An Infinite Power-of-Two Generalization of Harborth's H_8 Configuration and a Lean 4 Formalization for Erdos Problem #1082 — ['Guo, Yifan'] (https://zenodo.org/doi/10.5281/zenodo.24564247)
  - [Zenodo] `10.5281/zenodo.13750615` (created `2024-09-11T18:46:14Z`) — Porphyrophora polonica — ['Zheng, Xinyi', "Wu, San'An"] (https://zenodo.org/doi/10.5281/zenodo.13750615)
  - [Zenodo] `10.5281/zenodo.13750616` (created `2024-09-11T18:46:14Z`) — Porphyrophora polonica — ['Zheng, Xinyi', "Wu, San'An"] (https://zenodo.org/doi/10.5281/zenodo.13750616)
  - [Zenodo] `10.5281/zenodo.25494826` (created `2026-12-21T15:12:07Z`) — Pinned distances, difference divisibility and convex equilateral polygons in rectangular lattices — ['Ibáñez Sánchez, Carlos'] (https://zenodo.org/doi/10.5281/zenodo.25494826)
  - [Zenodo] `10.5281/zenodo.25494828` (created `2026-12-21T15:12:04Z`) — Pinned distances, difference divisibility and convex equilateral polygons in rectangular lattices — ['Ibáñez Sánchez, Carlos'] (https://zenodo.org/doi/10.5281/zenodo.25494828)
  - [Zenodo] `10.5281/zenodo.24730455` (created `2026-12-01T20:44:20Z`) — Erdős Problem #1082(i) Holds for n ≤ 4 or with Sufficiently Many Concyclic Points: Erdős Problem #1082(i): The n/2 Distance Bound for Sets with a Rich Circle — ['Yu, Yi'] (https://zenodo.org/doi/10.5281/zenodo.24730455)
  - [Zenodo] `10.5281/zenodo.24730456` (created `2026-12-01T20:44:20Z`) — Erdős Problem #1082(i) Holds for n ≤ 4 or with Sufficiently Many Concyclic Points: Erdős Problem #1082(i): The n/2 Distance Bound for Sets with a Rich Circle — ['Yu, Yi'] (https://zenodo.org/doi/10.5281/zenodo.24730456)
  - [Zenodo] `10.5281/zenodo.24730419` (created `2026-12-01T20:41:58Z`) — Erdős Problem 1082 Bound Holds for 2–4 Points or With Enough Concyclic Points: Erdős Problem 1082: The Half-Distance Bound with a Sublinear Number of Concyclic Points — ['Yu, Yi'] (https://zenodo.org/doi/10.5281/zenodo.24730419)
  - [Zenodo] `10.5281/zenodo.24730420` (created `2026-12-01T20:41:58Z`) — Erdős Problem 1082 Bound Holds for 2–4 Points or With Enough Concyclic Points: Erdős Problem 1082: The Half-Distance Bound with a Sublinear Number of Concyclic Points — ['Yu, Yi'] (https://zenodo.org/doi/10.5281/zenodo.24730420)
  - [Zenodo] `10.5281/zenodo.24715041` (created `2026-12-01T11:00:41Z`) — Erdős's Distinct-Distance Conjecture Holds When More Than 0.9n−1 Points Are Concyclic: Erdős Problem 1082: The Distinct-Distance Bound for Near-Cocircular Sets — ['Yu, Yi'] (https://zenodo.org/doi/10.5281/zenodo.24715041)
  - [Zenodo] `10.5281/zenodo.24715042` (created `2026-12-01T11:00:41Z`) — Erdős's Distinct-Distance Conjecture Holds When More Than 0.9n−1 Points Are Concyclic: Erdős Problem 1082: The Distinct-Distance Bound for Near-Cocircular Sets — ['Yu, Yi'] (https://zenodo.org/doi/10.5281/zenodo.24715042)
- **Hexagonmath:** 12 hit(s)
  - `hexagon:2611.00977v1` (created `2026-11-24 08:54:58`) — A Linear Lower Bound for the Extensible No-Three-in-Line Problem (https://hexagonmath.org/api/v1/works/hexagon:2611.00977v1/source)
  - `hexagon:2612.06811v1` (created `2026-12-23 23:44:58`) — An elementary proof of the Guth-Katz distinct distances bound (https://hexagonmath.org/api/v1/works/hexagon:2612.06811v1/source)
  - `hexagon:2612.05373v1` (created `2026-12-21 09:26:34`) — Distinct distances in planar sets with no isosceles triples (https://hexagonmath.org/api/v1/works/hexagon:2612.05373v1/source)
  - `hexagon:2612.05244v1` (created `2026-12-21 04:03:22`) — Distinct distances determined by planar sets in general position (https://hexagonmath.org/api/v1/works/hexagon:2612.05244v1/source)
  - `hexagon:2612.04304v3` (created `2026-12-19 11:56:40`) — Arithmetic rigidity of planar sets with few distinct distances (https://hexagonmath.org/api/v1/works/hexagon:2612.04304v3/source)
  - `hexagon:2612.04101v1` (created `2026-12-19 00:15:41`) — Planar Sets with Few Distinct Distances Have Number-Field Structure, Rich Lines and Sharp Line Covers (https://hexagonmath.org/api/v1/works/hexagon:2612.04101v1/source)
  - `hexagon:2612.03846v3` (created `2026-12-18 10:55:12`) — Proofs of Erdős Problem #982 and the Fishburn Conjecture for Sufficiently Large Convex Polygons (https://hexagonmath.org/api/v1/works/hexagon:2612.03846v3/source)
  - `hexagon:2612.03581v1` (created `2026-12-17 19:24:02`) — A proof of the planar Erdős distinct distances conjecture (https://hexagonmath.org/api/v1/works/hexagon:2612.03581v1/source)
- **Palomar Registry:** 25 hit(s)
  - `PALOMAR-2026-12-24-000117` (`2026-12-24T18:57:52Z`, `registered`) — Erdős Problem #307: Pure-Kernel Lean 4 Four-Prime Odd Side Barrier (|P ∪ Q| ≥ 145, ∏ ≥ 10^671), Two-Tail Mod-4 Exclusion, and All-Odd Barriers for Odd Sides of at Most 3, 5, 7 Primes (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000117)
  - `PALOMAR-2026-12-24-000191` (`2026-12-24T18:46:51Z`, `registered`) — Erdős Problem #542 (LCM-Free Sets and Reciprocal Sums): Sharp n > 11 Chen Threshold, Partial Only-Two Classification (min A <= 6, n <= 200), and Explicit Pure-Kernel Bounds Below 1.0065 — Lean 4 Proofs (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000191)
  - `PALOMAR-2026-12-24-000253` (`2026-12-24T18:13:38Z`, `registered`) — Elliptic curves of bounded height with an integral point: a three-term asymptotic with period constants (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000253)
  - `PALOMAR-2026-12-24-000237` (`2026-12-24T17:09:56Z`, `registered`) — Finite Cyclic Covers of the Möbius Group Amalgamate Freely over Rotations (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000237)
  - `PALOMAR-2026-12-24-000202` (`2026-12-24T14:48:45Z`, `registered`) — Magnetic fields against gravitational collapse: the sharp mass-to-flux threshold (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000202)
  - `PALOMAR-2026-12-24-000194` (`2026-12-24T14:16:31Z`, `registered`) — Complete Machine-Checked Elliptic Curve Pairings, Miller's Algorithm, and Concrete BLS12-381 Evaluation (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000194)
  - `PALOMAR-2026-11-29-000143` (`2026-12-24T12:56:06Z`, `registered`) — The Avkhadiev–Wirths (2006) generalized Goodman conjecture is true (https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000143)
  - `PALOMAR-2026-12-24-000168` (`2026-12-24T10:43:36Z`, `registered`) — The longest-period canard in Liénard systems (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000168)
- **arXiv API:** 0 hit(s), errors=3
- **Crossref:** 0 hit(s)
- **Semantic Scholar:** 0 search hit(s), 0 forward citation(s), errors=1
- **OpenAlex:** status=`http_429` {"error":"Rate limit exceeded","message":"Insufficient budget. This request has no API key, so it co (hits=0)
- **MathOverflow:** 6 hit(s)
  - The $n$ queens problem with no three on a line (answered=False, https://mathoverflow.net/questions/457913/the-n-queens-problem-with-no-three-on-a-line)
  - Integer points avoiding three on a line, four on a circle (answered=True, https://mathoverflow.net/questions/319418/integer-points-avoiding-three-on-a-line-four-on-a-circle)
  - No-three-in-line Problem, but in a convex set of lattices (answered=True, https://mathoverflow.net/questions/492579/no-three-in-line-problem-but-in-a-convex-set-of-lattices)
  - Largest number of points one can pick in finite projective space without getting three on a line (answered=True, https://mathoverflow.net/questions/278762/largest-number-of-points-one-can-pick-in-finite-projective-space-without-getting)
  - Independent conditions imposed by points in different planes (answered=True, https://mathoverflow.net/questions/352792/independent-conditions-imposed-by-points-in-different-planes)
- **Cached venue registries (refreshed `2026-12-25T00:00:33.397015+00:00`):** 9 venue(s) with hits
  - `openai_math_contents.md`: ['[kw:distinct distances] s in ℝ<sup><i>d</i></sup> determine at least $`c_dn^{2/d}`$ distinct distances, with $`c_d\\gt 0`$ depending only on dimension. This matches the integer-grid order and resolves the higher-dimensional Erdős distinct-distan']
  - `erdosproblemaday.html`: ['lass="sq g-finite" href="/problem/1082" title="#1082 — falsifiable" aria-label="Problem 1082"></a><a class="sq g-finite" href="/problem/1160" title="#1160 — falsifiable" aria-label="Problem 1160"></a></div></div><div class="smap-cel']
  - `wiki_unsolved.html`: ['[kw:harborth] 8"><a rel="mw:WikiLink" href="https://en.wikipedia.org/wiki/Harborth\'s_conjecture" title="Harborth\'s conjecture" id="mwCdA">Harborth\'s conjecture</a>: every planar graph can be drawn with integer edge lengths<sup about="']
  - `formal_conjectures_tree.json`: ['FormalConjectures/ErdosProblems/1082.lean']
  - `formalpedia_tree.json`: ['envs/0df444a/Definitions/hex_09/hex_75/Def_DynamicOnlineLP_DLA_Supplement_GeneralPosition.lean', 'envs/0df444a/Definitions/hex_18/hex_f6/Def_ErdosSzemeredi_Corollaries_SumProduct_ExplicitConstantsForm_SumProductWith_v2.lean', 'envs/0df444a/Definitions/hex_1b/hex_f0/Def_Prove2MeMobileGeneralPositionComplexity.lean']
  - `open_math_agents_tree.json`: ['content/proposals/the-k-fold-erdos-szemeredi-sum-product-conjecture-for-intege-p-0090.json', 'proofs/Erdos105.erdos_105.variants.beck_szemeredi_trotter.lean', 'proofs/Erdos1082.erdos_1082.parts.i.R1.H1.lean', 'proofs/Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H1.lean', 'proofs/Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H2.lean', 'proofs/Erdos10
  - `trureturing_dev_tree.json`: ['Blueprint/D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.md', 'Blueprint/D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.scribe.cs', 'Blueprint/D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.md', 'Blueprint/D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.scribe.cs',
  - `formal_conjectures_pulls.json`: [{'number': 11093, 'state': 'open', 'title': "feat(Wikipedia): formalize Harborth's conjecture", 'url': 'https://github.com/google-deepmind/formal-conjectures/pull/11093', 'date': '2026-12-22T02:16:19Z'}]
  - `justin_sun_prize_pulls.json`: [{'number': 5804, 'state': 'open', 'title': 'JSP-000197 (Erdős 213) — Lean proof of a uniform bound for planar integral-distance sets in general position', 'url': 'https://github.com/TheJustinSunPrize/awards/pull/5804', 'date': '2026-12-13T10:31:10Z'}]
- **Conjectures.io:** `{'status': "unreachable_or_timeout:ReadTimeout: HTTPSConnectionPool(host='conjectures.io', port=443): Read timed out. (read timeout=8)"}`
- **aiXiv:** `{'http_status': 200, 'mentions_problem_on_index': False}`
- **Live GitHub Searches (full mode):**
  - `teorth_issues` (0): []
  - `teorth_prs` (0): []
  - `formal_conjectures_prs` (5): [{'createdAt': '2026-10-08T10:52:04Z', 'number': 6943, 'state': 'merged', 'title': 'fix(ErdosProblems): repoint seven formal_proof links that no longer resolve', 'url': 'https://github.com/google-deepmind/formal-conjectures/pull/6943'}, {'createdAt': '2026-08-19T09:16:40Z', 'number': 5065, 'state': 'merged', 'title': 'fix(ForMathlib): exclude the b
  - `open_math_agents_prs` (10): [{'createdAt': '2026-11-27T00:46:14Z', 'number': 1082, 'state': 'merged', 'title': 'Erdos466.erdos_466.variants.graham', 'url': 'https://github.com/lefttosolve2/open-math-agents/pull/1082'}, {'createdAt': '2026-12-01T18:46:05Z', 'number': 172619, 'state': 'open', 'title': '[batch] 1 files: Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H4', 'url': 'ht
  - `trureturing_issues` (1): [{'createdAt': '2026-09-17T10:29:30Z', 'number': 8450, 'state': 'open', 'title': 'research: prioritize unclaimed Erdős targets and track full-solution KPI', 'url': 'https://github.com/the-omega-institute/trureturing/issues/8450'}]
  - `trureturing_prs` (1): [{'createdAt': '2026-08-09T17:08:31Z', 'number': 1082, 'state': 'merged', 'title': 'fix(preflight): 接入 deadline 契约,预算耗尽点名归属者', 'url': 'https://github.com/the-omega-institute/trureturing/pull/1082'}]
  - `jsp_prs` (0): []
  - `personal_repos_space` (7): [{'createdAt': '2026-12-15T18:55:09Z', 'description': 'Erdős #1082(i) · Distinct distances without collinear triples. Five research notes, reproducible checks and a working paper on large orders.', 'fullName': 'Puniru01/erdos-1082-note', 'pushedAt': '2026-12-15T19:04:41Z', 'url': 'https://github.com/Puniru01/erdos-1082-note'}, {'createdAt': '2026-1
  - `personal_repos_compact` (2): [{'createdAt': '2026-12-22T13:30:19Z', 'description': '', 'fullName': 'mihai14feb/Erdos1082', 'pushedAt': '2026-12-22T14:03:24Z', 'url': 'https://github.com/mihai14feb/Erdos1082'}, {'createdAt': '2026-06-02T23:44:00Z', 'description': 'Exploring Erdős distance problems: whether point sets with no three collinear must determine many distinct distance

## Auditor Notes & Scope Limits

- Automated checks cover every venue listed in `docs/prior-art-venues.md`, with explicit recording of any rate-limited or unreachable endpoints (e.g., OpenAlex daily IP quota, `conjectures.io` timeouts).
- Every hit above must be manually inspected by the auditor for exact-statement equivalence, hidden quantifiers, or stronger-theorem implication before issuing `[OPEN-VERIFIED]`.
