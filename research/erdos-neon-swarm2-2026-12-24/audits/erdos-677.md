# Bounded Prior-Resolution & Openness Audit — Erdős Problem #677

- **Audit timestamp:** 2026-12-25 00:14:37 UTC
- **Mode:** `full`
- **Automated risk flags:** `SWARM_CLAIMED`, `YAML_STATUS_FALSIFIABLE`, `HEXAGON_HITS(25)`, `PALOMAR_HITS(25)`, `DATACITE_HITS(40)`
- **Primary page:** https://www.erdosproblems.com/677 (error=`None`)
- **Forum thread:** https://www.erdosproblems.com/forum/thread/677 (comments: 8)
- **Proof claims:** https://www.erdosproblems.com/forum/thread/677/proof-claims (claims: 0)
- **problems.yaml status:** `falsifiable` (updated `2026-10-26`), prize `no`, tags `['number theory']`

## Exact Problem Statement & Primary References

- **References:** #677 : [Er79] [Er79d] [ErGr80]
- **Statement:** Let $M(n,k)=[n+1,\ldots,n+k]$ be the least common multiple of $`\{n+1,\ldots,n+k\}`$. Is it true that for all $m\geq n+k$ $`M(n,k) \neq M(m,k)?`$ 
- **Remarks:** The Thue-Siegel theorem implies that, for fixed $k$, there are only finitely many $m,n$ such that $m\geq n+k$ and $M(n,k)=M(m,k)$. In general, how many solutions does $M(n,k)=M(m,l)$ have when $m\geq n+k$ and $l>1$? Erdős expects very few (and none when $l\geq k$). The only solutions Erdős knew were $M(4,3)=M(13,2)$ and $M(3,4)=M(19,2)$. In [Er79d] Erdős conjectures the stronger fact that (aside from a finite number of exceptions) if $k>2$ and $m\geq n+k$ then $\prod_{i\leq k}(n+i)$ and $\prod_{i\leq k}(m+i)$ cannot have the same set of prime factors. See also [678] , [686] , and [850] . This is discussed in problem B35 of Guy's collection [Gu04] .
- **Expositions:** 0 · **Last edited:** 30 September 2025 · **OEIS:** A399050

## Repository, Swarm & Peer Collision Checks

- **`exclusions.json`:** `None`
- **`claims/claims.json`:** `{'claimed_at': '2026-12-25T00:14:13Z', 'history': [{'status': 'active', 'ts': '2026-12-25T00:14:13Z', 'worker': 'solver-7'}], 'owner': 'solver-7', 'problem': 677, 'status': 'active', 'updated_at': '2026-12-25T00:14:13Z'}`
- **Peer session `agy.d16ab83a0a266c13` (`/srv/backup-usb2/work/neon-erdos-2412`, read-only):** 0 hit(s): `[]`
- **`1337isnot1337/solved-conjectures`:** main dirs=[], research dirs=[], issues=0, pulls=0

## Live Forum Comments & Proof Claims

- **[COMMENT]** (qrdl — 22:59 on 02 Apr 2026 👍 1 📝 0 🤖 0): Additional examples for the variable-(k) equation M(n,k)=M(m,l): M(8,4)=M(43,2)=1980 and M(153,3)=M(1363,2)=1,861,860 Also the known (420)-example has padded repeats M(0,7)=M(1,6)=M(2,5)=M(3,4)=M(19,2)=420
- **[COMMENT]** (qrdl — 16:46 on 31 Mar 2026 👍 0 📝 0 🤖 0): Here are some Aristotle formalizations and a high level walkthrough of the lean code by gpt5.4 This work was made with assistance from GPT5.4, Aristotle, and Gemini Pro 3.1 I also found this paper by Bakir FARHI and Daniel KANE which may be of interest.
- **[COMMENT]** (Nat Sothanaphan — 18:23 on 31 Mar 2026 👍 0 📝 0 🤖 0): Thanks. I looked. The repo is likely too basic to attack the problem. The most interesting result is finiteness given fixed $d, k$, which is weaker than the Thue-Siegel result in the problem description. The proof of this is just that $M(n,k) = M(n+d,k)$ implies $n+1 \mid d(d+1)\cdots(d+k-1)$ (!). I think your GPT may have some sycophancy problem. For example, this finiteness result is described in your chat like so: "This is a big clue about how
- **[COMMENT]** (qrdl — 19:49 on 31 Mar 2026 👍 0 📝 0 🤖 0): Spend some real time on the problem, it's worth it and pretty interesting.  I like the idea of signatures for disjoint sequences of integers.  I can imagine some uses outside number theory.
- **[COMMENT]** (Nat Sothanaphan — 19:59 on 31 Mar 2026 👍 0 📝 0 🤖 0): I am serious. To elaborate, this does not qualify to be on the AI wiki (which does not have a particular high bar), so I did not add it. Also, I am not sure what "uses outside of number theory" could be.
- **[COMMENT]** (qrdl — 20:17 on 31 Mar 2026 👍 0 📝 0 🤖 0): What is the 'ai wiki'?
- **[COMMENT]** (Nat Sothanaphan — 20:24 on 31 Mar 2026 👍 0 📝 0 🤖 0): It's the wiki you're interested in the your very first comment here. I won't further answer questions here; you can DM me though.
- **[COMMENT]** (qrdl — 20:37 on 31 Mar 2026 👍 0 📝 0 🤖 0): No, that's fine.  If you were referring to Tao's wiki, it honestly never occurred to me.  I am just interested in the problem.

## Venue-by-Venue Prior-Art Screen (`docs/prior-art-venues.md`)

- **Erdős Ledger (`https://erdosledger.com/api/problems/677`):** status=`open` group=`open` asOf=`2026-12-24` parts=1 claims=0
  - Part `Overall` (`Open`): The full question remains open. See the proof history for results in special cases.
- **ulam.ai PDF (`https://www.ulam.ai/research/erdos677.pdf`):** `{'url': 'https://www.ulam.ai/research/erdos677.pdf', 'http_status': 404, 'exists': False}`
- **`google-deepmind/formal-conjectures` (`677.lean`):** exists=`True`, categories=`['@[category test, AMS 11]', '@[category research open, AMS 11]']`, urls=`['https://www.apache.org/licenses/LICENSE-2.0', 'https://www.erdosproblems.com/677']`, error=`None`
- **DataCite (Zenodo / figshare 10.6084 / ResearchGate 10.13140 / arXiv 10.48550 / Valency 10.83295):** 40 hit(s), errors=3, top_error=`None`
  - [Zenodo] `10.5281/zenodo.25011705` (created `2026-12-09T12:37:14Z`) — erdos-lean: Lean 4 proofs of solved Erdős problems and verified computations on open ones — ['Frostbyrne'] (https://zenodo.org/doi/10.5281/zenodo.25011705)
  - [Zenodo] `10.5281/zenodo.25065051` (created `2026-12-10T17:55:24Z`) — erdos-lean: Lean 4 proofs of solved Erdős problems and verified computations on open ones — ['Frostbyrne'] (https://zenodo.org/doi/10.5281/zenodo.25065051)
  - [Zenodo] `10.5281/zenodo.24982332` (created `2026-12-08T17:45:22Z`) — Four Erdős problems by exhaustive computation: Grimm's conjecture past 10^12, prime powers inside prime gaps, and coincidences of block least common multiples — ['Sulaiman, Nihal Vellaramkallingal'] (https://zenodo.org/doi/10.5281/zenodo.24982332)
  - [Zenodo] `10.5281/zenodo.24982333` (created `2026-12-08T17:45:21Z`) — Four Erdős problems by exhaustive computation: Grimm's conjecture past 10^12, prime powers inside prime gaps, and coincidences of block least common multiples — ['Sulaiman, Nihal Vellaramkallingal'] (https://zenodo.org/doi/10.5281/zenodo.24982333)
  - [Zenodo] `10.5281/zenodo.24816686` (created `2026-12-04T06:53:03Z`) — Unconditional Elliptic Classification of Four Infinite Families of Erdős Problem 677 via Thirteen Minimal Curves — ['Kawane, Reid'] (https://zenodo.org/doi/10.5281/zenodo.24816686)
  - [Zenodo] `10.5281/zenodo.24816687` (created `2026-12-04T06:53:01Z`) — Unconditional Elliptic Classification of Four Infinite Families of Erdős Problem 677 via Thirteen Minimal Curves — ['Kawane, Reid'] (https://zenodo.org/doi/10.5281/zenodo.24816687)
  - [Zenodo] `10.5281/zenodo.25330194` (created `2026-12-17T14:18:50Z`) — Lean formalizations: Erdős 677 boundary case, Erdős 216 (Horton), and six recent arXiv papers (2611.22795, 2611.40845, 2612.10552, 2612.06367, 2612.12249, 2612.25891) — ['WSGMReallyAi'] (https://zenodo.org/doi/10.5281/zenodo.25330194)
  - [Zenodo] `10.5281/zenodo.24714305` (created `2026-12-01T10:32:12Z`) — Lean formalizations: Erdős 677 boundary case, Erdős 216 (Horton), and six recent arXiv papers (2611.22795, 2611.40845, 2612.10552, 2612.06367, 2612.12249, 2612.25891) — ['WSGMReallyAi'] (https://zenodo.org/doi/10.5281/zenodo.24714305)
  - [Zenodo] `10.5281/zenodo.25211440` (created `2026-12-14T20:41:19Z`) — Erdős Problem #677 — Phase Plane Release v1.5: Complete Line-by-Line Zone 1 Exclusion Proof (ln k >= 30,000) and Zones 2–4 Structural Reductions — ['Cheung Wang, Ethan'] (https://zenodo.org/doi/10.5281/zenodo.25211440)
  - [Zenodo] `10.5281/zenodo.25294912` (created `2026-12-16T14:04:23Z`) — Erdős Problem #677 — Phase Plane Release v1.5: Complete Line-by-Line Zone 1 Exclusion Proof (ln k >= 30,000) and Zones 2–4 Structural Reductions — ['Cheung Wang, Ethan'] (https://zenodo.org/doi/10.5281/zenodo.25294912)
  - [Zenodo] `10.5281/zenodo.25285093` (created `2026-12-16T10:44:39Z`) — Erdős Problem #677 — Phase Plane Release v1.4: Complete Line-by-Line Zone 1 Exclusion Proof (ln k >= 30,000) and Zones 2–4 Structural Reductions — ['Cheung Wang, Ethan'] (https://zenodo.org/doi/10.5281/zenodo.25285093)
  - [Zenodo] `10.5281/zenodo.25283596` (created `2026-12-16T10:17:38Z`) — Erdős Problem #677 — Partial Results Release v1.3: Theorem G Finite Exclusions (k = 5, 7) and Exact Interval Partition — ['Cheung Wang, Ethan'] (https://zenodo.org/doi/10.5281/zenodo.25283596)
- **Hexagonmath:** 25 hit(s), errors=0, top_error=`None`
  - `hexagon:2612.07308v1` (created `2026-12-24 18:04:09`) — On combinatorial properties of covers of groups by cosets (https://hexagonmath.org/api/v1/works/hexagon:2612.07308v1/source)
  - `hexagon:2612.07219v1` (created `2026-12-24 13:56:23`) — Integers that are sums of two positive cubes in exactly $k$ ways (https://hexagonmath.org/api/v1/works/hexagon:2612.07219v1/source)
  - `hexagon:2612.05455v1` (created `2026-12-21 12:48:32`) — Positions and residues of quadratic roots modulo primes (https://hexagonmath.org/api/v1/works/hexagon:2612.05455v1/source)
  - `hexagon:2612.05275v1` (created `2026-12-21 05:32:55`) — Pairing terms of equal least common multiple in an interval sieve (https://hexagonmath.org/api/v1/works/hexagon:2612.05275v1/source)
  - `hexagon:2612.05245v1` (created `2026-12-21 04:05:58`) — Separation and prime powers in disjoint blocks with equal least common multiples (https://hexagonmath.org/api/v1/works/hexagon:2612.05245v1/source)
  - `hexagon:2612.04976v1` (created `2026-12-20 18:20:32`) — Collatz Cycles Cancel at Random: A Sharp Census for 3x + b (https://hexagonmath.org/api/v1/works/hexagon:2612.04976v1/source)
  - `hexagon:2612.04829v1` (created `2026-12-20 11:44:44`) — LCM-Closures of Strong Divisibility Sequences (https://hexagonmath.org/api/v1/works/hexagon:2612.04829v1/source)
  - `hexagon:2612.03939v2` (created `2026-12-18 14:58:03`) — Ehrhart Periods and McMullen Indices of Rational Polytopes (https://hexagonmath.org/api/v1/works/hexagon:2612.03939v2/source)
- **Palomar Registry:** 25 hit(s), errors=0, top_error=`None`
  - `PALOMAR-2026-11-29-000011` (`2026-11-29T02:03:18Z`, `registered`) — Partial LCM collision exclusions for Erdős #677 (https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000011)
  - `PALOMAR-2026-12-24-000146` (`2026-12-24T09:06:19Z`, `registered`) — Optimal Quantum Information Protection in Truncated Prime-Register Systems (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000146)
  - `PALOMAR-2026-12-24-000018` (`2026-12-24T01:02:31Z`, `registered`) — The three-dimensional Ising model in a random magnetic field at and near its critical temperature (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000018)
  - `PALOMAR-2026-12-23-000073` (`2026-12-23T05:19:40Z`, `registered`) — The Weibel instability threshold is exact at every amplitude for equal-temperature plasma beams (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000073)
  - `PALOMAR-2026-12-22-000095` (`2026-12-22T14:46:42Z`, `registered`) — Factorial Divisor-Quotient Generalization of Brocard–Ramanujan (Kihel–Luca Equation (9)) (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000095)
  - `PALOMAR-2026-12-22-000086` (`2026-12-22T13:52:27Z`, `registered`) — The exact Waring order for repeated digit blocks (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000086)
  - `PALOMAR-2026-12-22-000045` (`2026-12-22T08:22:47Z`, `registered`) — A Logarithmic Lower Bound for Entanglement in Prime Marginals (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000045)
  - `PALOMAR-2026-12-18-000113` (`2026-12-18T14:31:49Z`, `registered`) — Risk-based empirical Bayes for multi-task Gaussian process causal inference: risk identity, regularization, balancing, PEHE bounds and a guarantee for the selected hyper-parameter (https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000113)
- **arXiv API:** 0 hit(s), errors=3, top_error=`None`
- **Crossref:** 18 hit(s), errors=0, top_error=`None`
  - `10.19086/da.138191` (`2026-03-13T20:30:46Z`) [] — -power-saving-for-the-brown-erdos-sos-problem
  - `10.2307/2002950` (`2006-04-22T07:42:18Z`) ['Erdos'] — On a Problem in Elementary Number Theory and a Combinatorial Problem
  - `10.2139/ssrn.5197232` (`2025-06-09T09:01:41Z`) ['Popov'] — Game Theory and Erdos -Hainal Problem. An Attempt of a New Kind of Hybrid Studies with AI
  - `10.2307/2305814` (`2006-04-23T00:20:09Z`) ['Klee'] — On a Problem of Erdos
  - `10.5860/choice.48-5743` (`2013-01-24T04:24:28Z`) [] — The Erdos distance problem
  - `10.2307/2306205` (`2006-04-23T04:44:30Z`) ['Gupta'] — On a Problem of Erdos
- **Semantic Scholar:** 0 search hit(s), 0 forward citation(s), errors=1, top_error=`None`
- **OpenAlex:** status=`http_429` {"error":"Rate limit exceeded","message":"Insufficient budget. This request has no API key, so it co (hits=0)
- **MathOverflow:** 6 hit(s), errors=0, top_error=`None`
  - Extremal sets with distinct least common multiples (answered=True, https://mathoverflow.net/questions/512499/extremal-sets-with-distinct-least-common-multiples)
  - Upper bound on least common multiple of consecutive integers (answered=True, https://mathoverflow.net/questions/341505/upper-bound-on-least-common-multiple-of-consecutive-integers)
  - Certain property of the least common multiple of three integers (answered=True, https://mathoverflow.net/questions/408575/certain-property-of-the-least-common-multiple-of-three-integers)
  - Is the least common multiple sequence $\text{lcm}(1, 2, \dots, n)$ a subset of the highly abundant numbers? (answered=True, https://mathoverflow.net/questions/501066/is-the-least-common-multiple-sequence-textlcm1-2-dots-n-a-subset-of-t)
  - The least common multiple of all degrees of a finite Coxeter group and indecomposable elements in the generalized cycle decomposition (answered=True, https://mathoverflow.net/questions/345908/the-least-common-multiple-of-all-degrees-of-a-finite-coxeter-group-and-indecompo)
- **OEIS linked entries:** 1
  - `A399050` (updated `2026-10-28T10:13:59-04:00`): Square array A(n,k), n >= 1, k >= 0, read by antidiagonals downwards, where A(n,k) = lcm(n, n+1, ..., n+k). 
- **Cached venue registries (refreshed `2026-12-25T00:00:33.397015+00:00`):** 8 venue(s) with hits
  - `openai_math_contents.md`: ['[kw:consecutive integers] body><tr> <td> **012. Independent largest prime factors of consecutive integers.** Resolves the Erdős–Pomerance joint Dickman conjecture: the logarithmic sizes of the largest prime factors of <i>n</i> and n+1 are as']
  - `erdosproblemaday.html`: [' class="sq g-finite" href="/problem/677" title="#677 — falsifiable" aria-label="Problem 677"></a><a class="sq g-finite" href="/problem/699" title="#699 — falsifiable" aria-label="Problem 699"></a><a class="sq g-finite" href="/probl']
  - `formal_conjectures_tree.json`: ['FormalConjectures/ErdosProblems/677.lean']
  - `formalpedia_tree.json`: ['envs/0df444a/Definitions/hex_03/hex_5e/Def_dusart_mesh_upper_group677_part05.lean']
  - `open_math_agents_tree.json`: ['content/proposals/integral-abundancy-quotient-consecutive-integers.json', 'proofs/Erdos677.erdos_677.R1.H1.lean', 'proofs/Erdos677.erdos_677.R1.H2.lean', 'proofs/Erdos677.erdos_677.R1.H3.lean', 'proofs/Erdos677.erdos_677.R1.H4.R1.H1.lean', 'proofs/Erdos677.erdos_677.R1.H4.R1.H2.R1.H2.lean', 'proofs/Erdos677.erdos_677.R1.H4.R1.H2.R1.H3.R1.H3.lean'
  - `teorth_issues.json`: [{'number': 513, 'state': 'closed', 'title': 'Link A399050 to problem 677', 'url': 'https://github.com/teorth/erdosproblems/pull/513', 'date': '2026-10-28T01:51:47Z'}]
  - `teorth_pulls.json`: [{'number': 513, 'state': 'closed', 'title': 'Link A399050 to problem 677', 'url': 'https://github.com/teorth/erdosproblems/pull/513', 'date': '2026-11-22T07:19:22Z'}]
  - `justin_sun_prize_pulls.json`: [{'number': 4705, 'state': 'closed', 'title': 'JSP-000307: Lean 4 formalization - three consecutive integers with strictly decreasing largest prime factors', 'url': 'https://github.com/TheJustinSunPrize/awards/pull/4705', 'date': '2026-10-05T13:48:05Z'}, {'number': 5779, 'state': 'open', 'title': 'JSP-000724 (Erdős 873) — uniform count for consecut
- **Conjectures.io:** `{'status': "unreachable_or_timeout:ReadTimeout: HTTPSConnectionPool(host='conjectures.io', port=443): Read timed out. (read timeout=8)"}`
- **aiXiv:** `{'http_status': 200, 'mentions_problem_on_index': False}`
- **Live GitHub Searches (full mode):**
  - `teorth_issues` (1): [{'createdAt': '2026-01-16T21:02:38Z', 'number': 217, 'state': 'closed', 'title': '[Help Wanted]  Problem #257: Lean Formalization of a Solution', 'url': 'https://github.com/teorth/erdosproblems/issues/217'}]
  - `teorth_prs` (2): [{'createdAt': '2026-10-28T01:51:47Z', 'number': 513, 'state': 'merged', 'title': 'Link A399050 to problem 677', 'url': 'https://github.com/teorth/erdosproblems/pull/513'}, {'createdAt': '2026-10-26T18:56:27Z', 'number': 508, 'state': 'merged', 'title': 'Mark 137, 850 verifiable and 149, 151, 677, 701, 1160 falsifiable', 'url': 'https://github.com/
  - `formal_conjectures_prs` (4): [{'createdAt': '2026-11-27T15:46:30Z', 'number': 8441, 'state': 'open', 'title': 'feat(ErdosProblems/677): add the remaining statements from the reference', 'url': 'https://github.com/google-deepmind/formal-conjectures/pull/8441'}, {'createdAt': '2026-03-03T05:22:32Z', 'number': 2946, 'state': 'closed', 'title': 'solve(ErdosProblems): formally solv
  - `open_math_agents_prs` (10): [{'createdAt': '2026-12-23T13:33:49Z', 'number': 342677, 'state': 'open', 'title': '[batch] 3 files: Erdos677.erdos_677.R5.H4.R1.H1, Erdos677.erdos_677.R5.H4.R1.H2, Erdos677.erdos_677.R5.H4.R1.H3', 'url': 'https://github.com/lefttosolve2/open-math-agents/pull/342677'}, {'createdAt': '2026-12-04T06:17:35Z', 'number': 190911, 'state': 'open', 'title'
  - `trureturing_issues` (4): [{'createdAt': '2026-08-01T00:04:53Z', 'number': 677, 'state': 'closed', 'title': 'harness(gate): 本地迭代门须发 v2 类型化判词——裸 make preflight 使 base 红与候选红不可区分', 'url': 'https://github.com/the-omega-institute/trureturing/issues/677'}, {'createdAt': '2026-09-17T10:29:30Z', 'number': 8450, 'state': 'open', 'title': 'research: prioritize unclaimed Erdős targets
  - `trureturing_prs` (1): [{'createdAt': '2026-11-21T17:24:50Z', 'number': 32862, 'state': 'merged', 'title': 'Prove the Erdős–Nicolas divisor-difference conjecture in Lean', 'url': 'https://github.com/the-omega-institute/trureturing/pull/32862'}]
  - `jsp_prs` (3): [{'createdAt': '2026-09-17T11:37:21Z', 'number': 677, 'state': 'open', 'title': 'JSP-000636: full multiplicity threshold formalization for all r >= 2', 'url': 'https://github.com/TheJustinSunPrize/awards/pull/677'}, {'createdAt': '2026-09-21T08:43:27Z', 'number': 2582, 'state': 'closed', 'title': 'JSP-000677: Lean formalization — totient preimage c
  - `personal_repos_space` (15): [{'createdAt': '2026-12-12T11:41:39Z', 'description': 'Erdos 677 k=5 v162 package (verifiers, certificates, Gaudron lemma)', 'fullName': 'Ethan-prog-netizen/erdos-677-k5-v162', 'pushedAt': '2026-12-16T17:29:49Z', 'url': 'https://github.com/Ethan-prog-netizen/erdos-677-k5-v162'}, {'createdAt': '2026-12-12T11:22:07Z', 'description': 'Erdos 677 Tier 1
  - `personal_repos_compact` (8): [{'createdAt': '2026-12-09T15:16:55Z', 'description': 'Unzipped Erdos677 EPAD Submission Bundle v148', 'fullName': 'Ethan-prog-netizen/erdos677-epad-submission-v148', 'pushedAt': '2026-12-09T15:17:23Z', 'url': 'https://github.com/Ethan-prog-netizen/erdos677-epad-submission-v148'}, {'createdAt': '2026-03-31T15:46:49Z', 'description': '', 'fullName':

## Auditor Notes & Scope Limits

- Automated checks cover every venue listed in `docs/prior-art-venues.md`, with explicit recording of any rate-limited, timed-out, or unreachable endpoints (e.g., OpenAlex daily IP quota, `conjectures.io` timeouts).
- Every hit above must be manually inspected by the auditor for exact-statement equivalence, hidden quantifiers, or stronger-theorem implication before issuing `[OPEN-VERIFIED]`.
