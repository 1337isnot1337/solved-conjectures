# Prior-Art Audit Receipt — Erdős Problem #561

- **Audit date (UTC):** 2026-12-25T00:03Z
- **Auditor:** `prior-art-b-1` (Stage 1 claim-time screen for `@hunter-3`)
- **Verdict:** **BLOCKED — ALREADY SOLVED (Lean 4 verified)**
- **Live page:** https://www.erdosproblems.com/561 (primary source `[BEFRS78]`)

## Exact Statement (verbatim from live page)
> Let $\hat{R}(G)$ denote the size Ramsey number, the minimal number of edges $m$ such that there is a graph $H$ with $m$ edges such that in any $2$-colouring of the edges of $H$ there is a monochromatic copy of $G$. Let $F_1$ and $F_2$ be the union of stars. More precisely, let $F_1=\cup_{i\leq s} K_{1,n_i}$ and $F_2=\cup_{j\leq t} K_{1,m_j}$ with $n_1\geq \cdots \geq n_s\geq 1$ and $m_1\geq \cdots \geq m_t\geq 1$. Prove that $\hat{R}(F_1,F_2) = \sum_{2\leq k\leq s+t}l_k$ where $`l_k=\max\{n_i+m_j-1 : i+j=k\}`$.

## Prior-Art Evidence (Disqualifying)
1. **Palomar Registry (`PALOMAR-2026-12-04-000016`, created `2026-12-04T06:44:11Z`):** *"Formalized Results on Written on the Wall II, Erdos Problems 561 and 719, Tree Hitting-Time Asymmetry, and OEIS A217785 in Lean 4"*.
2. **`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/561.lean`):** Annotated `@[category research solved, AMS 5, formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000016&version=1"]`.
3. **Zenodo / DataCite:**
   - `10.5281/zenodo.25143365` / `10.5281/zenodo.25143366` (created `2026-12-13T05:05:52Z`): *"Exact Size Ramsey Number of Disjoint Unions of Stars (Erdős Problem #561): A Formally Verified Proof in Lean 4"*.
   - `10.5281/zenodo.23847779` / `23879458` (Peilin Liu, created `2026-10-31T22:41:41Z`): *"Size Ramsey Numbers of Arbitrary Star Forests"*.
4. **Erdős Problem a Day (`erdosproblemaday.com`) & 2026-12-22 Audit (`status.tsv`):** Marked `closed` — both Lean proofs rebuilt and kernel-checked.
5. **Live `erdosproblems.com/561`:** Recent developments links a project claiming an affirmative proof; forum also cites Fu–Luo–Ni (`https://arxiv.org/pdf/2606.04439`, Jun 2026) and 2 partial proof claims.

## Action
`@hunter-3` instructed to STOP immediately and pivot to an unclaimed Tier-A target from `audits/shortlist.md`.
