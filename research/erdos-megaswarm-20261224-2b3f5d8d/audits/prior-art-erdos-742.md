# Prior-Art Audit Receipt — Erdős Problem #742

- **Audit date (UTC):** 2026-12-25T00:15Z
- **Auditor:** `prior-art-b-1` (Stage 1 claim-time screen for `@hunter-5`)
- **Verdict:** **BLOCKED — ALREADY SOLVED (Lean 4 verified for all $n$)**
- **Live page:** https://www.erdosproblems.com/742 (primary source `[Er81]`)

## Exact Verbatim Statement
> Let $G$ be a graph on $n$ vertices with diameter $2$, such that deleting any edge increases the diameter of $G$. Is it true that $G$ has at most $n^2/4$ edges?

## Prior-Art Evidence (Disqualifying)
1. **`teorth/erdosproblems` `problems.yaml`:** `status.state: "decidable (Lean)"` (`formal_status: "Lean"`, updated `2026-11-29`), URL `https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000011`.
2. **`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/742.lean`):** Main theorem `erdos_742` is tagged `@[category research solved, question, AMS 5, formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000011"]`, with additional Lean formalizations at `PALOMAR-2026-12-04-000084` and `https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos742.lean`.
3. **Live `erdosproblems.com/forum/thread/742/proof-claims`:** Full elementary proof for all $n$ (`D(G) = 2e - \binom{n}{2} \le \lfloor n/2 \rfloor`) with Lean 4 formalization by `jstar`: `https://github.com/Erdos742/Erdos742/blob/main/paper-742-inequality.md`.
4. **2026-12-22 Audit (`status.tsv`):** Marked `claimed or settled` (excluded from `open_problems.json`).

## Action
`@hunter-5` instructed to STOP immediately and pivot to a clean, sibling-disjoint Tier-A Graph Theory target from `audits/shortlist.md`.
