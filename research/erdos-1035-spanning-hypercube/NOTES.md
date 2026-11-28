# Erdős #1035 — spanning hypercube under minimum degree (1−c)2^n

Question [Er93, p.345]: is there c>0 such that every graph G on N=2^n vertices with
δ(G) > (1−c)N contains Q_n? Equivalently (packing form): with F = complement of G,
Δ(F) < cN; we need Q_n and F to pack.

## Phase 1 — prior-resolution check (2026-11-28)

| Source | Result |
|---|---|
| erdosproblems.com/1035 (fetched 2026-11-28) | statement as above, no status change; 0 proof claims |
| forum thread /forum/thread/1035 | 6 comments, all 14 Sep 2025 (Z. Hunter, T. Bloom): DRC gives m≈2^n(1−c)^{−n}; Tikhomirov's ideas give 2^n(1−c')^{−n}; blow-up case (G a blow-up of a Dirac graph) is easy via layer homomorphism onto a Hamilton cycle; "maybe a quantified blow-up lemma gives m=(1+o(1))2^n". No resolution. |
| /forum/thread/1035/proof-claims | "No proof claims have been submitted yet." |
| teorth/erdosproblems problems.yaml | state "open", last_update 2025-12-26; formalized "yes" (2026-09-01) |
| formal-conjectures ErdosProblems/1035.lean | `@[category research open]`, statement only, no solved note |
| erdosproblemaday.com/report/1035 (AI working report, live-check 2026-07-28) | PARTIAL only: τ_1=1, τ_2=2, τ_3=6, 9≤τ_4≤13, Sauer–Spencer upper bound τ_n ≤ 2^n−1−⌊2^n/(2n)⌋, separator lower bound ⌊(2^n+n−1)/2⌋ ≤ τ_n. Says constant-c question open. |
| GitHub hangryclaude/erdos1035-tau4 (created 2026-11-27) | finite case only: candidate τ_4=10 (computer check); Prop. B: τ_n ≥ 2^{n−1}+C(n−1,⌊(n−1)/2⌋)−1 via Harper. Not the asymptotic question. |
| GitHub code search "erdosproblems.com/1035" (≈30 hits: neelsomani/gpt-erdos candidate_solution.md, przchojecki/agentic-erdos, plasma-ai/erdos wiki, rjwalters/lean-genius, ryantuck/erdos-ai, kevinfff08, zsophiaaa, Rethlas index, …) | all say OPEN; gpt-erdos "candidate solution" only restates Sauer–Spencer c≈1/(2n). |
| 1337isnot1337/solved-conjectures issues | only #1151 = the coordinator's own reservation (2026-11-28) |
| arXiv API (spanning hypercube; hypercube+minimum degree; bandwidth theorem titles; blow-up lemma+logarithmic) | nothing relevant: bandwidth-theorem papers (BST 2009; sparse/random/locally dense/hypergraph/transversal versions) all need bounded Δ; arrangeable blow-up lemma (BKTW 1305.2059) needs bounded arrangeability, and a(Q_n)=Ω(n^2). |
| WebSearch (3 queries) | nothing resolving it. |
| DataCite (hypercube+minimum degree; erdos 1035) | nothing relevant. |
| Semantic Scholar API | rate-limited (HTTP 429). |

Conclusion so far: no prior resolution found. Known bounds: (1/2+Θ(1/√n))N ≲ threshold ≤ (1−1/(2n))N.

## Phase 2 — attack (log)
(see below; updated every ~20 min)
