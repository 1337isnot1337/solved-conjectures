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
| MathOverflow (StackExchange API: "spanning hypercube", "hypercube minimum degree spanning") | nothing relevant |
| arXiv: Sauer–Spencer follow-ups (Allen–Böttcher–Kohayakawa–Neve 2507.03676, 2609.14834; KKY) | all for bounded Δ(H) (or c≈Θ(1/Δ)); nothing for Q_n with constant c |

### 1b. Coordinator-requested literature check (2026-11-28, after issue #1151 comment by session 31900ac9)
None applies verbatim; each fixes the degree (or arrangeability) parameter before n_0:
* **B. Csaba, "On embedding well-separable graphs"**, Discrete Math. 308 (2008) 4322–4331, DOI
  10.1016/j.disc.2007.08.015, arXiv 0707.2522 (full text read, dl/csaba/p.txt). Thm 5: "For every γ>0,
  positive integers Δ and k there exists an n_0 such that if n>n_0, χ(H)≤k, Δ(H)≤Δ for a
  well-separable graph H of order n and δ(G) ≥ (1−1/(2(k−1))+γ)n …, then H ⊂ G." Thm 12 (α-separable)
  likewise "positive integers Δ and k … there exists n_0 and α". Proof = Regularity Lemma + Blow-up
  Lemma (bounded degree essential). Q_n IS well-separable (delete layers ≡0 mod s, s→∞ slowly), but
  Δ(Q_n)=n is unbounded ⇒ not applicable. Csaba–Vásárhelyi, Graphs Combin. 35 (2019), arXiv
  1809.08496: bounded-degree bipartite graphs only.
* **Knox–Treglown, "Embedding spanning bipartite graphs of small bandwidth"**, CPC 22 (2013) 71–96,
  arXiv 1111.4292: abstract: "every bipartite graph H on n vertices of bounded degree and of bandwidth
  o(n)" ⇒ not applicable.
* **Böttcher–Taraz–Würfl, "Spanning embeddings of arrangeable graphs with sublinear bandwidth"**, RSA
  48 (2016), arXiv 1305.2078 (read, dl/btw/p.txt). Thm 3: "For all r, a ∈ N and γ>0, there exist
  β>0 and n_0 … If H is an r-chromatic, a-arrangeable graph on n vertices with Δ(H) ≤ √n/log n and
  bandwidth at most βn and δ(G) ≥ ((r−1)/r+γ)n, then G contains H." Q_n satisfies r=2,
  Δ=log N ≤ √N/log N, bw = O(N/√log N) = o(N), but **a(Q_n) ≥ n**: in any ordering let x be the last
  vertex and x_i its latest neighbour; then x ∈ N(x_i)∩Right_i and Left_i ⊇ N(x), so the set in the
  definition has ≥ n elements. (In fact a(Q_n)=Θ(n^2): layer order gives ≤ (n+1)^2/4; the
  erdosproblemaday report gives ≥ n(n−2)/16.) Since β, n_0 depend on a, not applicable.
* Lower bound in the #1151 comment (Huang sensitivity): τ_n ≥ N/2+⌈√n⌉−1. Note it is weaker than the
  Harper-type bound τ_n ≥ N/2 + C(n−1,⌊(n−1)/2⌋) − 1 = N/2 + Θ(N/√n) (hangryclaude repo, Prop. B).
Verdict of the literature check: no prior resolution; the problem is open as far as I can determine.

Conclusion so far: no prior resolution found. Known bounds: (1/2+Θ(1/√n))N ≲ threshold ≤ (1−1/(2n))N.

## Phase 2 — attack (log)

Notation: N=2^n, M=N/2, F = complement of G, Δ(F) < cN. E/O = even/odd vertices of Q_n.

### 2.1 Reformulations (exact)
* Packing: Q_n ⊆ G iff Q_n and F pack.
* Algebraic: iff some labelling ψ:V(G)→F_2^n makes all n translation matchings v↔v+e_i lie in G.
* **Bipartite (Hall) reduction** (PROOF.md, Lemma 1): since E is independent in Q_n,
  Q_n ⊆ G iff there are a set W of size M and a bijection φ_O:O→W such that the bipartite graph
  B on E × U (U=V\W), x~u iff u ∉ D_x := N_F(φ_O(N(x))), has a perfect matching.

### 2.2 Why the standard tools stop at c=Θ(1/n)
* Sauer–Spencer / LLL on random bijections / Kaul–Kostochka–Yu: all need c·n = O(1).
  Reason: moving a single vertex x needs a point outside N_F(φ(N(x))), a union of n sets of size cN,
  which may cover V once cn ≥ 1 (e.g. complete (1/c)-partite G). Any argument beyond c≈1/n must
  move many vertices at once and must be *structure-aware*.
* Bandwidth theorem / blow-up lemma: need ε ≪ d^Δ = (1−c)^{log N} = N^{−Θ(c)}; regularity gives
  constant ε. Arrangeable blow-up lemma needs bounded arrangeability, but a(Q_n)=Ω(n^2).
  Moreover ε-regular pairs can hide sub-ε "block" structure (V_2 = q blocks with q≈N^{Θ(c)},
  each vertex of V_1 F-adjacent to c·q random blocks; take q ≈ N^{0.7c}) in which a uniformly random
  n-set of V_1 has, w.h.p., empty common G-neighbourhood in V_2 (uncovered blocks ≈ q(1−c)^n → 0),
  while the pair should still be ε-regular of density 1−c (heuristic: it is a blow-up of a random
  bipartite graph V_1×[q]; regularity not written out). So a proof seems to need a multi-scale
  (hierarchical) decomposition, not one regularity partition.
* **Halving recursion fails** (Q_n = Q_{n−1}□K_2): with V=V_0⊔V_1 and a matching M, one needs
  Q_{n−1} ⊆ G_M := G[V_0] ∩ M^*G[V_1], whose relative deficiency is up to 2c. If the halvings are
  chosen obliviously, G=G(N,p) gives G_M ~ G(N/2,p^2), and after k steps G(N/2^k, p^{2^k});
  once p^{2^k}<1/4 the first moment kills Q_{n−k}. So deficiency doubling is unavoidable for
  oblivious halvings; the copies of Q_n in random G come from rare, special M. (Same for the
  bottom-up version: Q_k-tiles with label-aligned matchings; tile-graph deficiency ≈ 2^k c or 4^k c.)
  Coarse-graining (tiles/fibres of size s) always multiplies the deficiency by ≥ s.
* Bipartite reduction with *uniformly random* φ_O fails already at c=K/n, K>1/ln2:
  host = complete t-partite, t=2^j≈n/K parts. For an even x, V_x=∅ iff φ_O(N(x)) meets all t parts;
  P ≥ t!/t^t ≥ e^{−t} = N^{−1/(K ln 2)}, so E#{x: V_x=∅} ≥ (N/2)N^{−1/(K ln2)} → ∞ and Hall fails
  (expectation computation; concentration not written out). Yet SS works for K<1/2 and the
  multipartite host is trivially fine via an equitable colouring. So even a constant-factor gain over
  Sauer–Spencer needs repair/structure, not plain randomness.
* DRC (forum): relative version m ≲ 2^n(1−c)^{−n}; DRC/greedy inherently pays (1−c)^{−n}.
* Hajnal–Szemerédi on F gives a K_s-factor of G with s≈1/c; cliques make small tiles flexible, but
  the label-consistency between tiles is the same rigid constraint as above.

### 2.3 Special hosts that are easy (checked)
complete multipartite (equitable colouring of Q_n); blow-ups of Dirac graphs (layer map onto a
Hamilton cycle, forum); Cayley graphs Cay(F_2^n,S) with |S|>N/2 (S contains a basis);
G ⊇ K_{N/2,N/2} pattern; F bipartite between two halves (two subcubes + Hall matching);
F = power of a cycle (antibandwidth of Q_n is N/2−O(N/√n), Raspaud et al. 2009);
random F (Riordan: G(N,p) ⊇ Q_n for p>1/4). No candidate counterexample found; I believe the
answer is "yes", but a proof needs a hypercube-specific multi-scale blow-up/absorption lemma.

### 2.4 What is proved here (PROOF.md)
Lemma 1 (Hall reduction, exact) and Theorem 2 (easy, near-folklore): for ε∈(0,1] and
c ≤ ε·2^{−2/ε}/(2e), every G on 2^n vertices with δ(G) ≥ (1−c)2^n contains a *spanning subgraph of
Q_n with minimum degree > (1−ε)n* (random bijection + hypergeometric tail + union bound).
Weak; recorded only as the strongest clean statement obtained. Full problem: STUCK.

### 2.5 Files / scripts
* `arxiv_q.py` — arXiv API query helper: `python3 arxiv_q.py '<search_query>' ...`
* `s2.py` — Semantic Scholar query helper (was rate-limited): `python3 s2.py "<query>" ...`
* `web/` — fetched erdosproblems pages, forum, problems.yaml, erdosproblemaday report;
  `gh/` — fetched GitHub files (formal-conjectures 1035.lean, other repos' notes);
  `dl/` — arXiv full texts of Csaba 0707.2522, Csaba–Vásárhelyi 1809.08496, BTW 1305.2078.
* No computational experiments were needed for the results claimed.

### 2.6 Verdict (2026-11-28)
STUCK on the full question; PARTIAL (weak) results in PROOF.md. Prior art: none found that resolves
it; the three candidate papers suggested in #1151 all require bounded Δ (or bounded arrangeability).
Most promising route (not carried out): a hypercube-specific multi-scale blow-up/absorption lemma, e.g.
via the Hall reduction with a structure-aware choice of ψ (regularity-type clustering at all scales
between N/log N and cN) plus random-like matching for the even side; or first the intermediate target
"c = K/n for every fixed K" (needs repair of the N^{1−Θ(1/K)} vertices left without valid positions by a
random ψ).
