# Erdős Problem #568 — working notes

Problem (EFRS93 = Erdős, Faudree, Rousseau, Schelp, "Ramsey size linear graphs", CPC 2 (1993) 389–399,
doi:10.1017/s096354830000078x; #33 in the Ramsey section of the Chung–Graham graphs collection,
https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/SizeRamseyLinearTree.html):
"Suppose r(G,T_n) ≤ cn for any tree T_n on n vertices and r(G,K_n) ≤ cn². Is it true that r(G,H) ≤ cn
for any graph H with n edges?" erdosproblems.com writes ≪ throughout: is G Ramsey size linear (RSL),
i.e. R(G,H) = O_G(e(H)) for all H without isolated vertices?

**Status after this session: OPEN. No resolution found in the literature; none obtained here.**
PROOF.md contains only elementary reductions (proved), not a resolution.

## 1. Reformulation (verified)
* The tree hypothesis is vacuous: G ⊆ K_p (p = v(G)), so R(G,T_n) ≤ R(K_p,T_n) = (p−1)(n−1)+1
  (Chvátal 1977). So #568 asks exactly: **does R(G,K_n) = O(n²) imply that G is RSL?**
  Both hypotheses are necessary for RSL (test H = trees and H = K_n); the question is whether these
  two extreme test families suffice.
* The same-constant literal reading of the UCSD wording is false for trivial reasons (G = K_3:
  hypotheses hold with c = 2, but r(K_3, nK_2) = 2n+1 > 2n), so only the asymptotic reading is meaningful.
* #566 (m_2(G) ≤ 2 ⇒ RSL?) implies #568: R(G,K_n) = O(n²) forces m_2(G) ≤ 2 by Spencer's bound
  R(G,K_n) ≥ (n/log n)^{m_2(G)+o(1)}. A counterexample to #568 is a counterexample to #566.
* **Minimal-counterexample form (PROOF.md, Prop. 2):** #568 fails iff some *minimally non-RSL* graph G*
  (every proper subgraph RSL) has R(G*,K_n) = O(n²). Such G* is 2-connected and every subgraph G' on
  ≥ 3 vertices has e(G') ≤ 2v(G')−3. So #568 says: every minimally non-RSL graph fails the clique test.
  (Links #568 to Erdős #79 / Wigderson's infinitely many minimally non-RSL graphs.)
* **H-side reduction (PROOF.md, Lemma 3/4):** for fixed G, R(G,H) ≤ max{R(G,core_2(H)), v(H)} + 2(p−1)v(H),
  and disjoint unions cost only v(H). So it suffices to test connected H with δ(H) ≥ 2. Corollary: if
  R(G,K_n) ≤ Cn² then R(G,H) ≤ C·v(core_2 H)² + (4p−2)e(H): "cliques with pendant forests" are fine.

## 2. Phase 1 — prior-resolution check (2026-11-28)

| Source | Result |
| --- | --- |
| https://www.erdosproblems.com/568 | open; only remark "is G RSL?"; Comments (0), Proof claims (0); page last edited 18 Jan 2026 |
| https://www.erdosproblems.com/forum/thread/568 | no comments |
| https://www.erdosproblems.com/forum/thread/568/proof-claims | "No proof claims have been submitted yet." |
| teorth/erdosproblems problems.yaml (local copy ~/erdos-open-problems/problems.yaml) | state open, last_update 2025-08-31 |
| google-deepmind/formal-conjectures ErdosProblems/568.lean | `@[category research open]`, no solved remark |
| UCSD page SizeRamseyLinearTree.html | statement only |
| Semantic Scholar: 12 papers citing EFRS93 | none addresses #568 |
| Crossref / DataCite ("Ramsey size linear", "Ramsey size-linear") | only the arXiv/ETH records listed below; no Zenodo record |
| GitHub `gh search code "erdosproblems.com/568"` | only statement copies / formalisations (formal-conjectures, lean-genius, mathdb-lean, alphaproof-nexus, ...). neelsomani/gpt-erdos `data/solutions/568/candidate_solution.md` says "open". przchojecki/agentic-erdos, plasma-ai/erdos: open, no claim |
| `gh issue list -R 1337isnot1337/solved-conjectures --search 568` | only #1148 (our own reservation, 2026-11-28T16:45Z) |
| arXiv 2202.10388 Bradač–Gishboliner–Sudakov (BGS, v2 Mar 2023) | does not address #568. Says EFRS's "m_2 ≤ 2 ⇒ RSL?" and "2-degenerate ⇒ RSL?" "seem to be still out of reach". Proves: every K_4-subdivision on ≥ 6 vertices is RSL; R(K_4*,F) = O(e(F)) for bipartite F; R(H,K_n) = O(n^{tw(H)}); R(K_4*,K_n) = O(n^{5/2}) only, asks to reach n². |
| Balister–Schelp–Simonovits, JGT 39 (2002) 1–5 (preprint https://preview.memphis.edu/msci/people/pbalistr/ramsl.pdf) | lists EFRS93 results: (1) connected e ≤ v+1 ⇒ RSL; (2) e ≥ 2v−2 ⇒ not RSL; (3) K_1+T (T forest) RSL — includes K_4−e, books, fans; (4) bipartite with ex(n,G) = O(n^{3/2}) ⇒ RSL; (5) vertex gluing preserves RSL. BSS: attaching a long path preserves RSL; Q1 K_4*? Q2 path of length 2? Q3 "2-connected, δ ≥ 3 ⇒ not RSL?" (answered no by BGS via Janzer's graphs) |
| arXiv 2409.05931 Wigderson (v2 May 2025; EJC 2025) | infinitely many minimally non-RSL graphs (non-constructive, via e ≥ 2v−2 subgraphs of large girth graphs) |
| arXiv 2601.10238, 2606.11174 (Cambie, Freschi, Morawski, Petrova, Pokrovskiy); 2603.25453 (Hng–Ji–Lamaison); 2604.20668 (Ji) | cycles vs graphs of given size (#569/#570), R(K_r,G) ≤ c_r m^{(r−1)/2}, bipartite RSL. Nothing on #568 |
| **G. Barría, "Every K_4-minor-free graph is Ramsey size-linear", Preprints.org, doi:10.20944/preprints202609.2254.v1, posted 2026-09-28 (Crossref); proof claim on #566 forum 2026-09-29 (per coordinator; AI-assisted)** | claims: every K_4-minor-free G is RSL with R(G,H) ≤ 624 v(G) e(H); connected e ≤ v+2 ⇒ RSL unless ⊇ K_4 or K_4*; {K_4*,W_4} and {W_5^−,W_5} each contain a minimally non-RSL graph; computer reduction of the open cases of #566 on ≤ 8 vertices to 49 minimal graphs (11 cores). Full text 403 to curl/WebFetch, so NOT verified here. About #566, not #568. |
| Barría, "Ramsey numbers of sparse graphs versus bipartite graphs", doi:10.20944/preprints202610.0183.v1 (2026-10-08) | R(W̃_k,K_{n,n}) ≤ (8k+16)n²; R(W̃_5,F) = O(e(F)√log e(F)) for bipartite F; if W̃_5 is RSL then W_5 is minimally non-RSL |
| Barría, "Ramsey numbers of sparse graphs versus complete graphs", doi:10.20944/preprints202611.0216.v1 (2026-11-04) | the 49 minimal open graphs all have treewidth 3; before this only two had a bound better than O(n³) vs K_n; improves 25 of them, best O(n^{7/3}/log^{4/3} n). **None of the 49 is known to satisfy R(G,K_n) = O(n²).** |

**Conclusion of Phase 1:** #568 is unresolved. No public proof claim for #568 itself.

## 3. Why there is currently no candidate counterexample
A counterexample needs a G with R(G,K_n) = O(n²) PROVEN and non-RSL PROVEN.
* Every known non-RSL graph is non-RSL because of the clique test (contains K_4 or a subgraph with
  e ≥ 2v−2); these violate the hypothesis. (Wigderson's minimal ones are non-constructive.)
* Every graph for which R(G,K_n) = O(n²) is currently known is also known (or claimed) RSL:
  treewidth ≤ 2 (BGS Prop. 1.1 gives O(n²); RSL by Barría's claim; before Sept 2026 the 2-trees without
  an apex, e.g. P_6² and the 3-sun, were genuine candidates with the hypothesis proven), K_4-subdivisions
  on ≥ 6 vertices (BGS), bipartite G with ex = O(n^{3/2}) (EFRS), graphs from BSS path attachments,
  and block combinations of these.
* Coordinator lead K_{2,t}: RSL twice over — K_{2,t} ⊆ K_1+K_{1,t} (EFRS (3)) and ex(n,K_{2,t}) = O(√t n^{3/2})
  (EFRS (4)); it also has treewidth 2. Not a counterexample.
* Coordinator lead K_4* (= W_4 minus a spoke, checked; m_2 = 2): RSL status open, and the hypothesis is
  open too: best R(K_4*,K_n) = O(n^{5/2}) (BGS). BGS: linear against all bipartite F, so a non-RSL
  witness would have to be non-bipartite and not a clique. Any counterexample with e(block) ≤ v+2 must
  contain K_4* (Barría), hence would first need R(K_4*,K_n) = O(n²).
* Barría's census: on ≤ 8 vertices every graph not known RSL contains one of 49 minimal graphs, none
  with a known O(n²) clique bound. So no ≤ 8-vertex counterexample can be certified with current tools.

## 4. Attack log (Phase 2)
Plausibility: everything below is consistent with a positive answer; no mechanism for a counterexample
was found. Both directions look out of reach with current methods (BGS say the weaker #566 is).

1. **Random colourings** (red = G(N,q), q ≈ N^{−1/m_2(G)}): with m_2 = 2 blue avoids an H with v vertices
   and m edges only if N ≲ (m/(v log N))² ≤ m. Cannot beat linear (this is why #566 has threshold 2).
2. **Complete bipartite H = K_{a,b}** (the natural family between stars and K_{n,n}; trivial unless
   b ≫ a ≫ 1): random red blocks blue K_{a,b} only if q ≳ (log N)/a, and then α(red) ≈ a, so the
   hypothesis forces ab ≳ N/C — linear. Planted model (blue cliques of size √(N/C) with random red
   between them): (*) below fails for spread subsets unless again ab ≳ N/C. Blow-ups of small K_p-free
   graphs, collinearity graphs of geometries (GQs): fail (red cliques / huge blue common nbhds).
3. **Vertex-removal induction** (EFRS/BSS style): delete a min-degree vertex x of H; outside vertices each
   send a red edge into the δ images of N(x); some image w has red degree ≥ (N−v)/δ ≥ (C/2−1)v. This
   closes the induction exactly when G = K_1+G' with R(G',H) = O(v(H)), i.e. G' a forest — recovers
   EFRS (3), nothing more for general G.
4. **"Pure" reformulation.** For general G the hypothesis is only usable as
   (*) every S ⊆ V(red) with |S| ≥ Ct² contains a red-independent t-set, plus red K_p-free.
   A positive answer by any argument using only (*) would be the statement "(*) + K_p-free ⇒ the
   complement contains every H with ≤ N/C' edges". For p = 3 this is Sidorenko's/Goddard–Kleitman's
   R(K_3,H) ≤ 2e(H)+1. Attempted K_{a,b} proof via disjoint blue cliques + Kővári–Sós–Turán counting:
   reduces to a "bad case" where every red-independent set of size s is met ≥ (s/a)·log(C'a) times
   by almost every vertex (red degrees ≳ (N/a) log a); iterating into red neighbourhoods to force K_p
   dies after one step once a ≫ log²: no contradiction found. Turán iteration gives only (p−1)^a·b.
   Could not prove or refute the pure K_{a,b} statement.
5. Reductions on H that work: connected, δ(H) ≥ 2 (pendant forests cost O(v(H))). Reduction to δ(H) ≥ 3
   fails: pairs need large common blue neighbourhoods, and the "bad pair" graph is only K_{2p}-free.

## 5. Files
* `NOTES.md` (this file), `PROOF.md` (elementary reductions with proofs; not a resolution).
* `web/` — downloaded sources (BGS, BSS, Wigderson PDFs/text; erdosproblems pages; API JSON). No scripts
  were needed (no computation done).
