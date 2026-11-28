# Erdős Problem #568 — working notes

Problem (EFRS93, "Ramsey size linear graphs", CPC 2 (1993) 389–399, doi:10.1017/s096354830000078x;
#33 in the Ramsey section of the Chung–Graham graphs collection, page
https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/SizeRamseyLinearTree.html):
"Suppose r(G,T_n) ≤ cn for any tree T_n on n vertices and r(G,K_n) ≤ cn². Is it true that r(G,H) ≤ cn
for any graph H with n edges?"  erdosproblems.com uses ≪ throughout, i.e. asks whether G is
Ramsey size linear (RSL): R(G,H) = O_G(e(H)) for all H without isolated vertices.

## Reformulation (verified)
* The tree hypothesis is vacuous: G ⊆ K_p (p = v(G)), so R(G,T_n) ≤ R(K_p,T_n) = (p−1)(n−1)+1
  (Chvátal 1977). So #568 asks exactly: **does R(G,K_n) = O(n²) imply G is RSL?**
  (Both hypotheses are necessary conditions for RSL; the question is whether the two "extreme" test
  families, trees and cliques, suffice.)
* Literal same-constant reading fails trivially for G = K_3 (trees on n vertices vs graphs with n
  edges: r(K_3,T_{n+1}) = 2n+1 > 2n), so the asymptotic reading is the only sensible one.
* #566 (m_2(G) ≤ 2 ⇒ RSL?) implies #568, because R(G,K_n) = O(n²) forces m_2(G) ≤ 2 (Spencer's
  LLL bound R(G,K_n) ≥ (n/log n)^{m_2(G)+o(1)}). A counterexample to #568 is a counterexample to #566.
* Both properties ("RSL", "R(G,K_n)=O(n²)") hold for G iff they hold for every block (2-connected
  component) of G: EFRS gluing lemma, BGS Lemma 5.3/Cor. 5: R(G,F) = O(Σ_i R(G_i,F)). Disjoint
  unions likewise. So WLOG G is 2-connected.

## Phase 1 — prior-resolution check (2026-11-28)

| Source | Result |
| --- | --- |
| https://www.erdosproblems.com/568 | open; only remark "is G RSL?"; Comments (0), Proof claims (0); page last edited 18 Jan 2026 |
| https://www.erdosproblems.com/forum/thread/568 | no comments |
| https://www.erdosproblems.com/forum/thread/568/proof-claims | "No proof claims have been submitted yet." |
| teorth/erdosproblems problems.yaml (local copy ~/erdos-open-problems/problems.yaml) | state open, last_update 2025-08-31 |
| google-deepmind/formal-conjectures ErdosProblems/568.lean | `@[category research open]`, no solved remark |
| UCSD Chung–Graham page SizeRamseyLinearTree.html | statement only, no update |
| Semantic Scholar citations of EFRS93 (12 papers) | none addresses #568 (list below) |
| arXiv 2202.10388 Bradač–Gishboliner–Sudakov (v2 Mar 2023) | does not answer #568. Says EFRS's question "m_2(H) ≤ 2 ⇒ RSL?" and "2-degenerate ⇒ RSL?" "seem to be still out of reach". Proves: K_4-subdivisions with ≥ 6 vertices are RSL; R(K_4*,F) = O(e(F)) for bipartite F; R(H,K_n) = O(n^{tw(H)}); R(K_4*,K_n) = O(n^{5/2}) only. |
| Balister–Schelp–Simonovits, JGT 39 (2002) 1–5 (preprint https://preview.memphis.edu/msci/people/pbalistr/ramsl.pdf) | lists EFRS results: (1) connected e ≤ v+1 ⇒ RSL; (2) e ≥ 2v−2 ⇒ not RSL; (3) **K_1+T (T forest) is RSL**; (4) bipartite with ex = O(n^{3/2}) ⇒ RSL; (5) vertex-gluing preserves RSL. Proves: attaching long paths preserves RSL. Asks K_4* (Q1), path-of-length-2 (Q2), "2-connected δ ≥ 3 ⇒ not RSL?" (Q3, answered no by BGS via Janzer's graphs). |
| arXiv 2409.05931 Wigderson (v2 May 2025) | infinitely many minimally non-RSL graphs (non-constructive, from e ≥ 2v−2 subgraphs of large-girth graphs); asks for an explicit one other than K_4. Nothing on #568. |
| arXiv 2601.10238 Cambie–Freschi–Morawski–Petrova–Pokrovskiy; 2606.11174 Cambie–Freschi; 2603.25453 Hng–Ji–Lamaison; 2604.20668 Ji | cycles vs graphs of given size (#569/#570 territory), R(K_r,G) ≤ c_r m^{(r−1)/2}; bipartite RSL. Nothing on #568. |
| preprints.org "Every K4-Minor-Free Graph Is Ramsey Size-Linear" (found by web search; download returns 403) | claimed (unverified) partial result: all treewidth-≤2 graphs RSL. Would cover every G for which R(G,K_n)=O(n²) currently follows from treewidth, but not #568 itself. |

Conclusion so far: no known graph G has both R(G,K_n) = O(n²) proven and non-RSL proven. All known
non-RSL graphs are non-RSL because of the clique test (a subgraph with e ≥ 2v−2, or K_4), i.e. they
violate the hypothesis of #568. No resolution of #568 found.

(GitHub / DataCite / solved-conjectures checks: see below.)
