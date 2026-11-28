# graphA working notes (problems #1111, #805, #667) -- 2026-11-28

## #1111 (El-Zahar--Erdos anticomplete pair) -- RESOLVED (NEGATIVELY) BY LITERATURE
- Page (cached, last edited 07 Dec 2025): still lists as open; forum thread: 2 comments (Alfaiz 08 Dec 2025: Klingelhoefer-Newman
  equivalence with tournament version; Zach Hunter 16 Dec 2025: remark on "t<=c" reduction). No proof claims. FC: `research open`.
- **Liu, Chenghua; Meng, Boning: "A disproof of the El-Zahar--Erdos conjecture", arXiv:2611.24735v1, submitted 18 Nov 2026
  16:51 UTC (6 KB).** Affiliation "Renormalization Group, r13n.group". States: "We used OpenAI's GPT-6.2 Astra to help construct the
  counterexample and develop its proof." Does not cite erdosproblems.com.
  Theorem 1: for all d>=1, g>=4 there is G with chi(G)>=d, girth>=g, and every anticomplete pair A,B has min(chi(A),chi(B))<=6.
  => statement of #1111 FALSE for (t,c)=(3,7).
  Local copy: agents/graphA/web/liumeng/lm.txt (from arxiv html), lm.pdf.
- I checked the proof line by line (2026-11-28):
  * Construction: blocks V_1..V_r (|V_i|=n, independent), edges between V_i,V_j w.p. D_ij/n; pairs ordered by increasing second index,
    ties by decreasing first index; D_kl > D_ij^24 for (i,j) < (k,l).
  * (L): sets U in V_i, V in V_j of size >= n D_ij^{-1/3} have an edge. (S): for all X, W_X (edges of H[X] on pairs (i,j) "weak" for X,
    i.e. min(|X_i|,|X_j|) <= n D_ij^{-8}) has < 3|X|/2 edges.
  * Lemma 2: W_X is 2-degenerate (hereditary via W_X[Y] subset W_Y); chi(H[X]) <= 3 chi(F_X), F_X = non-weak pairs graph on [r].
    Earliest (in order) edge (i,j) of F_A u F_B, say in F_A; any edge (k,l) of F_B has k<=i<j<=l (else pair (i,l) follows both and
    (L) gives an A_i--B_l edge). So F_B bipartite (cut after i) => chi(B)<=6.  CORRECT.
  * Lemma 3: (L) by 4^n union bound, exp(-n D^{1/3}); (S): mu_X <= r^{7/4} m (m/N)^{3/4}/D_*, Pr(Z_X>=3m/2) <= [(m/N)^{3/4}/4]^{3m/2},
    times C(N,m) gives [(e/8)(m/N)^{1/8}]^m, summable. Short cycles: E <= sum_l (r D_max)^l = O(1). CORRECT.
  * Thm: r=2d+2, D_*>=max(D_0,r^3) => alpha(H)<=2n; delete <= sqrt n vertices to kill short cycles; chi(G) >= (rn-sqrt n)/2n >= d. CORRECT.
- Verdict: #1111 RESOLVED (false) by Liu--Meng 18 Nov 2026. Not ours. (Remaining gap for t=3: c in {4,5,6}; true for c<=3 by ElEr85.)

## #805 (Erdos--Hajnal locally Ramsey graphs)
- Page: open; no forum comments. AlSu07 lower bound c(log n)^3/loglog n; ABS21 upper 2^{2^{(loglog n)^{1/2+o(1)}}}.

## #667 (EFRS local density)
- Page: open. Forum: one comment, ho boon suan, 18 Apr 2026: monotone (nondecreasing) trivial; website claim c(p,C(p-1,2))<=1/2 wrong
  for p=2k>=6 (C_{2k}-free + Bondy-Simonovits gives >= 1-1/k); c(p,C(p-1,2)) <= 2p/(2p+1) via Erdos girth; c(p,C(p-2,2)+1) >= 1/2;
  c(4,2)=1/2; p=4 question reduces to: do {C3,C4}-free n-vertex graphs have alpha >= n^{1/2+eps}?
  (My own independent derivation agrees: c(4,3) = exponent of min alpha of girth-5 graphs.)

