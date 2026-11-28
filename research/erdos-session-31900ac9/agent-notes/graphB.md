# graphB notes (Erdős #1035 main; #576, #627 screen) — 2026-11-28

## Status evidence

### #1035 (spanning Q_n, min degree > (1-c)2^n)
- Page (cached screen/pages/1035.html): statement as in brief; follow-ups: smallest m > 2^n with δ > (1-c)2^n forcing Q_n;
  which u_n s.t. δ > 2^n - u_n forces Q_n. "See also [576]".
- formal-conjectures 1035.lean: `research open`; statement ∀ n, ∀ G on Fin (2^n), (∀ v, deg v > (1-c)2^n) → hypercube n ⊆ G.
  Note: for 2^n ≤ 1/c the hypothesis is unsatisfiable (deg ≤ 2^n - 1 ≤ (1-c)2^n), so small n are vacuous.
- Forum thread (curl, 2026-11-28): 6 comments, all 14 Sep 2025:
  * Zach Hunter: #181 more relevant; naive DRC gives ≈ 2^n (1-c)^{-n} vertices suffice; Tikhomirov's arguments give 2^n(1-c')^{-n}.
  * Hunter: "blow-up case" clear: Dirac Hamilton cycle C in H_0 with δ > m_0/2, homomorphism layer i -> v_{i mod m_0}.
  * Hunter: "maybe by an appropriately quantified blow-up lemma, we can get (1+o(1))2^n in general?"
  * Bloom asks; Hunter explains blow-up lemma; "bounds usually poor ... since bipartite and pathwidth ... could fathom it working
    (at least nearly spanning)". No theorem cited. No proof claims.

