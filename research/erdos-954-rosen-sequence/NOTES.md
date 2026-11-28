# Erdős #954 (Rosen's greedy sequence) — working notes

## Convention check (done)
- a_0=0, a_1=1; a_{k+1} = least n with #{(i,j): 0<=i<=j<=k, j>=1, a_i+a_j<=n} < n.
- Hand check: k=1 gives 3, k=2 gives 5, k=3 gives 9 — matches 0,1,3,5,9,13,17,24,...
- R(x) = A(x) + B(x), A = #{k>=1: a_k<=x} (zero-pairs), B = positive pairs i<=j.
- D(x) := R(x) - x >= 0 for all x, D(a_m) = 0, r(a_m) = 1 (a_m is not a positive-pair sum),
  D(a_{m+1}-1) = 0, and inside a gap D(x) <= a_{m+1}-1-x (so D <= gap length).
  Hence R(x) <= (1+o(1))x  <=  a_{m+1}/a_m -> 1.
- Generating function: with F(z) = sum_{k>=0} z^{a_k}, g(z) = sum_x D(x) z^x,
  F(z)^2 + F(z^2) = 2/(1-z) + 2(1-z) g(z).

## Phase 1: prior-resolution check (2026-11-28)
- erdosproblems.com/954: OPEN, 0 proof claims; page last edited 25 Jan 2026.
  Forum thread (3 comments): Chojecki (23 Jan 2026) disproved the OLD formulation
  without a_0 (there F(a_m)=a_m-m, error m ~ sqrt(x)); Bloom fixed the statement to
  include a_0 (current version). Kalogeropoulos submitted OEIS A390642.
- teorth/erdosproblems problems.yaml: state "open" (last_update 2025-08-31), formalized yes.
- OEIS A390642: 55 terms, b-file to n=1200, conjecture a(n) ~ (pi/8) n^2. No resolution.
- formal-conjectures ErdosProblems/954.lean: `erdos_954` (research open) and
  `erdos_954.variants.upper` (R(x) <= (1+eps)x eventually; research open).
- arXiv API (several queries: "Erdos problem 954", Rosen+Erdos+sequence, A390642,
  Erdos-Fuchs+greedy): nothing relevant (only general Erdős–Fuchs papers).
- Semantic Scholar: rate-limited (429) at time of check.
- GitHub:
  * 1337isnot1337/solved-conjectures #1152 = the coordinator's own reservation issue.
  * erdosproblemaday.com/report/954 (Patrick White + Claude, 28 Jul 2026): PARTIAL only.
    Proves regulator identity A(x) = max_{t<=x}(t - B(t)), D = H* - H, a_n <= n(n+1)/2,
    a_{n+1} >= a_n + 2; exhaustive computation to 1e8 (max D = 46462).
  * bitterlemma/erdos-954 (created 2026-08-18): computation to 1e10, no claim.
    sup D to 1e10 = 1,770,319; longest void ~4.7e7 at a_m ~ 8.06e9.
  * cubres/erdos-954-computations (created 2026-09-09, releases v1.0-v1.2 dated
    2026-09-09/10): audited computation to 1e14 (15,956,975 terms).
    max D(x) on [1,1e14] = 7,374,280,256 (~x^0.70); D(1e14) = 2.41e9;
    longest completed gap = 2.997e11 (between 9.745e13 and 9.775e13). No proof claim.
  * grandchallenge/MATH-PROGRAMME issue #2225: "source and bounded research design" (no result).
- Verdict of Phase 1: NO prior resolution or proof claim found. Prior art = computations
  (strongly suggesting the answer is NO: D grows like x^{0.7-0.9}, far above x^{1/4})
  and the elementary identities above.

## Heuristics so far
- a_k ~ c k^2 with c = pi/8 forced by R(x) ~ x (wedge area).
- Average gap ~ 1.25 sqrt(x). D over a gap starts and ends at 0.
- Data (cubres) indicate macroscopic irregularity: long voids of length ~x^{0.8-0.9}
  during which old pair-sums have density ~1.05; D_max/x decreases slowly (2e-4 at 1e10,
  7.6e-5 at 1e14). So R(x) <= (1+o(1))x looks true numerically, x^{1/4} looks false.

## Next
- Own generator (C, segmented histogram + jump) to ~1e10-1e11; compare with the
  published values above.
- Theory: look for a rigorous lower bound D(x) >= x^{1/4+delta} i.o. (would answer NO)
  or for R(x) <= (1+o(1))x.
