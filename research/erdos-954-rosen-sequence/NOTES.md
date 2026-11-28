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

## Computation (own, independent)
- `src/gen.c` (exact segmented-histogram generator; `gcc -O3 -march=native -o gen src/gen.c`;
  `./gen X prefix [W]` writes prefix.terms (uint64) and prefix.gaps (start,len,maxD,argmax-start)).
  1e8 in 0.45 s, 1e10 in 36 s, 1e12 about 1 h (single core).
- Reproduces EVERY published value: erdosproblemaday table to 1e8 (incl. maxD 46462 at 94555728,
  SHA-256 07a12f9f... of the term list), bitterlemma 1e10 (159451 terms, last 9973222397,
  maxD 1770319, max r = 23). My 1e10 term list = prefix of the cubres 1e14 list (byte-identical).
- Own run: maxD to 1e11 = 13,354,761 (at 86,587,387,345). cubres audit: maxD to 1e12 = 101,328,126,
  to 1e14 = 7,374,280,256.
- Running maxima of D: 1e8: 4.6e4, 1e10: 1.77e6, 1e12: 1.01e8, 1e14: 7.37e9, i.e. growth like
  x^0.88 (1e10 to 1e12) and x^0.93 (1e12 to 1e14). The conjecture asks for x^{1/4+o(1)}.
- Gap structure (to 1e10): mean gap/sqrt(x) = 1.2533 = sqrt(pi/2) as predicted, but the
  fraction of the line covered by gaps longer than 100 sqrt(x) rises to 92% at 2^33. The
  terms are extremely clustered, with long voids of length ~x^0.88.
- `src/abel.py`: Abel mean of D from the TERM LIST ALONE, via the identity
  Q(s) = F(e^-s)^2 + F(e^-2s) - 2/(1-e^-s) = 2(1-e^-s) sum D(x) e^-sx (Lemma 1(f)).
  Mean D at scale X: 1e6: 378, 1e8: 1.2e4, 1e10: 6.1e5, 1e12: 3.6e7 (local slope 0.85-0.94;
  meanD/sqrt(X) = 0.38, 1.2, 6.1, 36). Run: `python3 -I src/abel.py cubres1e14.terms`.
- v(s) = F(e^-s) - sqrt(2/s): -0.09, 0.51, 3.97, 25.2 at s = 1e-6, 1e-8, 1e-10, 1e-12.
  The conjecture (any theta<1/2) forces v(s) -> -sqrt(2)/4 = -0.354 (Theorem C in PROOF.md).
- `src/conv.py` converts the downloaded cubres csv.gz (kept in dl_cubres/, untrusted) to binary.

## Results proved (PROOF.md)
- Lemma 1: basic identities; the positive part is SUM-FREE (r(a_n) = 1); window identity
  #sums in (a_p, a_q] = a_q - a_p; D(x) <= a_{m+1}-1-x; generating-function identity.
- Lemma 3 (local density): any run of consecutive terms inside [y,2y] spanning length l has
  <= 4 sqrt(l) + 4 terms (halving induction on the window inequality). Data max: 0.78 sqrt(l).
- Theorem A: sqrt(2x) - 3/2 < A(x) <= 3 sqrt(2) sqrt(x) + 4; (n-4)^2/18 <= a_n <= n(n+1)/2;
  x <= R(x) <= 9x + O(sqrt x).
- Theorem B: R(x) <= (1+o(1))x  <=>  a_n ~ (pi/8) n^2  <=>  a_{n+1}/a_n -> 1  <=>  F(e^-s) ~ sqrt(2/s)
  (Karamata). So the OEIS conjecture equals the Erdős–Rosen weak question (formal-conjectures
  `variants.upper`).
- Theorem C: if D(x) = O(x^theta) with theta < 1/2, then v(s) = -sqrt(2)/4 + O(s^{1/2-theta}).
  Hence limsup v(s) > -sqrt(2)/4 would give answer NO. Finite data give rigorous LOWER bounds
  on v(s) at each fixed s (omitted terms are positive), but only at finitely many s. Not a proof.

## Ideas tried that did not close
- Erdős–Fuchs/Newman with the diagonal term: the F(z^2) term cancels the leading Newman lower
  bound. It gives at best the classical x^{1/4} order, not a power gain.
- Positivity (Fourier) attempt to show uniqueness of the scaling-limit problem (LP): mu >= 0,
  Phi(l) = (1/2) mu*mu[0,l] >= l, with equality on supp mu (limits of T^{-1/2} sum delta_{a_k/T}
  satisfy LP by Lemma 3 and compactness). Uniqueness of LP (mu = sqrt(2/(pi l)) dl) would give
  R ~ x. Tried pairing E = Phi - l against mu - mu_0. The kernel Re[(mu^+mu0^)(w)/w] is not
  positive (fails for |arg w| > pi/3). No proof.
- Sum-freeness is equivalent to D(a_k - 1) = 0 and adds nothing beyond Lemma 1.
- Heuristic mechanism for large D: each new term gives a "push" A(t) ~ 1.6 sqrt(t) of extra
  sums for t steps (a memory kernel of order 1/2). A deficit of old sums produces a dense
  cluster (<= 4 sqrt(l) terms by Lemma 3). The cluster's long-memory pushes then produce an
  excess, hence a void, hence a later deficit, and so on. The relative amplitude decays only
  slowly (D/x ~ x^-0.1 at the maxima), which is consistent with D ~ x^{0.8-0.9}.

## Status
PARTIAL. The numerics strongly indicate the answer is NO (D is typically about x^{0.8}). No
rigorous disproof or proof.
- Cross-check: my 1e12 run, still running in the background (run1e12.log/.gaps), matches the cubres
  term list exactly through 945,920 terms (up to 3.5e11) as of 2026-11-28.
- Open directions: (1) a persistence lemma that keeps v(s) above -sqrt(2)/4 at all small s would
  answer NO via Theorem C; (2) uniqueness for the limit problem LP would give R ~ x via Theorem B.
