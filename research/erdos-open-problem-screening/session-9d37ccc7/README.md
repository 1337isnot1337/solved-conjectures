# Session 9d37ccc7 screening record (2026-11-28)

On 2026-11-28, ten screening agents read 109 numbered Erdős problems. For each problem they read the statement, the site's remarks, the forum thread and the formal-conjectures docstring, then ran a literature search. Each group then tried its most tractable problem. The per-problem verdicts for the 78 problems that were not already reserved are rows in [`../verdicts.tsv`](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-open-problem-screening/verdicts.tsv). This page keeps the analysis behind each group's best candidate, which does not fit in a one-line verdict.

None of these is a resolution. Everything below is unreviewed working analysis. "Proved" means sketched by a screening agent; nobody has checked these arguments independently.

## Where unrecorded resolutions were found

Several problems marked open in the status database already have public answers, often AI-assisted and Lean-checked. They turned up in these places:

- the formal-conjectures docstrings;
- the [Palomar registry](https://data.palomar-registry.org/api/v1/results?q=Erdos%20173) search API;
- pull requests on `TheJustinSunPrize/awards` (catalogue ids JSP-xxxxxx);
- ulam.ai research notes;
- personal GitHub Lean repositories linked from forum posts.

Examples: #173, #279, #332, #514, #524, #620, #691, #836, #870, #953, #956, #995, #1201.

## Best-candidate analyses

- **#954 (Rosen's sequence; reserved in issue 1152).**
  - An exact simulation to $`10^9`$ gives $`\max E(x)/\sqrt x`$ of 4.8, 5.9 and 7.5 at $`x\approx 9.5\cdot10^7`$, $`3.9\cdot10^8`$ and $`8.9\cdot10^8`$. This suggests the answer to the $`x^{1/4+o(1)}`$ question is no.
  - Exact facts: the elements form a sum-free set, $`E\ge0`$, and $`E(a_m-1)=E(a_m)=0`$. There is also a self-sum lemma: $`L`$ elements in $`[b,b+H)`$ force $`E(2b+2H)\ge L(L+1)/2-2H`$.
  - Scripts: `scripts/p954_rosen.py`, `scripts/p954_profile.py`.
- **#1004 (distinct totients in windows).**
  - Structured collision families explain 99.3% of collisions at shifts up to 12. The main family is $`\varphi(h(2q-1))=\varphi(2hq)`$ for prime pairs $`(q,2q-1)`$.
  - A Cramér-type model predicts a longest collision-free run of $`\asymp(\log x)^3/\log\log x`$. A C sieve to $`3\cdot10^8`$ finds $`R/(\log N)^3`$ between 0.073 and 0.092.
  - So the expected answer is yes for $`c<3`$ and no for $`c>3`$. Both directions are out of reach.
  - Script: `scripts/p1004_phirun.c`.
- **#409 (iterating $`\varphi(n)+1`$).**
  - Sketch: almost all primes have finite basins. An odd composite child $`c`$ with $`\varphi(c)=p-1`$ has $`\omega(c)\le v_2(p-1)`$, and a two-form upper-bound sieve handles each fixed $`\omega`$. This extends ankit's forum result for $`p\equiv3\pmod 4`$.
  - The full problem behaves like a near-critical branching process, similar to Collatz.
  - Scripts: `scripts/p409_*.py`.
- **#400 ($`g_k(n)`$ for factorial products).**
  - Binary, ternary and base-5 digit large-deviation costs at $`\lambda=1`$ total about 0.63 < 1. Under a heuristic that the bases behave independently, this supports $`c_2=1/\log 2`$.
  - The obstacle is a joint two-base digit statement on a set of dimension about 1/2.
  - Script: `scripts/p400_large_deviation.py`.
- **#663 and #1181 (least prime not dividing a product of consecutive integers).**
  - Even $`k=2`$ implies that only finitely many primorials are products of two consecutive integers, a Brocard-type problem.
  - Meet-in-the-middle CRT data match Tao's random heuristic.
  - Scripts: `scripts/p663_*.py`.
- **#670 (separated distances in the plane).**
  - Any argument that only counts distance densities is capped at $`2/\pi`$ times the conjectured $`n^2`$ (a uniform semicircle has $`\mathop{\mathrm{ess\,sup}} f=4/\pi`$). A proof therefore needs Sidon-type rigidity.
  - Script: `scripts/p670_density.py`.
- **#939, case $`r=5`$.**
  - Identities of the shape $`G_1^5\pm G_2^5=`$ binomial are impossible for forms of degree 1 and 2, and for rotation-symmetric ansätze (Mason–Stothers).
  - Script: `scripts/p939_mobius.py`.
- **#879, part I.**
  - Under RH, the construction with primes plus $`q\,p_q`$ gives $`G(n)>H(n)-n^{5/4+o(1)}`$.
  - The conjectured $`n^{1+o(1)}`$ needs square-root equidistribution of primes in short intervals near $`\sqrt n`$.
- **#1060.**
  - $`k\sigma(k)`$ is injective on squarefree $`k`$ (forum: Kominers, Marinov, Gyulev), so the multiplicative gadget construction needs distinct powerful parts.
  - A collision census to $`2\cdot10^6`$ has maximal multiplicity 5.
  - Script: `scripts/p1060_collisions.py`.
- **#425 and #460.** These were reserved in issues 1163 and 1164. See [`../../erdos-425-rfold-products/`](../../erdos-425-rfold-products/) and [`../../erdos-460-restricted-sums/`](../../erdos-460-restricted-sums/).

## Tooling note

The forum extractor first used in this session paired each post's author and date with the wrong body, because the body precedes the meta block in the page HTML. `scripts/forum_extract.py` is the corrected parser. Run it with `python3 -I` on a saved thread page.
