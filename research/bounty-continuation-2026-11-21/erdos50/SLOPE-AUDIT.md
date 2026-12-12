# Erdős 50, source comparison and checks for the packing estimate

**Research only, 12 December 2026.** [The partial theorem](SLOPE-SETS.md)
bounds the packing measure of the set where the derivative could be
finite and positive. It also gives a uniform estimate for sets with
approximately constant positive slopes down to a finite resolution.
Even a singleton has zero measure for the gauge used here. The
[original question, `9, p. 171](https://www.ime.usp.br/~yoshi/resenhas/abstracts/Erdos.pdf#page=6)
requires excluding **every** such point or finding one. No such
resolution, award claim, independent review or Lean verification is
intended. [Continuation on issue 223](https://github.com/1337isnot1337/solved-conjectures/issues/223#issuecomment-7640175287).

## Dependencies and prior work

* The [earlier source audit](target-and-prior-audit.md) and
  [December update](SOURCES-DECEMBER.md) record the Schoenberg law,
  Erdős’s almost-everywhere result and the endpoint and local results
  of Toulmonde and Tenenbaum–Toulmonde. Here the interior change of
  variables multiplies the derivative by a positive factor.
* The [earlier prime-band theorem](PRIME-BANDS.md) by the preceding
  project worker supplies the prime summation and joint factorial
  moments. Its input is [Guth–Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2).
  At the lower end of the range used here, the length exponent is
  $`4/7`$, larger than $`17/30`$ by $`1/210`$. The proof of (3)
  explains the changes for moving centers, finite resolution, the
  different prime cutoff and a union of intervals. The calculation
  with the log of the selected product, its bound just before a
  recent selection, the subtracted quadratic and the summable
  estimate are the additional steps here.
* The [daily working report](https://erdosproblemaday.com/report/50)
  gives points where a Dini derivative is infinite.
  [ChironTheCentaur](https://github.com/ChironTheCentaur/rh-lab-erdos50)
  records pure singularity, finite product points and a residual set.
  [The dense-set work](https://github.com/yagiz-eymen/erdos50-lean4-proof)
  includes conditional conclusions. The
  [flat-transfer reduction](https://github.com/lefttosolve2/open-math-agents/pull/256208)
  leaves the main local comparison open.
  [JSP-000050](https://github.com/TheJustinSunPrize/awards/pull/3029)
  cites a file absent from the complete tree of the
  [cited commit](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e).
  The [JSP-000073 submission](https://github.com/TheJustinSunPrize/awards/pull/4467)
  has a different small-value statement.
* [Sehrawat, arXiv:2603.11196v18, `3](https://arxiv.org/abs/2603.11196v18)
  studies carriers and local dimensions for arithmetic laws.
  A set carrying the full probability measure and the exceptional
  points with finite positive derivative are different sets for this
  purpose. A zero-dimensional carrier does not imply the packing
  estimate for those exceptional points.

The bounded search used totient and Schoenberg distribution, Euler
ratio, derivative, Toulmonde, local dimensions, gauge measures, and
the formal and informal problem identifiers. It covered
[the forum](https://www.erdosproblems.com/forum/thread/50),
the original question, [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/50.lean),
personal and formal projects, Open Math Agents, the Omega and prize
trackers, Principia, Mathlib, the other listed AI indexes, arXiv,
DataCite including Valency, Semantic Scholar citing titles, Crossref,
Hexagon, Palomar, aiXiv, web and social indexes. Searches of both
branches, open and closed issues, PRs and the previous notes led
back to this directory. OpenAlex throttled searches, Ulam returned
404 and some indexes exposed only metadata. No matching bound or
full resolution surfaced. This does not establish priority.

## Self-review

1. The slope estimate is one-sided in each direction and uses the
   same slope on both sides at each given point. No uniform rate of
   differentiability is assumed on the set of all derivative points.
   A single small tolerance per slope range works for every fixed
   initial radius because all the rescaled averages eventually lie
   inside that radius. The final countable cover is taken after the
   estimate on compact sets.
2. The large cutoff and the window width differ by a factor $`t^2`$.
   This makes a new entry from outside the former neighborhood
   exponentially unlikely in $`t^2`$. It also ensures that the smallest
   required window is larger than the resolution limit in the slope
   hypothesis. Only total count moments of the prime law are used to
   control unbounded tests of recent selections.
3. The earlier prefix bound uses the exact probability of a prescribed
   pattern of divisors. It remains valid at a left limit just before a
   selected prime. If the first recent log is after the previous cutoff,
   the loss in the lower bound is at most $`q-1`$. The constant added
   in (8) cancels this first-order error, leaving a cost on the scale
   of $`(q-1)\log q`$. Simply ignoring all exiting paths could change
   the sign.
4. The unconditional variance calculation in (7) concerns only the
   **new** primes, independently of the past. The two uses of (6)
   condition on the same earlier event. The maximum of the quadratic
   in (7) is uniform even over very large values of the selected log
   product. Fix $q$ before controlling the errors.
5. Packing costs are summed over intervals of radii between successive
   $`R_{t_j}`$. Bounding each disjoint family by the length of the
   corresponding neighborhood avoids treating a sparse sequence of
   radii as if it were the full definition of packing measure.

Run `python3 -I -B check_slopes.py` in this directory. The standard-library
[checker](check_slopes.py) verifies the strict signs by rational bounds,
including an explicit admissible pair $`\kappa=667/500`$ and
$`q=(1+10^{-7})^{500}`$. It checks 510 centered quadratic identities
and 110,544 paths through a finite log grid. These include 67,572 paths
with an old first selection, 42,408 with a new first selection and 564
with a vacant recent interval. These are tests of the inequalities for
the earlier and later product and the cost at exit. The probability
bound on entry and the asymptotic theorem are proved analytically.
No computation is needed for the proof.
