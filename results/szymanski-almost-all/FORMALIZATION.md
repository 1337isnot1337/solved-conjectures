# Lean formalization

Modules are in `lean/Conjectures/SzymanskiAlmostAll/`. The final statements are in
[Main.lean](../../lean/Conjectures/SzymanskiAlmostAll/Main.lean). The mathematics is the
repository's [written proof](PROOF.md). Szymanski posed the conjecture; the two-phase routing
through a random intermediate vertex goes back to Valiant and Brebner. Gu and Tamaki's
half-routing theorem is neither used nor formalized.

The Lean proof replaces the continuous-time random packing of the written proof by a finite
discrete-time Markov chain with a small time step, so it needs no continuous-time process.

## Formalized

All in the namespace `SzymanskiRouting`. The cube has the subsets of the coordinates as vertices,
adjacent when they differ in one coordinate. A `Routing` gives some requests a simple path of
length at most $`4n/3`$, with no directed edge used twice.

- `almost_every_request`: there is an absolute constant $`C`$ such that for every $`n \ge 1`$ and
  every permutation some finite distribution on routings serves each request with probability at
  least $`1-Cn^{-1/1000000}`$.
- `Serves.exists_weighted`: from such a distribution, one routing serves the same fraction of any
  nonnegative request weights.
- `almost_every_request_card`: one routing serves at least $`(1-Cn^{-1/1000000})2^n`$ requests.
- `almost_every_partial_request`: the weighted statement for partial permutations.

## Not formalized

- Szymanski's conjecture, that all requests can be routed together, which remains open.
- The side notes: [endpoint-switch limit](ENDPOINT-SWITCH.md),
  [residual rematching](RESIDUAL-REMATCHING.md), [exchange distance](EXCHANGE-DISTORTION.md),
  [antipodal repair](ANTIPODAL-REPAIR.md), [four-start routing](FOUR-START.md) with its
  certificates, and [repetition cosets](REPETITION-COSETS.md).

A statement of the conjecture itself (no proof of the results above) is in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/pull/9450).

An agent reviewed the statements adversarially against the written proof; this is not independent human review.
