# Review of the density estimate

27 December 2026. Research checkpoint for [the upper gaps question](https://github.com/1337isnot1337/solved-conjectures/issues/1759). The written proof in `residual-limits.md` has Git blob `6e0efcaf502b4ecbe899f8046e8b2b1479afae8a` and SHA-256 `422221ef87855403ca4ce76c21320e4245b8e0901c5fead2571e262e7c4f8a3b`.

## Scope and sources

[Akiyama and Komornik, Section 7, Question (2)](https://arxiv.org/pdf/1103.4508v1#page=14) and [Feng, p. 183](https://ems.press/content/serial-article-files/32096?nt=1#page=3) ask for upper gaps tending to zero for all non-Pisot bases below the golden ratio. [Dajani and Jiang, Conjecture 1.2](https://arxiv.org/pdf/1703.02172#page=3) discuss the obstruction from points without universal expansions. [Sidorov, Theorem 1.4](https://arxiv.org/pdf/math/0209247#page=3) concerns almost every point for each fixed base. [Baker, Section 2](https://arxiv.org/pdf/1212.1349v2#page=4) relates all-depth unions of reachable sets to universal expansions. The [earlier results here](https://github.com/1337isnot1337/solved-conjectures/blob/31821b550975a3a122f77017c58a57c3ac3f4ed9/results/komornik-upper-gaps/README.md) include vanishing gaps on restricted families of bases and universal expansions for every interior point without exact overlaps.

The new estimate concerns the fraction of individual depths at which the whole remainder interval is approximated. It is uniform on compact interior sets and over the location of the block of depths. The proof uses the earlier branching, translation and covering arguments. It replaces a single invariant set by a stationary sequence of sets, charges failed splits along each tree path to distinct future times, and averages logarithms before computing the growth rate. The Hausdorff dimension estimate for parameters is the standard analytic separation argument, included for clarity. Searches for the original problem, upper gaps, non-Pisot spectra, universal expansions, prescribed prefix lengths, random beta transformations, exponential separation and uniform density of beta orbits located no previous proof of this uniform statement. This is a literature check with the sources found, not a certification of priority.

## Mathematical checks

Two independent agent readers checked the exact proof above. Both found no mathematical objection.

* The first checked closedness of the trajectory space, the direction of the weak-limit inequality, the absorbing full interval, the depths charged during pruning, the inverse interval inside the span of a chain, reversal in the height argument, scaling of the pieces and the order of the choices of constants. This reader also checked the dimension estimate and the resultant bound, taking the earlier conjugate restrictions as a dependency.
* The second checked the original question, the use of the single-address hypothesis in [the conjugate argument](https://github.com/1337isnot1337/solved-conjectures/blob/3bda05c8eb92e4a735640f188226665d488d476e/research/komornik-upper-gaps/conjugates.md), local choices and padding to a common length, distinctness by the first different block, the analytic sublevel covers and the stationary proof including pruning and translation.

In particular a split $`L`$ is charged at most once on a path for its time index, even though the same index can occur elsewhere in the tree. The missing interval length $`a`$ is chosen only after fixing the permitted probability of failure. The loss per surviving split may be very small, yet stays fixed as $`k`$ grows. The closed event in the limit argument only needs a positive frequency of failures in a sequence of arbitrarily long blocks.

The review is of the written argument. No computational experiment, Lean verification, external referee report or independent priority review is claimed. An infinite sequence of isolated exceptional depths is compatible with the estimate. The upper-gap problem remains open.
