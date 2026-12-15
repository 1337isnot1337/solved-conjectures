# Equal-gap path bands force projection atoms inside the fine clouds

> **Correction (2026-12-01).** All five computer-assisted exclusions in this note are withdrawn. The corrected path row makes all five capped relaxations numerically feasible with their stated allowances. The independent geometric degree-one reduction below is not affected. See [the rank-row audit](rank-row-audit.md).

**Erdős #217, issue #1188. Partial, computer-assisted obstruction.** This concerns the previously surviving equal-gap, triple-long-coincidence template. The medium lengths may genuinely repeat on both sides, as required by the [medium mixing result](four-cloud-equal-gap-mixing.md). But sufficiently diffuse clouds do not provide the degrees that this template needs.

Label the fine clouds $0,1$ and $2,3$ on their two coarse sides. As in the [path model](four-cloud-path-certificate.md), long lengths are supported on the path $02,03,12$ or on the remaining pair $13$, in separate bands. Internal fine-cloud lengths are short. Medium lengths may appear on **both** $01$ and $23$, but not on short or long pairs. Let $m=n/4$. Assume an unbounded sequence of crescents of this type, allowing $o(n)$ outliers. In each medium pair let the center separation be $`D_*`$ and let both fine-cloud radii be $`o(D_*)`$.

Normalize each fine cloud by its own radius after subtracting its center, and project onto the axis of its medium pair. Take simultaneous subsequential weak limits of these projected probability measures. Then:
- If the four sizes are within 0.5% of $m$, **all four** projected limits have an atom.
- If the sizes are within 2% of $m$, at least one of the medium pairs has atoms in **both** its clouds' projected limits.

The assertions refer to radii containing the good points in each cloud; discarding the $o(n)$ outliers does not change the mass estimates.

## From a diffuse projection to an almost matching band

Suppose the limit for cloud $j$ has no atoms, and let $i$ be its opposite endpoint in one medium pair. If two points in cloud $j$ are equidistant from a point of cloud $i$, their difference vector is perpendicular to the vector from their midpoint to that apex. As in the [projection estimate](two-cluster-transverse.md), their coordinate difference along the line of centers is at most $`2r_j(r_i+r_j)/D_*`$. Thus in normalized coordinates the two points lie in a shrinking diagonal strip. The fraction of unordered pairs in that strip tends to zero: for each fixed closed strip of positive width take the product-measure limit upper bound, then shrink the width. The diagonal of the limiting product measure has measure zero by atomlessness.

Each such base has at most two apices in the entire set, by no three collinear. Hence there are only $o(n^2)$ pinned isosceles triples with that base type and apices in cloud $i$. At each point of cloud $i$, and for each medium distance, remove all but one edge if its degree at that distance exceeds one. The number of deletions is bounded by the number of those triples because $(d-1)_+\le\binom d2$. This enforces degree at most one at every vertex of cloud $i$ on every medium rank. It does not require either medium band to be pure. Deleting edges for multiple capped clouds or outliers still costs $o(n^2)$. Discard ranks losing more than $m/10000$ edges exactly as in the earlier certificate.

## Exact certificates after merging medium bands

The [checker](path-band-check.py) takes the path model's rational relaxation, merges the medium categories into one matching category, and forbids degree patterns above one at specified endpoints of that category. All other constraints and loss allowances are unchanged. For a single capped endpoint there are two cases, by the symmetry exchanging $0$ with $2$ and $1$ with $3$. At deviations up to $1/200$ they are both infeasible. For one capped endpoint per pair there are three cases by the same symmetry; all are infeasible at deviation $1/50$. The cap is imposed only on the medium category, not on any short or long ranks.

Run `python3 -S path-band-check.py --medium` with [the bundled weights](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-crescent-configuration/path-medium-weights.txt) in the same directory. The five positive exact margins are checked in rational arithmetic with Python's standard library. The compressed text contains integer row weights only. For the first two cases the margins are $378990046133/128000000$ and $43899365681/16000000$; for the last three they are $736796890277/8000000$, $161177561619/2000000$, and $282936331699/4000000$. The preexisting separate-band certificate still passes in the default mode.

Thus a diffuse projected cloud (respectively, a diffuse projected cloud in each pair) would produce the forbidden capped relaxation. The proof does not cover the diagonal-matching long template: the merged-medium relaxation remained numerically feasible even capping all four medium endpoints with nominally equal sizes. Nor does it exclude projected atoms at finer scales. The full [Erdős #217](https://www.erdosproblems.com/217) remains open.
