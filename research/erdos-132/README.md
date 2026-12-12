# Erdős–Pach on rare distances

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1407) · [Original question](https://ems.press/content/serial-article-files/53597#page=65) · [Sources and scope](rate-sources.md)

A distance is rare if it occurs between at least one and at most $`n`$ unordered pairs among $`n`$ planar points.

**Candidate quantitative theorem.** [The proof](rate.md) gives at least $`c n^{1/32768}`$ rare distances for an absolute $`c>0`$ and sufficiently large $`n`$. The argument counts, across many distances at once, the edges left after repeatedly deleting vertices of degree at most one from each distance graph. A lift to three dimensions supplies a linear number of triples of reference points. Angular separation controls how often a triple can be used.

[Mehta](https://github.com/dwijm12/erdos-132/tree/83ad87b6d1ca47cb606b9518ca75f7042833d17f/part-2/lean) already proves that the number tends to infinity. The candidate adds a rate. It leaves open the proposed nearly linear growth and the assertion of two rare distances for every $`n\ge5`$. No Lean verification or independent review of the new argument is claimed.

The [earlier project work](https://github.com/1337isnot1337/solved-conjectures/issues/1138#issuecomment-7401762769) in this directory concerns the all-orders question and special geometric restrictions.

## All orders under a condition on the two longest lengths

The [middle-distance theorem](middle-distances.md) supplies two rare lengths for every order above four under a ratio and incidence condition. It bounds the total multiplicity excess over an interval of lengths when there are exceptional points. The [minimum-separation theorem](middle-separation.md) removes the leaf restriction outside an explicit range, with no assumption on the ratio of the two largest lengths. [Source comparison and exact checks](middle-audit.md).

The [shorter-pair theorem](shorter-pair.md) enlarges the interval to all $d$ with $d(1-d)\ge\Delta^2-1$, where $\Delta$ is the diameter after normalizing the second-largest distance to one. It improves the ratio threshold to $\Delta\le\sqrt{11}/3$. For a counterexample with every point active the minimum separation must then be below the lower endpoint of the interval, even with leaves.
