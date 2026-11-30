# Saturated cross palettes between two shrinking clusters

Partial result for the [Erdős–Davies conjecture (#657)](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This examines the two-site geometry not addressed by the [strip reservoir argument](strip-atomic-and-chain.md).

Let P and Q be disjoint subsets in a diameter-one isosceles-free set, each of size m+o(m), with m→∞. Their diameters t_P,t_Q tend to zero, with no restriction on their ratio. Their centroids are separated by at least a fixed positive constant. Suppose the number of exact cross distances is m+o(m). Use centroid coordinates a=p−centroid(P), b=q−centroid(Q), and let w point from the first centroid to the second. Write e=w/|w| and choose a common transverse unit direction f.

**Theorem.** The range of the squared cross lengths is O(t_P t_Q). After scaling each cluster by its own diameter, all longitudinal components along e are o(1), and the centered cross squared-length matrix, divided by t_P t_Q, is uniformly
~~~text
−2 ((a·f)/t_P) ((b·f)/t_Q) + o(1).
~~~
If the normalized transverse second moment of either cluster stays bounded away from zero, then both clusters split into two equal-sized packets, centered in their scaled coordinates at ±f/2 up to o(1). Each packet has diameter o(t_P) or o(t_Q), respectively, and each of the four packet cross palettes is again near saturated at size m/2+o(m). On any subsequence where the normalized empirical limits exist in the moving coordinates, the other possibility is that both scaled empirical limits are point masses at zero.

## 1. Center both row and column coordinates exactly

Let L be the set of squared cross labels, let D be its range, and let M be the average of all squared cross lengths. Squaring does not change the label count. Each row or column has distinct exact labels and misses o(m) labels from L. Its average therefore differs from the average of L by o(D), uniformly: write the latter average as a convex combination of the kept and missing averages. Consequently every row and column average differs from M by o(D). Their uniform laws on L also differ pairwise in total variation by o(1).

Expanding the square and using the exact zero centroid means gives
~~~text
|w+b−a|² − M
 = F(a) + G(b) − 2a·b,
F(a) = −2w·a + |a|² − mean_P |a|²,
G(b) =  2w·b + |b|² − mean_Q |b|².
~~~
The functions F and G are the row and column mean deviations, respectively. Thus their uniform bounds are o(D). Since |a|≤t_P and |b|≤t_Q, the full matrix range satisfies D≤o(D)+8t_P t_Q. Absorb the first term. This use of both means improves the scale from a maximum diameter to the product of the two diameters. It also implies
~~~text
sup_P |a·e| ≤ O(t_P²) + o(t_P t_Q),
sup_Q |b·e| ≤ O(t_Q²) + o(t_P t_Q),
~~~
because |w| is bounded below. Dividing by the respective diameters makes both bounds o(1). Substitution now yields the stated transverse product model uniformly.

## 2. Moment comparison and the sign packets

Write X=(a·f)/t_P and Y=(b·f)/t_Q. They are bounded in absolute value by one and each has mean exactly zero. The oscillation of X and of Y tends to one, since their respective normalized sets have diameter one and longitudinal width o(1).

The rescaled exact rows have bounded range and pairwise total variation o(1). Their second moments therefore differ by o(1) uniformly. By the model, the second moment of the row at p is 4X(p)² mean_Q(Y²)+o(1); the column formula interchanges X and Y. If the mean of Y² is bounded below, all X(p)² have oscillation o(1). The diameter condition then forces all |X(p)|=1/2+o(1): if there were only one sign, their oscillation would vanish; if both occur the oscillation is twice their common limiting absolute value. Thus the mean of X² tends to 1/4. The column formula then gives all |Y(q)|=1/2+o(1), too. The same proof works starting with X. Zero mean implies each packet has m/2+o(m) vertices. In particular if one variance fails to tend to zero but the other does along a subsequence, selecting a further subsequence with the first bounded below gives a contradiction. This gives the stated empirical-limit dichotomy.

## 3. Palette saturation persists on each packet pair

The product model separates the exact cross palette into two disjoint bands in the rescaled squared coordinate: one near −1/2 from equal signs, and one near +1/2 from opposite signs. A single pin in either cluster has m/2+o(m) neighbors of each sign with distinct labels. Each band therefore has at least m/2−o(m) labels. Their total is m+o(m), so each has m/2+o(m). The cross palette of any packet pair lies within a single band and contains at least the other packet's size at any pin; it has m/2+o(m) labels as claimed.

**Remaining gap.** In the zero-variance alternative, exceptional points can define the diameters while almost all points collapse at a smaller scale. In the two-packet alternative, the packet pairs are still separated by a macroscopic baseline across the original two clusters, so the analysis can be repeated if another normalized second moment stays positive. Any fixed number of binary splits is compatible with a linear cross palette. This does not prove a contradiction without an additional scale or a third, nonparallel constraint. It is not a solution to #657.

The [checker](verify_two_cluster_centering.py) tests the exact centering identity, the omission error and a finite sign-band color model. It is not used in the proof.
