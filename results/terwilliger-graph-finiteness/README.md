# Degree and girth in Terwilliger’s finiteness conjecture

Let $`G`$ be a connected simple graph of maximum degree $`k`$ and girth $`2s-1`$ or $`2s`$. Suppose that for every ordered pair at distance $`s`$ there are $`c`$ steps from the first vertex toward the second, and at distance $`s-1`$ there are $`a`$ steps staying at that distance. [Terwilliger conjectured](https://arxiv.org/pdf/2610.36620v2#page=6) that $`c\gt1`$ implies finiteness. The following **partial results** give bounded diameter for fixed parameters. The [general problem](https://github.com/1337isnot1337/solved-conjectures/issues/1666) remains open.

## Across girths

**24 December update.** [Kaizhe Chen, version 3, Theorem 1.11](https://arxiv.org/pdf/2610.36620v3#page=6), proves finiteness for every $`s>2`$ and $`c>2`$, including the entire $`(4,3)`$ case. Chen credits the project’s [case of seven common neighbors](https://arxiv.org/pdf/2610.36620v3#page=4) and [removal of the degree restriction for $`c=2,a=3`$](https://arxiv.org/pdf/2610.36620v3#page=6). He describes the [influence of our partial results on the $`(4,3)`$ proof](https://arxiv.org/pdf/2610.36620v3#page=41). The numbered references below to his earlier results use version 2.

* **Amenable graphs.** For every $`s\ge3,c\gt1`$ we [prove a uniform spectral gap](GAP.md) at fixed parameters. An infinite graph in this range must have positive edge expansion. Counting [two lengths of short cycles](CYCLES.md) gives a Hilbert space inequality and a [property (T) consequence](GAP.md#3-short-cycles-and-group-actions) for finite graphs after filling these cycles.
* **Two steps toward the other vertex.** For $`c=2,a=3`$ we prove finiteness for every $`s,k`$, removing the restriction $`k\ge10^8`$ in [Chen’s Theorem 1.11](https://arxiv.org/pdf/2610.36620v2#page=6). The [proof](TWO.md) also treats $`s=2,c=2,a=4`$.
* **Degree in terms of girth.** For every $`c\gt1`$ the [scale bounds](SCALES.md) suffice when $`k\le2s^2+1`$ for even $`s`$ or $`s=3`$, and when $`k\le3s^2/2+1`$ for odd $`s\ge5`$. For $`c=2`$, finiteness also follows for every $`k`$ if $`a\le2s-3`$ at even $`s\ge4`$, or $`11a\le8s-11`$ at odd $`s\ge5`$. In particular, every fixed $`a`$ works for all sufficiently large $`s`$, uniformly in the degree.
* **Four steps and three choices.** The pair $`(s,c)=(4,3)`$ was exceptional in [version 2 of Chen’s Theorem 1.10](https://arxiv.org/pdf/2610.36620v2#page=6). We [prove finiteness](FOUR.md) if $`(a-3)^2\le8(k-1)`$ or $`k\le770`$.

The degree and girth proofs test [harmonic functions on a limit graph](HARMONIC.md) by counting paths from an arbitrary root. A comparison of path variances uses the first half of the distance layers and, at [odd scale](ODD.md), part of the next layer. Run `python3 check_scales.py` for the [finite comparisons](FOUR.md) used in the degree bounds. The supplementary check for the cycle averages is `python3 check_cycles.py`.

## Common neighbors at distance two

At $`s=2`$ the counts are $`L=a`$ common neighbors for an adjacent pair and $`\mu=c`$ for a pair at distance two.

* **Seven.** If $`\mu=7`$, the graph is finite for every $`k,L`$. The [proof and diameter bound](PROOF.md) use an essential [integer comparison](CERTIFICATE.md). Starting at an edge in no large clique, the proof counts four-cycles twice, weighting the lower count by the sizes of the cliques encountered. Together with [Chen’s Theorem 1.5](https://arxiv.org/pdf/2610.36620v2#page=4), this gives finiteness for $`\mu\ge7`$.
* **Six.** If $`\mu=6`$, the graph is finite for every sufficiently large $`k`$, uniformly in $`L`$. The [proof](SIX.md) leaves only finitely many possible exceptional pairs $`(k,L)`$, without specifying a cutoff. It labels each neighbor outside a maximal clique by the set of points that it sees there. The [comparison of label sizes](LABELS.md) leaves one equality pattern, which the lower-order terms exclude. The [neighborhood partition argument](SIX.md#1-a-partition-of-a-neighborhood) also gives a sufficient condition for $`\mu=4`$.

For seven, [compile and run the C++17 checker](CERTIFICATE.md#4-reproduction). For six, run `python3 check_six.py` to check scalar inequalities and counting identities on small halved cubes.

[Sources, scope and self-audit](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1666). No Lean formalization, independent mathematical review or refereeing.
