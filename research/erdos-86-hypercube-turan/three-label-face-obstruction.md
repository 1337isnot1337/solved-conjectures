# Three endpoint labels and stationary face counts

This note records a failure of a local upper-bound route. It concerns arbitrary vertex labels in $`\{0,1,2\}`$ and one common rule for retaining edges based on the labels from the lower endpoint to the upper endpoint. This differs from the [bounded-degree model](polynomial-labels.md), where the label function also has an algebraic representation.

Consider the common rule retaining exactly the directed label pairs $(0,1)$, $(0,2)$, $(1,0)$ and $(1,1)$. Suppose we use only two conditions on a limiting distribution of randomly sampled, coordinate-permutation-symmetrized 3-cubes.

1. Each cube's retained edges form a square-free graph.
2. For each labeled square type, the expected number of that type in the three zero-side faces equals the expected number in the three one-side faces. A type records its bottom label, the unordered pair of middle labels and its top label.

The second condition is necessary. Fix the two directions of a randomly chosen square in $Q_n$. In a uniform assignment of the other $n-2$ bits, the difference between the fractions of zero and one bits has mean absolute value at most $1/\sqrt{n-2}$. Sampling a uniform third coordinate as the fixed side of a 3-cube therefore changes the zero-side and one-side type probabilities by a term tending to zero. This applies to any indicator of a labeled square type.

These two conditions do not force a half-density bound. Take the following three labelings of the 3-cube, with vertex labels in binary numerical order from 0 through 7. Each labeling may be averaged over the six permutations of its coordinates.

| Vertex labels | Probability | Retained edges |
| --- | ---: | ---: |
| `01122110` | 1/4 | 7 |
| `10122101` | 1/2 | 7 |
| `20111102` | 1/4 | 7 |

Each cube is square-free under the common rule. With respective integer weights 1, 2 and 1, the multiset of types in either side position has multiplicity 1 for $(0,1,1,2)$ and $(2,1,1,0)$, and multiplicity 2 for $(0,1,2,1)$, $(1,0,1,2)$, $(1,0,2,1)$, $(1,1,2,0)$ and $(2,0,1,1)$. Each tuple puts the two middle labels in ascending order. Direct enumeration verified the square condition, edge counts and matching multisets using exact integers. The expected density is $7/12$.

## A constraint that excludes this distribution

For a root vertex $x$, coordinate directions have six types according to the bit of $x$ in the direction and the label of the neighbor reached by that direction. Let $P_x$ be the vector of proportions of the six types. The normalized two-neighbor type matrix rooted at label $a$ is, up to an error tending to zero, the expectation of $P_xP_x^{\mathsf T}$ over uniformly sampled roots with label $a$, weighted by the probability of that label. In fact, sampling with replacement gives the matrix exactly, and replacing it with distinct directions changes the probabilities by at most $1/n$. This proves positive semidefiniteness in the limit.

In the example, the upward-upward submatrix rooted at label zero has a positive entry for the pair of neighbor labels one and two, from type $(0,1,2,1)$. It has zero diagonal for two upward neighbors of label two. This violates the positive semidefinite constraint. The example thus identifies a gap in a linear face-balance relaxation. It supplies no construction in large dimensions. The resulting proof question is whether the rooted moment constraints, supplemented by extension constraints on overlapping faces, can force density one half for each common rule on three labels.

## Balance and rooted pair mixtures together

For this same rule, even the exact nonnegative mixture condition for rooted pairs fails to force density one half. The [rational certificate](rooted-pair-certificate.json) gives 37 labeled cubes with total weight one. All are square-free, the zero-side and one-side square distributions match, and the density is $4321104/8621539\approx 0.501199$.

For each root label the certificate gives a nonnegative sum of outer products for the rooted matrix. Each six-entry vector has nonnegative integer entries, with the first three and last three entries both summing to four. Dividing such a vector by eight gives a probability distribution with equal total mass in the up and down types. Thus the decomposition has the structure of an actual mixture of independent neighbor draws, which is stronger than positive semidefiniteness. The [standalone verifier](verify_rooted_pairs.py) enumerates the retained edges and faces of each labeled cube, then checks stationarity, density and all matrix entries with exact rational arithmetic.

The cube distribution and the pair mixtures provide no consistency guarantee for three neighbors at a common root. A further relaxation must link these distributions or use other extension information on larger coordinate faces.
