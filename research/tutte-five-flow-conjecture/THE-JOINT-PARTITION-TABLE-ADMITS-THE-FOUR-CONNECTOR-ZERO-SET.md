# The joint partition table admits the four-connector zero set

Consider two eight-port banks joined by four parallel paired connectors. Their individual ordinary closures are flowable. Failure of the full graph would imply that every ordinary flow on one bank has a single magnitude on its four marked wires, and every ordinary flow on the other has two wires of each magnitude. The joint partition identities and entrywise positivity admit **exactly this zero set together with the zeros required by failed gluing**. There is a rational joint table that is strictly positive at every other pair of boundary words. [Four-parallel necessary conditions](REASSEMBLING-FIVE-FLOWS-THROUGH-A-NETWORK-OF-PAIRED-CONNECTORS.md#choosing-one-scalar-per-bank).

## The relaxation

Use outward currents in $`\mathbb F_5^\times`$. A bank word has four ordered pairs $`(x_i,y_i)`$ and total sum zero. Independent global scaling at each bank permits the first coordinate of each word to be normalized to one. Write $`f_i(u)=x_i+y_i`$. A word is ordinary when all four fluxes vanish. Two projective words $`u,w`$ admit a full choice of currents on the four connectors precisely when some $`k\in\mathbb F_5^\times`$ satisfies, for all four indices,

```math
 f_i(u)+k f_i(w)=0,\qquad x_i(u)+k x_i(w)\ne0.
```

The first equation is conservation across the connector. The second gives a nonzero current on its middle edge. Simultaneous swaps of the two contacts of any connector preserve this test, since after imposing the first equation the middle current changes sign.

For each partition $`\pi`$ of the eight contacts let $`I_\pi(u)`$ indicate zero sum on every block. Singletons give the zero function. Write $`V`$ for the rational span of the 715 remaining indicators. Inclusion–exclusion on internal edges places each physical bank response in $`V`$. The independent responses give the joint table $`A(u)B(w)`$. Averaging this table over the 384 simultaneous permutations and reversals of the four connectors puts it in the invariant subspace of $`V\otimes V`$ and preserves nonnegativity and the full closure count. [Partition expansion and closure formula](A-SHARP-FOUR-CONNECTOR-BOUND-FROM-A-NONNEGATIVE-PARTITION-EXPANSION.md#the-boundary-count).

Let $`\mathcal Z`$ contain every compatible pair, every pair with an ordinary first word of mixed magnitudes, and every pair whose ordinary second word fails the two-and-two test. Magnitude means the class modulo multiplication by $`-1`$.

**Proposition.** The invariant subspace contains a pointwise nonnegative rational table $`J`$ with zero set $`\mathcal Z`$. On surviving ordinary pairs its value is one. On every other surviving pair its value exceeds $`1/2`$.

## An integer witness

There are 3,277 projective words per bank. Simultaneous symmetry leaves 37,669 word-pair orbits and 2,616 partition-pair orbits. Expand $`J`$ in the orbit sums of $`I_\pi(u)I_\tau(w)`$, counting each distinct partition pair once. The certificate gives an integer coefficient for each used orbit and a common positive normalizing constant. At fixed first word $`u`$, form the 715 integers

```math
 L_\tau(u)=\sum_{\pi:\,I_\pi(u)=1}c_{\pi,\tau}.
```

The numerator at $`(u,w)`$ is the sum of $`L_\tau(u)`$ over the active partitions at $`w`$. This evaluates every orbit with integer additions. The 1,376 orbits in $`\mathcal Z`$ give zero. One ordinary orbit, containing 48 projective word pairs, gives the normalizing constant. The other 36,292 orbit entries exceed half that constant. A standard-library verifier regenerates the permutations, words, partitions and stabilizers, and checks these assertions. [Integer coefficients](four_connector_joint_table_certificate.json). [Exact verifier](verify_four_connector_joint_table.py).

The table itself cannot be an independent product: every nonordinary word has positive marginal, whereas compatible pairs of nonordinary words have zero entry. The certificate leaves open membership in the convex cone of products of separately pointwise nonnegative bank responses. A physical graph requires the stronger condition of two actual bank responses whose product has zero closure. Accordingly the result rules out a proof using only entrywise nonnegativity, the stated support restrictions and the linear identities of the invariant joint partition space.
