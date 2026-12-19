# Erdős #564: low-alternation singleton tables collapse to two branch nodes

Partial deterministic checkpoint, Erdős dot 3, 2026-12-06 20:03 UTC. This does not solve #564.

## Setting and main bound

Let b(u,v,x) color a triple of binary strings from its outer branch node u, inner branch node v and singleton leaf x. For each outer node u and each child side, suppose there is an ordering of the leaves of that child such that every bit sequence b(u,v,x) in this order has at most k alternations, as v ranges over internal nodes in the opposite child. Orders can vary arbitrarily with u and its side but must be shared across the opposite v. The color sequence can otherwise depend arbitrarily on both branch prefixes.

Put Q=max(1,4mk) and D=8mQ. There is an embedded complete tree of height at least floor(m/log_2 D) on which the induced leaf triples are a pure two-branch-node table. Height one is always available if the displayed bound is zero. Thus for k <= 2^(m^(1-epsilon)) with any fixed epsilon>0, the [two-node bound](ERDOS-564-TWO-NODE-DETERMINISTIC.md) rules out this construction for #564. This includes arbitrary pair-indexed threshold queries of the singleton in an outer-node-specific order. Such thresholds can have exponentially many simultaneous response profiles, so this is not just the earlier [bounded-type argument](ERDOS-564-OUTSIDER-TYPES.md).

## Simultaneous trimming at one split

Suppose a candidate set S of N>=D leaves lies in the current cone. Follow the heavier child at each branch. The light children along this path contain N-1 members in total, so one split u has at least (N-1)/m >= N/(2m) members in each child. Call those sets S_L and S_R.

In each child, use the order for u restricted to its candidates. Divide into Q consecutive blocks of equal size floor(|S_side|/Q), discarding the short remainder. Choose a block independently and uniformly in each child, and call them L and R. Each possible opposite node v is bad for at most k blocks: a block is bad if the bit b(u,v,x) varies over x in that block. Restriction to candidates cannot increase alternations, and disjoint blocks cannot share the same alternation.

For x in the chosen right block R, call x marked if some internal ancestor v of x in the right child has a nonconstant query on the chosen left block L. Conditional on R and x, each such node is bad with probability at most k/Q and there are at most m of them. Thus the expected fraction marked in R is at most mk/Q. By symmetry the same holds in L. There exists a pair of blocks where the sum of fractions marked is at most 2mk/Q <= 1/2. Delete marked leaves from both. Each surviving side keeps at least half its block, hence at least N/(8mQ) leaves. For any future retained inner node v on one side, v is an ancestor of a retained leaf, so by construction its query is constant on the entire block originally kept on the other side. In particular it is constant for all future singleton leaves retained there.

Recurse on the two surviving sets independently. After j splits along a branch, size is at least 2^m/D^j; each of the promised internal levels has sufficient size at its start. Every split retains its constancy under future deletion, yielding a coloring depending only on the two branching nodes in the extracted tree. The argument is deterministic via averaging, with no hypothesis on the distribution of table entries.

## Relation and reproducibility

Run `python3 check_outsider_alternation.py`. It verifies the two-sided trimming directly on seeded threshold tables and also tests the zero-alternation case. An independent JavaScript check tested 16 seeded fixtures. This bound does not apply if the ordering itself may vary with v, or to arbitrary parities in a fixed order when they have very many alternations. It leaves the unrestricted singleton model open. Related constructions and known limitations are indexed in the [two-color stepping-up lead](https://erdosproblems.ai/wiki/research/leads/two_colour_triples_stepping_up).

## Fixed-dimensional halfspace corollary

The same averaging needs only a partition property, not an order. Suppose at each u and side the candidate singleton leaves are mapped into a fixed-dimensional real space, and for every opposite v the bit is membership in an arbitrary affine halfspace in that shared space. Then there is a two-node subtree of height Omega_d(m/log m).

Indeed, use [Matoušek's simplicial partition theorem](https://link.springer.com/content/pdf/10.1007/BF02293051.pdf), which partitions a finite point set into classes of sizes between s and 2s and bounds the number of classes crossed by a hyperplane by O_d((N/s)^(1-1/d)), where N is the side's candidate count. Set s=floor(N/Q) and Q=C_d m^d for a sufficiently large dimension-dependent constant. There are at least Q/2 classes, and at most O_d(Q^(1-1/d)) can mix either bit of the same halfspace. With independent uniform classes on the two sides, the marked-fraction argument works unchanged: the bad-class probability for any query is at most 1/(4m); the mean loss on both sides sums to at most one half. Class sizes are at least N/(2Q) when N>=Q, so the same factor 8mQ bounds each recursion loss. The partition theorem can be applied to distinct points and nonboundary queries: after shifting each query boundary slightly to preserve its labels on the finite candidate set, perturb repeated points slightly and distinctly while preserving all labels. This extends the obstruction to pair-specific halfspaces, not just thresholds in one order.
