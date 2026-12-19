# Kelly–Ulam: orbit moments for a twin-block interface

**2026-12-14 | Status:** Conditional reconstruction theorem; self-audited, not independently reviewed or claimed novel. Kelly–Ulam remains open.

## Statement

Take a finite simple graph G with a named colored vertex-deletion deck. Partition its palette into two nonempty sets of colors, and call the two induced sides R and H; both sides are assumed nonempty. Let h=|V(H)| and let Gamma be the color-preserving automorphism group of R. For each named color c on H let q_c be the number of distinct H-degrees occurring in that color, and put q=max_c q_c. Assume that each set B of vertices in H with a specified color and H-degree consists of pairwise twins **in H**: any two vertices of B have identical adjacency to third vertices of H. No condition on their adjacencies to R is imposed.

If **q |Gamma| < h**, G is reconstructible from its colored deck. More precisely, the deck determines every orbit-summed monomial of the interface count vector of degree d with qd<h. Consequently any smaller separating-degree bound for the actual interface action can replace |Gamma|.

If the original ordinary graph has a unique asymmetric induced anchor with at least three outside vertices, the criterion applies to its residue with named shadow colors. The ordinary deck determines that colored deck by stripping the aligned anchor from all cards that retain it. Restoring the anchor from the recovered shadows then gives the ordinary graph.

## Interface and colors

The deck determines both induced sides with their colors. The full parent counts of colors follow by summing across cards and dividing by n-1. Select a card missing a vertex from H to obtain the whole side R, and one missing a vertex from R to obtain all of H. Fix labelled models of the two sides. The blocks B on H are determined by these models. Every color-preserving automorphism of H preserves each B, because both color and degree in H are preserved. Conversely every transposition within a B preserves H and the colors, by the twin hypothesis. Thus its color-preserving automorphism group is exactly the product of full symmetric groups on the B.

Write b_(B,S) for the number of vertices y in B for which the set of neighbors of y in the fixed R model is S, for every S subset V(R). Two possible interfaces with these sides give color-preserving isomorphic parents if and only if their vectors b agree up to a single simultaneous Gamma permutation of the S coordinates. Indeed, after applying the R permutation one may independently match vertices in each B with the same S; those permutations preserve H. Conversely an isomorphism must preserve the two sides, the R structure and the H blocks.

## Recovering orbit-summed products

Let (B_1,S_1),...,(B_d,S_d) be any list of coordinates, with repetitions allowed. The target is

    sum over gamma in Gamma of product from j=1 to d of b_(B_j, gamma(S_j)).

For B of color c define a polynomial f_B(D) on the list of H-degrees realized in color c, equal to 1 on the degree of B and 0 on the others. Ordinary interpolation gives degree at most q_c-1. Express each polynomial in the falling-factorial basis. Its term (D)_a counts ordered distinct choices of a neighbors of a vertex within H; these neighbors need not avoid other positions outside that term. Take a full labelled copy of R as a motif, preserving colors and prescribing all its internal edges and nonedges. For each j put a root of color c_j on the H side with prescribed adjacency to every labelled R position according to S_j, and give that root the weight f_(B_j)(deg_H(root)). Sum the weighted products over all embeddings of the full R motif and over freely chosen H roots; roots for different j may coincide. The embeddings of the full R model are precisely its color-preserving automorphisms after one fixed identification. The weighted sum therefore equals the target orbit sum.

To recover this number from the deck, expand each weight in falling factorials and add the corresponding ordered H-neighbor positions. Edges from each root to its own auxiliary neighbor positions are required. Enumerate equality partitions of all the H positions: roots may coincide; positions required distinct inside any falling factorial, or prohibited from coinciding by a required edge, are kept distinct. Drop color or adjacency conflicts on identification. Every allowable equality pattern gives a partially specified injective colored motif (auxiliary uncolored H positions are summed over their allowed colors). Each term uses all |V(R)| positions of R and at most sum_j q_(c_j) positions of H, hence at most |V(R)|+dq<n by hypothesis. For every injective motif on s<n vertices, sum its count over the vertex-deleted deck and divide by n-s: every occurrence is counted exactly that many times. Enumerating equality partitions is disjoint, so this reproduces the weighted sum, including repeated coordinate factors. No assignment of parent-block labels to survivors in arbitrary cards is required.

## Separation at degree |Gamma|

Suppose two interface vectors b,b' give identical orbit sums through degree g=|Gamma|. Choose a linear functional L separating all distinct points in the union of these two finite orbits. Such an L exists because each forbidden collision defines a proper hyperplane, and there are finitely many. Expand powers of L. The orbit sums imply identical power sums through degree g for the two multisets

    [L(gamma b) : gamma in Gamma], [L(gamma b') : gamma in Gamma].

Each multiset has g elements counting group elements, including stabilizer multiplicities. Newton's identities determine the elementary symmetric functions through order g, hence determine the monic polynomial of these values with multiplicities. Equality implies the orbits intersect because L was injective on their union. Thus they are the same orbit, and the two candidate graphs are isomorphic. This uses the classical finite-group separating degree bound, with its direct characteristic-zero proof included here.

When R is asymmetric the bound is just q<h and the first moments individually identify all interface counts. For two vertices of one R color, |Gamma|=2, whether the two vertices are adjacent or not. At degree two the orbit sums track the common orientation of the two vertices across blocks; they do not independently choose an orientation in each block.

## Why block distinctions matter

For example take H to be a disjoint K3 and K4, all of a single color, and R to be two same-colored adjacent vertices of a different color. Give each R vertex one neighbor in each H clique. Compare the interface in which their K3 neighbors coincide but their K4 neighbors differ, with the reverse. The two single-R cards with H retained match, and the number of common H neighbors is one in each parent. But the clique size of the shared neighbor differs, so the parents are not isomorphic. The number of occurrences consisting of both R vertices incident to a common H root with a specified ordered H neighbor counts the H-degree of that common neighbor: 2 versus 3. This proper motif distinguishes their decks. The general bound here is q|Gamma|=4<7; the example is not a same-deck pair.

## Audit and prior art

- In the interpolation use degrees in H, not total parent degrees. Overlaps between auxiliaries or roots are essential when expanding moments. The proper-vertex bound must be strict, which is why the claim assumes qd<h.
- Side membership survives deletion because the split is by named colors. The theorem uses finite simple graphs, so same-class twin transpositions are permitted even for adjacent twins. The method imposes no tameness conditions on the attachment itself.
- [Farhadian, *A Simple Explanation for the Reconstruction of Graphs*](https://arxiv.org/pdf/1704.01454), §4, already uses the problem of relative positions of shadows, with a distance statistic in its two-outside-vertex theorem. [Some Results on Reconstructibility of Colored Graphs](https://www.ijpam.eu/contents/2014-95-2/14/index.html) is prior art for colored deletion decks and color-based attachment arguments. The method here concerns a separate twin-block interface, and derives marked invariant moments from the available proper counts; it does not assert that any of the underlying techniques are new.
- [Kemper, *Separating invariants*](https://doi.org/10.1016/j.jsc.2008.02.012) gives the classical finite-group separating degree bound in more general settings; the characteristic-zero separation proof above does not depend on that citation. The motif expansion is an application of Kelly counting and the overlapping-star method in [DEGREE-DECORATED-MOTIF-MOMENTS.md](DEGREE-DECORATED-MOTIF-MOMENTS.md).
- Priority for this exact graph criterion is unverified. The limitation is explicit: if the H classes cannot be pinned by low-support probes or their within-class permutations are not free, the interface count vector need not determine the graph.
