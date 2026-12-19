# Chvátal’s toughness conjecture: size limit for arbitrary protected pairs

**Scope:** obstruction to arbitrary pairing in an expander receiver, not to
Chvátal’s conjecture or to the existence of a usable pairing from a particular
clique-boundary torso. Self-audited deduction; no priority or independent review.

For any fixed integer C≥3 and real t>0, there are arbitrarily large
bounded-degree t-tough C-expanders H with a protected set B such that

* each vertex has at most one neighbor in B;
* |N_H(Y)−B|≥C|Y| for every Y with 1≤|Y|<|H|/(2C);
* a prescribed pairing of B, with |B|=Θ(|H|/log|H|), has no disjoint
  realization even without asking the paths to span.

The implicit upper factor in the third bullet can depend on C and t.
At larger size B the obstruction remains available. This shows order
n/log n is the best possible uniform routing budget for arbitrary
prescribed pairs, even with unusually well-protected boundary
neighborhoods. It does not block finding a better pairing for a specific
exceptional part.

Fix sufficiently large regular degree D and use the random-regular spectral
and toughness bounds cited in [the pruned core checkpoint](PRUNED-EXPANDER-CORE.md).
Take H of order n with absolute nontrivial eigenvalue ratio λ/D so small
that D/λ−2≥t, λ/D<1/(2C), and
1/(2C)+(λ/D)² <1/(C+2). Such a choice is possible for C>2 via
λ≤2√(D−1)+1. Mixing gives joinedness at n/(2C). The neighborhood
Cauchy–Schwarz inequality from the previous checkpoint gives
|N_H(Y)|≥(C+1)|Y| at the stated small-set scale.

Take r=floor(log n/(3 log D)); each radius-r ball has at most 2D^r
vertices. Set k=ceil(2n/(r+1)). For large n greedily choose a set B
of 2k vertices at pairwise distance at least 3: each choice excludes
at most 1+D² candidates and 2k(1+D²)<n. Thus no vertex has two
neighbors in B and |N_H(Y)∩B|≤|Y|, proving the protected expansion.
Split B into two k-sets. Join vertices across this split in an auxiliary
bipartite graph only when their H-distance exceeds r; each degree is
at least k−2D^r>k/2. Hall holds: small nonempty subsets of a part
have more than k/2 neighbors, while for a larger subset every vertex
of the other part has a neighbor in it. A perfect matching gives
k pairs at distance at least r+1. Any vertex-disjoint family realizing
them would use at least k(r+2)>n vertices, impossible.

Relevant positive theorem and attribution: Montgomery’s prescribed
length path result in [Spanning trees in random graphs](https://arxiv.org/abs/1810.03299),
Corollary 3.12, and Draganić et al.,
[Hamiltonicity of expanders](https://arxiv.org/abs/2402.06603), Theorem 7.1.
The latter is directly relevant for a final spanning path, but does not
by itself prescribe an arbitrary set of linear-many visits.
