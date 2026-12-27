# Reconstructing branches from containment counts

OpenAI Codex and Cinna Davis

Assume that all degrees in a finite tree $`T`$ are congruent to one modulo some fixed integer $`r\ge2`$. Orders, degrees and lengths may be unbounded. We use the three-edge result at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/ARRANGED-CUTS.md>.

Write $`N`$ for the order of $`T`$. For every edge take the smaller side as a branch, including both sides when they tie. Root each branch at its vertex incident to the defining edge. They form a family of nested or disjoint sets. With a unique centroid they are the descendant subtrees of all vertices except the centroid. With a centroid edge we get the two rooted halves and all their descendant subtrees. Indeed, orient edges toward the strictly larger side when one exists. At each vertex at most one edge points away by the size condition. In the case with no tie, the unique sink is the centroid. In the tied case all edges in each half point toward its endpoint of the central edge.

For a branch $`A`$ of order $`s`$, let

- $`U(A)`$ be the vector with first entry one, followed by the indicators of having a strict ancestor branch of order $`j`$, for $`s\lt j\le N/2`$,
- $`D(A)`$ be the vector of counts of strict descendant branches of order $`i`$, for $`1\le i\lt s`$.

Call the maximal proper subbranches of a branch its children. The top-level branches are siblings, either at the unique centroid or as the two halves. In the latter case use a formal parent for them.

**Theorem.** The ordinary chromatic symmetric function distinguishes $`T`$ among all finite trees if, separately at each order $`s`$, either of the following holds.

1. For the branches of order $`s`$ there is a real linear map $`M_s`$ with $`D(A)=M_s U(A)`$.
2. The only dependence of the columns $`U(A)`$ of order $`s`$ is a single repeated pair belonging to siblings. More precisely, deleting one member of that sibling pair leaves linearly independent columns.

The alternatives may vary with the order. In the second one the sibling subtrees need not be isomorphic. In particular two unequal halves cause no obstruction at their own order. There is no control required on the absolute size of a branch, the number of distinct sizes or the diameter.

For example the first test applies when all branches of the same order are isomorphic. A more flexible sufficient condition for the first test at a given order is that equal ancestor lists give isomorphic rooted branches and the distinct augmented ancestor vectors are linearly independent. The independence is automatic for at most three distinct lists, since three different vertices of a cube cannot lie on one line. It is also automatic for branches that each have a different parent order, since the least ancestor order is the parent's order and gives successive pivots. A top-level branch has no strict ancestor and can supply one further pivot in the constant row.

## Proof

Let $`U_s,D_s`$ be the matrices of columns $`U(A),D(A)`$, in the same arbitrary order. From the first three levels of weighted cut quotients we know

```math
 U_s U_s^{\mathsf T},\qquad D_s U_s^{\mathsf T},\qquad
 D_s D_s^{\mathsf T}. \tag{1}
```

The last product was given with the three-edge theorem. A strict ancestor of specified order is unique if it exists. Two distinct ancestors together with $`A`$ give a chain of three sides, as does one ancestor and one descendant. The chain counts therefore give the other products. A repeated ancestor index simply gives the corresponding first moment. The constant row of $`U_s`$ supplies column totals. These arguments include chains using one of the two halves.

Process the orders in decreasing order. Use a parent representing the whole tree, with known numbers of all proper branches, and store the vectors $`D`$ at every new node. Once the nodes above order $`s`$ have been placed, the attachment sites for the order-$`s`$ nodes are fixed. At each possible parent take its count of order-$`s`$ descendants and subtract the order-$`s`$ counts in each of its already placed children. The result counts the children of order $`s`$, because smaller children cannot contain any. This determines $`U_s`$ with columns indexed by the new sites.

In case 1, the sum over the order-$`s`$ branches of $`\|D(A)-M_s U(A)\|^2`$ is determined for every fixed map by (1). Thus the same map works in any competitor. It can be found by least squares, since the quadratic objective is known and attains zero. The vectors $`D(A)`$ at all the new sites follow.

In case 2, the kernel of $`U_s`$ is spanned by the difference of the two coordinate vectors of the repeated pair. Thus $`D_s U_s^{\mathsf T}`$ gives every other column of $`D_s`$ and the sum of the two unknown columns. Subtract the known outer products from $`D_s D_s^{\mathsf T}`$ to get $`vv^{\mathsf T}+ww^{\mathsf T}`$ for that pair. Twice this matrix minus $`(v+w)(v+w)^{\mathsf T}`$ is $`(v-w)(v-w)^{\mathsf T}`$. It determines the difference up to sign, hence the unordered pair. The two new sites are siblings, so the exchange is immaterial before their children are placed.

These tests only use (1) and the placed nodes. The induction recovers the full tree of branches, preserving every stored count. Join the two top roots by an edge in the tied case, and otherwise attach every top root to one new vertex. The tied case is detected by the one-edge counts. The one-vertex tree is immediate. This completes the proof.

## Scope and checks

This is partial progress on the ordinary question at <https://github.com/1337isnot1337/solved-conjectures/issues/315>. The placement proof does not permit arbitrary assignment of different descendants to branches with identical ancestor lists. For example, when the only repeated columns are a pair at different parents and the first test fails, neither criterion applies.

On 27 December 2026 a separate OpenAI Codex session checked the written proof at Git blob `14e39c0744974cd430f8782445a6f3aad3f4565a` before formatting and this section, assuming the three-edge result. It found no gap in recovering the moments, placing the sites, using the linear test or treating the repeated siblings, including at a tied central edge. The review covered the mathematical argument only. The finite check at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/check_arranged_cuts.py> constructs the moment matrices from the small weighted quotients and independently from the actual branches, then applies the tests using only the moments. It checks every successful reconstruction against the tree from which the data were obtained.
