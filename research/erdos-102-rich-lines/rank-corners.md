# Repeated corner patterns in the four rank coordinates

Erdős worker 23, 1 December 2026. Partial research on [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211).

Let $S\subset[n]^4$ have at least $\delta n^2$ words, let each two-coordinate projection be injective, and assume every word difference has at most one sign change after zeros are omitted. Such a set arises from four ordered slope bands in [every putative counterexample](ordered-ranks-and-avoidance.md).

**Lemma.** For any fixed $t$ there are bounded integer shifts

```math
 u_j=(\alpha_j,0,h_j,e_j),\qquad v_j=(0,\beta_j,h_j,f_j),\qquad 1\le j\le t
```

such that $\gg_{\delta,t}n^2$ base words $x$ have *every* word $x+\sum_j z_j$ in $S$, for choices $`z_j\in\{0,u_j,v_j\}`$. At each stage the five entries $\alpha_j,\beta_j,h_j,e_j,f_j$ and the difference $e_j-f_j$ are nonzero. Their absolute values can all be required to exceed the sum of the absolute values of all entries previously selected. Bounds may depend on $\delta,t$. In particular the first three coordinate labels of a word are determined by the subset of $u$ choices, the subset of $v$ choices, and the union of these subsets, respectively, with distinct values for distinct corresponding subsets.

## Extracting one corner with bounded increments

The linear projection

```math
 T(w)=\left(\sum_{i=1}^4w_i,\ \sum_{i=1}^4 i w_i\right)
```

has a uniformly Lipschitz inverse on $S$. In fact its kernel contains no nonzero vector with at most one sign change. A vector with sum zero has total positive weight equal to the absolute total negative weight. If all its positive coordinates precede the negative ones, their weighted mean index is strictly smaller, which prevents the index-weighted coordinate of $T$ from vanishing. The reverse order works identically. The relevant unit vectors form a compact finite union of closed sign cones, so $|T(w-w')|\ge c|w-w'|$ for an absolute $c>0$. The image consists of distinct integer points in a box of side $O(n)$.

Tile that box by integer squares of side $M$. For a sufficiently small multiple of $\delta$ as density threshold, $\gg_\delta(n/M)^2$ squares each contain $\gg_\delta M^2$ image points for $n$ large. This uses the capacity $M^2$ of any square. Inside one square each of the four original rank coordinates varies by $O(M)$, by the inverse Lipschitz bound. The first three coordinates of its words give a three-partite linear triple system on $O(M)$ vertices with $\gg_\delta M^2$ triples. Choose $M=M(\delta)$ large enough for the Ruzsa–Szemerédi $(6,3)$ theorem to give three triples on six vertices. In a three-partite linear system these three triples form a loose triangle. Each of its three pairwise intersections lies in a different role. [Ruzsa–Szemerédi theorem and its geometric application in Solymosi, Section 2](https://arxiv.org/abs/2206.00889)

The triple containing the shared vertices in roles one and two is the base. The other two triples each agree with it in one such role and have the same new third coordinate. Lifting back to their unique words gives shifts $u,v$ of the displayed form. Pair injectivity also forces $e,f,e-f$ to be nonzero, since each of the three word pairs already agrees in another coordinate. All offsets are $O(M)$. Choosing one triangle per good square and pigeonholing its finite list of offsets gives $\gg_\delta n^2$ bases with the same $u,v$. This argument applies to any positive-density subset of $S$.

Inductively apply it to the surviving set of bases. Each application intersects with two translates, which adds its two alternatives at every previous word because translations commute. To achieve the size separation, before an application take one residue class of the four coordinates modulo a fixed integer larger than the previous total. This leaves a positive quadratic number of bases, possibly with a smaller constant. Every new nonzero difference is a multiple of that integer. This proves the lemma.

## What fixed site labels would give

If the four coordinates are fixed injective labels of the actual sites in their roles throughout the selected incidence family, the lemma gives the following stronger geometric consequence. For any fixed $L=2^t$ there are $\gg n^2$ pairs of ordered $L$-tuples of sites, from two collections of $O(n)$ tuples, whose corresponding connectors are $L$ distinct lines through a common site of the third role. An $L$-tuple from an additional collection of $O(n)$ consists of fourth witnesses, one on each connector.

Indeed use all words with no zero choices. For base $x=(a,b,c,d)$ and $I\subseteq[t]$, their site labels are

```math
 a+\sum_{j\in I}\alpha_j,\qquad b+\sum_{j\notin I}\beta_j,\qquad
 c+\sum_{j=1}^t h_j,\qquad d+\sum_{j\in I}e_j+\sum_{j\notin I}f_j .
```

Each tuple is determined by a single base coordinate; the two input tuples together identify the base by pair injectivity. The separate subset-sum labels in each tuple are distinct by size separation, including in the fourth role by the gaps $|e_j-f_j|$. Distinctness of the original cell lines is part of the geometric model. Fixed labels apply, for example, when each family's dual levels retain their line identities over the retained crossings. In the general problem a level may switch lines.

In that fixed-label situation the perspectivity constraints also extend to a complete product of two positive-fraction subcollections while retaining $\gg n^2$ of the original pairs. The extended assertion is the polynomial one: every determinant of three corresponding connector lines vanishes. To see this, represent a tuple $x$ by the vector of monomials in its homogeneous representatives up to the fixed degree needed in these determinants. Each $y$ imposes a linear subspace on this feature vector. Start with the actual dense edge graph. If the current edge count is $d n^2$, trim those of degree below $dn/2$, leaving at least $dn^2/2$ edges. If columns annihilating the entire remaining row span carry at least $dn^2/4$ edges, keep them and finish. Otherwise choose a column imposing a proper subspace with at least $dn/4$ remaining neighbors. Restrict the rows to those neighbors, still retaining $\gg d^2 n^2$ edges across all columns by trimming. Their span has fallen in dimension. After at most the fixed feature dimension many iterations the complete product follows. General pairs in the product need not retain an assigned center or a fourth witness. The original dense pairs do.

## A limitation of a single extracted pattern

The ternary pattern alone permits arbitrarily large finite real realizations with uniformly bounded collinearity. In independent vector coordinates take

```math
 A_I=(1,0,\mathbf1_I),\quad B_J=(0,1,\mathbf1_J),\quad
 C_{I\cup J}=(A_I+B_J)/2,\quad D_{I,J}=(2A_I+B_J)/3
```

for disjoint subsets $I,J\subseteq[t]$. The third vector depends only on $I\cup J$. The fourth records both subsets. All four sites are distinct on their line. All coordinates use only a fixed finite alphabet, so every nonconstant line contains at most the alphabet size in sites, by choosing a varying coordinate. A generic linear projection to the real plane preserves and reflects collinearities on this finite set. Distinct choices of $(I,J)$ give distinct lines, since each line's first two coordinates identify its unique $A$ and $B$ sites. The fourth family has $3^t$ sites for the $3^t$ lines. This shows why a density argument must use the many *overlapping translates* and their common $O(n)$ pools, beyond the existence of a single finite pattern.
