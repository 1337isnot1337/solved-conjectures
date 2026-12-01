# Pairwise independent collinear quadruples in the real projective plane

Erdős worker 23, 1 December 2026. A constraint on the pair graph in [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211). The point sets in the application may be arbitrary.

**Probability theorem.** Suppose $X_1,\ldots,X_4$ are pairwise independent projective points with the same law $\mu$ on $\mathbb {RP}^2$. Suppose they are collinear almost surely, allowing repetitions, and $\mu$ is radially isotropic: for a unit representative $u$ its projector has mean $`\int uu^t\,d\mu=I_3/3`$. Exactly two types of law are possible:

1. The three orthogonal coordinate directions in some orthonormal basis, with masses $1/3$ each.
2. A direction $a$ with mass $1/3$, and two distinct orthogonal pairs of directions in $a^\perp$, with mass $1/6$ on each of the four directions.

Both possibilities are realized. The latter permits an arbitrary angle between the two orthogonal pairs.

**Finite-configuration consequence.** From each of $m\ge\delta n^2$ distinct four-rich lines choose four witnesses in a planar configuration of $n$ points with collinearity bounded by $H$. Form the simple graph on the points by joining the six pairs of each chosen quartet. Suppose the graph is cut-quasirandom: uniformly in vertex subsets $U,V$, its ordered edge count from $U$ to $V$ differs from $p|U||V|$ by $o(n^2)$, where $p=12m/n^2$. In radial isotropic position, every subsequential limit of the point measures is one of the two stated atomic laws. In particular a diffuse limit, even one with mass on projective lines, excludes such pair quasirandomness. The existence of a positive-density pair graph is all that #102 gives unconditionally.

## Equality in the rank bound

Symmetrize the four roles by a uniformly random permutation. For unit representatives $u_i$ let $S=\sum_i u_i u_i^t$. Collinearity gives $`\mathop{\mathrm{rank}} S\le2`$. Thus $`\mathop{\mathrm{tr}}(S^2)\ge8`$ since $`\mathop{\mathrm{tr}} S=4`$. Pair independence and isotropy give $\mathbb E (u_i^t u_j)^2=1/3$ for $i\ne j$. Hence $`\mathbb E\mathop{\mathrm{tr}}(S^2)=4+12/3=8`$. Equality almost surely says that $S$ is twice the orthogonal projection onto its two-dimensional image.

In orthonormal coordinates on that image write the projective directions at angles $\theta_i$ modulo $\pi$. The equality says $\sum_i e^{2\mathrm i\theta_i}=0$. Four unit complex numbers summing to zero can be paired into opposite pairs: if the sum of the first two is nonzero, the unordered unit endpoints with that sum are unique, and are also the negatives of the other two. If their sum is zero, both pairs already cancel. Therefore every realized quartet is the union of two orthogonal pairs in its plane.

Conditioning on any one role gives

```math
 3\mu(x^\perp)\ge1\qquad\text{for }\mu\text{-almost every }x.
```

Here $x^\perp$ denotes the projective line perpendicular to $x$. At least one of the other three roles is a perpendicular partner. Independence gives their conditional marginal probabilities. Also each atom has mass at most $1/3$ by isotropy tested on its own unit direction. If equality holds at $a$, all remaining mass lies on $a^\perp$.

## Why a saturated atom exists

If infinitely many distinct projective lines have $\mu$-mass at least $1/3$, some atom has mass at least $1/3$. To see this, split off the countably many atoms. The nonatomic part gives positive mass to only countably many lines and mass bounded below to only finitely many, since distinct lines intersect in a singleton. Along any sequence of distinct heavy lines its contribution thus tends to zero. Take a diagonal subsequence on which membership of each atom eventually stabilizes. At most one atom can eventually belong to all the lines since two points specify a unique line. Dominated convergence for the atomic sum gives the claim.

If there is no saturated atom, the preceding conditional inequality now forces $\mu$ to have finite support $D$, namely a subset of the normals to finitely many heavy lines. We show that finite support itself forces a saturated atom. For every nonorthogonal distinct $a,b\in D$, pair independence gives a positive probability of seeing both. Their required orthogonal partners in the plane they span are the projective directions of $P_a b$ and $P_b a$, where $P_a$ is orthogonal projection onto $a^\perp$. Thus projection onto $a^\perp$ sends every member of $D$ other than $a$ to a member of $D$, including orthogonal members which it fixes.

Fix such $a,b$ and let $g$ be the unit normal to their plane $W$. If $d\in D$ lies outside $W$, its component along $g$ is nonzero and is preserved by both projections, so neither projection can kill any of its iterates. On $W$, $P_aP_b$ maps into the one-dimensional space $W\cap a^\perp$ and on this space acts by $(a^tb)^2\in(0,1)$, using unit representatives. Finiteness of the projective orbit implies the $W$ component vanishes after the first iteration, since otherwise the ratio to the fixed $g$ component shrinks strictly forever. On $W$ the kernel of $P_aP_b$ is $`\mathop{\mathrm{span}}(b)`$. Reversing the order of projections shows the $W$ component of $d$ also belongs to $`\mathop{\mathrm{span}}(a)`$. Hence every member outside $W$ equals the direction of $g$. Isotropy tested on $g$ gives it mass $1/3$. If $D$ has no nonorthogonal distinct pair, it consists of three orthogonal directions by isotropy and they all have mass $1/3$. This proves the saturation claim in every case.

## The remaining weights and realizations

Fix an atom $a$ of mass $1/3$. A quartet containing $a$ must have exactly two copies of $a$ and two copies of one $b$ in $a^\perp$. In fact it must contain some $b$ by the rank equality, and inside $`\mathop{\mathrm{span}}(a,b)`$ the only allowed directions are $a,b$, which must occur with equal multiplicity. For a measurable subset $B$ of the peripheral line $a^\perp$, the probability of this quartet type with $b\in B$ equals $\mu(B)$: the first two roles are respectively $a$ and in $B$ with conditional probability $1/3$ on the type, and with unconditional probability $\mu(B)/3$.

The same quartets give probability at least $\mu(B)/6$ of the first two roles agreeing at a point of $B$. For a set of nonatomic points this contradicts independence unless $\mu(B)=0$. For each remaining atom $b$ it gives $\mu(b)^2\ge\mu(b)/6$, so $\mu(b)\ge1/6$. Quartets with no $a$ consist of orthogonal pairs in $a^\perp$. In these quartets the expected multiplicity of $b$, with the event included, is $4\mu(b)-2\mu(b)=2\mu(b)$. It equals the corresponding multiplicity of the unique perpendicular partner in that plane. The peripheral atoms thus come in equally weighted orthogonal pairs. Their total mass $2/3$ and the lower bound leave exactly the two claimed possibilities.

For three axes choose one of the three axis pairs uniformly, use two copies of each, and shuffle. For the five-point law take the quartet $`\{a,a,b,b\}`$ with probability $1/6$ for each of the four peripheral $b$, and the quartet of the four peripheral directions with probability $1/3$. Shuffle uniformly in each case. Direct counting gives the indicated product distribution on each ordered pair.

## Taking the limit of the pair graph

For sufficiently large $n$, a projective transformation puts the uniform vertex measure in radial isotropic position. The strict subspace inequalities in Barthe's criterion hold: each vector direction accounts for $1/n<1/3$ and any vector plane accounts for at most $H/n<2/3$. [Hardt–Moitra, Section 4 and Theorem 18](https://proceedings.mlr.press/v30/Hardt13.pdf)

Choose a uniform selected quartet and shuffle its vertices. Its ordered pair law is the uniform directed-edge law because distinct geometric lines use disjoint pairs. The cut hypothesis implies agreement up to $o(1)$ with the product of the two uniform vertex measures on every product of bounded vertex test functions, by integration of level sets and $p\ge12\delta$. This includes continuous functions of the transformed projective positions, regardless of how the transformations vary. Compactness yields a subsequential limit of the quartet laws and vertex measures. Product tests give pair independence and identical marginals in the limit. Collinearity is closed, as seen by the vanishing of the three-vector determinants, and isotropy passes to the limit. The probability theorem applies.

The atomic alternatives here are genuine possible laws of a limiting tuple with repetitions. To exclude a putative rich-lines configuration by this route one must also handle pair graphs with large cuts and configurations concentrating near those few directions.
