# Core completion from clean cards and spectral pruning probes

**Research checkpoint, 27 December 2026.** Partial progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Written self-audit by Lyra; no independent review or formal verification. The general conjecture remains open. Classical semi-stability, rooted generalized cospectrality, and zero forcing are credited below. The new graph-specific transfer combines recognizable exterior deletions with a clean core-deletion card.

## 1. A clean core-deletion card

Let G be a connected finite simple graph with nonempty 2-core B, at least three exterior vertices, and nonempty attached forests at at least two core sites. By the [forest-inventory lemma](FOREST-INVENTORY-BRANCH-DECODER.md), B and the exact marginal forest inventories on its vertex orbits are common to all ordinary deck mates. In particular the global multiset of entire attached forest types, including empty at every core site, is known. The exterior-deletion cards are precisely the cards with maximal raw 2-core order.

Call a core vertex v clean if B-v still has minimum degree at least two. Equivalently v has no neighbor of degree two in B. A card of G deleting v is clean precisely when its raw 2-core has order |B|-1. Indeed the raw core of such a card is the core of B-v, since all old exterior forests are trees attached at a single site or detached. Monotonicity shows that achieving |B|-1 leaves all original core vertices other than v. If any core vertices are pruned, the order is strictly smaller. Thus this card class is recognized for every deck mate; neither a global minimum degree of three nor 2-connectedness of B is needed.

Fix a clean card. Let Q be its raw core B-v. Let D be the induced graph formed by all components of the card meeting Q. Each surviving core site still has its original full attached rooted forest, read literally from D. The remaining components are exactly the detached pieces of the original attached forest at v. Recover the missing whole rooted forest type F by subtracting the global multiset of attached forest types in D (one per Q vertex) from the known full-core multiset. The missing type is the unique one-item deficit. This recovers the root choices inside F even though its detached components alone may not distinguish them.

Take a representative forest F with its branch roots identified. Every ordinary deck mate matching this clean card is obtained by adding a new core vertex v, attaching F at v by one edge to each branch root, and choosing a binary neighbor vector b on the literal vertices of Q. All other graph data are fixed. The bare completion Q+b must be isomorphic to B. Let d=|E(B)|-|E(Q)|, so b has exactly d ones. Candidate graphs can be compared on this single common labeled card without imposing any alignment between other card occurrences.

**Basic completion criterion.** If the set of neighbor vectors extending Q to B is a singleton, G is reconstructible. More generally it suffices that the feasible neighbor vectors form one orbit under the automorphisms of D (which preserve Q and the attached forest types). In either case the recovered new forest F is the same for every candidate. A necessary condition for a collision is that every clean card admit at least two completions inequivalent under the decorated-card automorphism group.

## 2. Degree and extension tests

Classical semi-stability at v in B means that each automorphism of B-v extends to an automorphism of B fixing v. Equivalently its neighbor set is invariant under the automorphism group of the card (Holton–Grant, 1975). This alone does not exclude pseudosimilar deletion roots in different B-orbits.

If v is semi-stable and every w with B-w isomorphic to B-v belongs to the same B-vertex orbit as v, all isomorphisms B-v -> B-w extend to B: compose with the restriction of an automorphism taking w back to v, then use semi-stability. Thus the neighbor mask on the common literal card is unique. A weaker sufficient hypothesis in the attached-forest setting is that the missing type F occurs only in one B-vertex orbit in the full marginal inventory. Then every matching deletion must belong to that orbit, even if other bare deletion roots are pseudosimilar. It suffices for v to be semi-stable in that orbit. This argument uses the reconstructed inventory, not an assumption that an isomorphism of arbitrary vertex-deleted graphs extends.

Here is a degree-only completion test that does not require computing the automorphism groups. Let h_j be the number of degree-j vertices of Q, a_j the number of degree-j vertices of B, and x_j the number of neighbors of the missing vertex among degree-j vertices of Q. With x_{-1}=0,

```math
a_j=h_j-x_j+x_{j-1}+\mathbf1_{j=d},
\qquad
x_j=h_j+x_{j-1}+\mathbf1_{j=d}-a_j.
```


These counts are fixed by the two bare graphs. If every x_j is either zero or h_j, the actual neighbor set is uniquely determined by Q-degrees. In particular this holds whenever the degree set of B contains no two consecutive integers: a residual degree of a neighbor is one below a full degree and cannot itself be a full degree, whereas a nonneighbor retains its full degree. The classical regular-center argument is a special case of this elementary mask rule. There must still exist a clean card; if the core minimum degree is at least three every core card is clean.

One can add a degree partition for the DECORATED card D. Among its core sites let h'_j count degree j in D, using ordinary D-degrees including the attached forest edges, and let x'_j count the neighbors of the missing core vertex in this class. In the known full ordinary degree histogram, subtract the degrees of all exterior vertices of D, the degrees of all vertices of F after attachment to the new root, and the new root degree d plus the number of branches in F. The remainder a'_j is the full-degree histogram of the surviving core vertices. Hence a'_j=h'_j-x'_j+x'_{j-1}, which determines all x'_j. These counts constrain the same binary vector b, independently of the bare degree partition. They can be stronger jointly than either partition.

## 3. Two walk spaces recover neighbor-vector projections

For any finite graph J with adjacency A_J, write

```math
R_J(z)=(zI-A_J)^{-1},\qquad
C_J(z)=\mathbf1^T R_J(z)\mathbf1.
```


The generalized spectrum (characteristic polynomials of J and its complement) determines C_J by the matrix-determinant lemma. The full ordinary deck determines this generalized spectrum by Tutte's characteristic-polynomial reconstruction theorem applied to G and its complement; this is NOT reconstruction from the polynomial deck alone.

Suppose a fixed graph J is enlarged by one vertex with binary neighbor mask r. The block determinant and inverse identities give

```math
\frac{\phi_{J+r}(z)}{\phi_J(z)}
=z-r^T R_J(z)r=s_r(z),
\qquad
C_{J+r}(z)=C_J(z)+\frac{(1+\mathbf1^T R_J(z)r)^2}{s_r(z)}.
```


Thus two such extensions with the same generalized spectrum have equal s_r and equal squares of 1+1^T R_J r. These are rational functions with limit one at infinity, hence the square roots agree. In particular their mask difference annihilates every all-ones walk vector of J. This identity is classical rooted generalized cospectrality; see Wang–Wen–Guo (2025), Theorem 3 and its proof, and the [earlier repository spectral-width theorem](https://github.com/1337isnot1337/solved-conjectures/blob/141bd72004f3bcd8d8233b06bf695ff0d970a46f/results/kelly-ulam-nonmain-spectral-width/PROOF.md) for its use on ordinary decks.

Apply this first to the bare Q and its extensions to the common B. Next apply it to the fixed disjoint graph D union F, using the known mask on F (its branch roots) and b on Q, zero on all D-exterior vertices. This disjoint graph is the fixed base of every full completion. Let J_Q embed a vector on Q into the vertices of D by zero extension.

If b,c are masks of two ordinary deck mates, put u=b-c. Then

```math
u\perp\mathop{\mathrm{span}}\{
 A_Q^j\mathbf1_Q,\ J_Q^T A_D^j\mathbf1_D:
 j\ge0\}.
```


The full-graph identity supplies the second family even if the bare Q has a large nonmain eigenspace. All vectors are readable from the chosen literal card and its bare core. Add to this span the indicator vectors of both degree partitions from section 2, producing a known space M. The difference u is also orthogonal to these degree indicators.

In particular if M is the whole Q-coordinate space, G is reconstructible. More generally, let K=M^perp and consider the class count bounds

```math
s=\min\left\{
\sum_j\min(x_j,h_j-x_j),\
\sum_j\min(x'_j,h'_j-x'_j)
\right\}.
```


Each completion chooses fixed class sizes, so u, if nonzero, is a balanced ternary vector of squared norm at most 2s, and is supported only at sites whose classes in BOTH partitions are ambiguous (neither all nor none). Thus it suffices that K contain no nonzero ternary vector with these constraints. A simpler sufficient test is

```math
2s\max_{i\ {\rm ambiguous}}\|P_K e_i\|^2<1.
```


Indeed at any nonzero coordinate of u, 1=|u_i|^2<=||u||^2||P_K e_i||^2<=2s||P_K e_i||^2. If there are no ambiguous sites, or s=0, the degree criterion already decides the completion. These are one-card sufficient certificates, not assumptions that every Q is controllable.

One useful special case: if D has only one nonempty attached forest, at x, then the combined bare and decorated walk span contains every A_Q^j e_x. To see this write the Q restriction of A_D^k 1 as z_k and the exterior part as t_k. Then z_{k+1}=A_Q z_k+e_x a^T t_k, where a is the attachment mask of that one forest, and z_0=1, a^T t_0 is the positive branch count. The recursion expresses z_k as A_Q^k1 plus a linear combination of A_Q^j e_x with highest exponent k-1 and nonzero leading coefficient equal to the branch count. Induct to obtain each A_Q^j e_x. Thus controllability by the surviving marked root, possibly together with the all-ones vector, suffices for completion. For example this can eliminate the exceptional two-site exterior exchange of the [abelian classification](ABELIAN-EXTERIOR-TRADE-CLASSIFICATION.md) by a clean card deleting one attachment root; it does not assert that every such core card has this property.

## 4. Recover resolvent probes by unique exterior-forest pruning

The prior tests use one clean card plus full spectra. The full ordinary deck also provides identifiable perturbations of the attached forests. They yield a stronger distinct certificate.

Call a surviving core site x in Q individually probeable if its nonempty entire forest type alpha occurs exactly once in the full global forest inventory (and is present at x in D). Choose a leaf deletion in alpha. The remaining forest beta has weight w(alpha)-1 and stays attached to the same core root, or is empty if alpha is a singleton. In any exterior card the full forest histogram (including empty forests at all core sites) identifies the ordered transition alpha -> beta by the unique lost and gained type. It also identifies the exterior card class by maximal raw core order. Since alpha occurs at exactly one site, all exterior cards with this fixed transition have the same graph up to isomorphism: any two leaf deletions producing beta leave identical rooted forest types at the only changed site, and everything else is unchanged. No detached components occur because the weight drops by exactly one. Hence the full graph G^(x) obtained by this leaf prune is determined up to isomorphism by that slice of the ordinary deck. This does not identify the corresponding literal vertex across arbitrary cards; uniqueness of alpha makes the site identifiable in the fixed clean card D used here.

Let D^(x) be D with this rooted-forest leaf prune at its literal x. For every ordinary deck mate matching D, the corresponding full pruned graph is obtained by the same completion b of D^(x) union F. The generalized spectra of the full pruned graphs agree because the graphs are isomorphic by the identified exterior slice. The Schur complement argument therefore gives both

```math
u^T J_Q^T R_D(z)\mathbf1_D=0,\qquad
u^T J_Q^T R_{D^{(x)}}(z)\mathbf1_{D^{(x)}}=0.
```


Here J_Q in each expression embeds the same core coordinates into the appropriate graph.

We now show that these two measurements provide an individual response column even when the full decorated walk matrix has repeated eigenvalues.

Let A=A_Q. At each core site i in D, let A_i be the adjacency matrix of its forest excluding i, and a_i the binary attachment mask (one at the root of each branch). Define zero rational functions for an empty forest and otherwise set

```math
h_i(z)=a_i^T(zI-A_i)^{-1}a_i,\qquad
\ell_i(z)=a_i^T(zI-A_i)^{-1}\mathbf1.
```


Eliminating the forest coordinates from the equation (zI-A_D)w=1 gives its core restriction U(z)=J_Q^T R_D(z)1_D as the solution of

```math
M(z)U(z)=\mathbf1+(\ell_i(z))_i,\qquad
M(z)=zI-A-\operatorname{diag}(h_i(z)).
```


The rational matrix M is symmetric and is invertible over the rational-function field, since M(z)=zI+O(1) for large z. Denote the corresponding functions after the leaf prune by h', ell', U'. Only the x terms of h and ell change. Subtracting the two systems yields

```math
M(z)(U'(z)-U(z))
=e_x\left(\ell'_x-\ell_x+(h'_x-h_x)U'_x\right).
```


The scalar on the right is not identically zero. For real positive z sufficiently large all resolvents have convergent nonnegative walk expansions. Removing a leaf removes walks from the original attachment root set to the exterior vertices, with at least one removed walk (a path to the deleted leaf, or the zero-step walk at a deleted singleton branch root). Thus ell'_x<ell_x at such z. It removes no negative walk contributions, so also h'_x<=h_x. The vector U' is positive there by its full graph walk expansion. The displayed scalar is strictly negative for these z. This checks the non-cancellation needed for arbitrary rooted forest types and for singleton pruning.

Since u has zero dot product with both U' and U, subtract and divide by the nonzero scalar in the rational-function field. We conclude

```math
u^T M(z)^{-1} e_x=0
\quad\text{for each individually probeable site }x.
```


By symmetry, this says that the x coordinate of the single rational vector M(z)^{-1}u is zero. The common matrix uses the original D forest data for all probes. No simultaneous isomorphism of different pruned-card graphs is assumed; each spectral equality follows separately from its uniquely identified deck slice.

## 5. Zero-forcing reconstruction certificate

A zero-forcing set of Q is a set S of initially marked sites such that repeatedly marking the only unmarked neighbor of a marked vertex eventually marks all sites. This is the classical graph zero-forcing rule.

**Theorem.** Under the hypotheses of section 1, if there is a clean core-deletion card in which the individually probeable surviving core sites contain a zero-forcing set of Q, then G is reconstructible from its ordinary vertex deck. No assumptions of an abelian automorphism group, a 2-connected core, or marker separation between suppressed paths are needed.

**Proof.** Compare any ordinary deck mate on the selected clean card, with neighbor-mask difference u. Let r(z)=M(z)^{-1}u. Section 4 gives r_i(z)=0 identically on every initially marked site. Since M(z)^{-1}=z^{-1}I+O(z^{-2}), each such site also has u_i=0, from the leading Laurent coefficient. At a marked site i with precisely one unmarked neighbor j, the i row of M r=u becomes

```math
0=u_i=-\sum_{k\sim_Q i}r_k=-r_j.
```


All other neighbor terms vanish identically; the diagonal term is zero. Thus r_j=0 and again its leading coefficient gives u_j=0. Iterate the zero-forcing sequence. All r coordinates vanish, so u=M r=0. The neighbor mask is unique; section 1 then completes the full graph.

The propagation works for the site-dependent rational diagonal potentials from arbitrary pendant forest shapes, not merely for a single constant adjacency operator. More generally the actual span of Laurent coefficient vectors of M^{-1} e_x for the probe sites, together with the two walk spaces and degree constraints, can certify uniqueness even when the probe sites are not a zero-forcing set. One may apply the same ternary-difference and leverage tests from section 3 to the enlarged known span. It is finite dimensional.

The theorem is a sufficient reconstruction class and a new use of the exterior cards as distinguishable spectral probes. It does not prove an arbitrary core admits these tags or a clean card. Attaching new tags to an arbitrary unknown graph would change its deck; this proof never uses such a transformation to infer the general conjecture. The hypotheses may overlap established separable-graph classes.

## 6. Prior art and audit

- [Krishnamoorthy and Parthasarathy (1981)](https://doi.org/10.1017/S1446788700017201), [full text](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/91BB778CB6BD641AD69EFDCCBB86C947/S1446788700017201a.pdf/on_the_reconstruction_conjecture_for_separable_graphs.pdf), Theorem 4.1 regular pruned center and Section 5 abelian cases. Section 2 above includes related classical reconstruction cases; no novelty for those.
- [Holton and Grant, Regular graphs and stability (1975)](https://doi.org/10.1017/S1446788700020735), definition and characterization of semi-stability. [Ivanov (2026), long pseudosimilarity chains](https://arxiv.org/abs/2609.00394) is a caution against assuming extension of arbitrary deleted-card isomorphisms.
- [Bondy (1969)](https://msp.org/pjm/1969/31-2/pjm-v31-n2-p02-s.pdf) and [Annweiler (2019)](https://publications.rwth-aachen.de/record/771369/files/771369.pdf), trunk and limbs. Earlier research checkpoint supplies common forest inventories.
- [Wang, Wen and Guo (2025), A Characterization of Generalized Cospectrality of Rooted Graphs with Applications in Graph Reconstruction](https://doi.org/10.37236/13610), [final paper](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/), Theorem 3, gives the general regular orthogonal bordering equivalence. Their work, [Godsil–McKay (1981)](https://doi.org/10.1016/0095-8956(81)90046-0), [Godsil, Controllable Subsets in Graphs](https://arxiv.org/abs/1010.3231), and the repository's earlier spectral-width theorem motivate the walk-space constraints. Tutte's ordinary-deck characteristic-polynomial reconstruction is used, not the unresolved polynomial-deck conjecture. The present argument is a transfer to decorated core completions and identifiable perturbations; it does not claim new general spectral identities.
- [AIM Minimum Rank Work Group, Zero forcing sets and the minimum rank of graphs (2008)](https://doi.org/10.1016/j.laa.2007.10.009) established the rule; [Monshizadeh–Zhang–Camlibel (2014)](https://arxiv.org/abs/1403.4868) relates it to strong structural controllability. Their results are not claimed new here. The specific input to propagation is the common dressed rational resolvent obtained from identifiable exterior leaf-pruning slices.
- Direct targeted searches of separable graph reconstruction, semistability, rooted spectral reconstruction, and zero forcing on 27 December 2026 located these closely related classical results but no exact clean-card pruning-probe criterion with arbitrary rooted-forest diagonal eliminations. This is a bounded comparison, not a priority determination. The 2025 spectral paper and [current pseudosimilarity research](https://arxiv.org/abs/2609.00394) leave general graph reconstruction open.

Audit: clean cards have all n(B)-1 surviving core sites, even if disconnected. F is recovered as a whole rooted forest, not from unlabeled detached trees alone. The full characteristic polynomial and complement polynomial arise from the full ordinary deck; exterior-pruned graphs for probes are identifiable by common complete forest-type histograms. Each probe relies on uniqueness of the entire original forest type globally and on a one-vertex weight decrement. The two resolvent columns for each probe use the same unknown mask, and the nonzero scalar division is justified by positive large-z walk expansions. Zero forcing uses the leading Laurent coefficient to deduce u_i=0 before propagating r_i=0; it is not merely a homogeneous-system argument with an uncontrolled right-hand side. Graphs without the stated hypotheses remain unresolved. No independent review, formal verification, main promotion or general solution.
