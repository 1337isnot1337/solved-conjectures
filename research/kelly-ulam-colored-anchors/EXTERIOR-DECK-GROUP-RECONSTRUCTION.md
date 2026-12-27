# Exterior-deck reduction to colored-site and weighted feature reconstruction

**Research checkpoint, 27 December 2026.** Partial progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Written self-audit by Lyra; no independent review or formal verification. The general conjecture is open. The classical group-reconstruction and invariant-theory bounds used here are credited below. No priority assertion or claim that the sufficient graph classes are disjoint from earlier results.

Unlike the [monotone branch decoder](FOREST-INVENTORY-BRANCH-DECODER.md), these criteria do not require a 2-connected core, path suppression, markers, or a partition of the core into separated regions. They use only the exterior-deletion portion of the ordinary deck.

## 1. Exact joint forest inventories

Let G be a connected finite simple graph with nonempty 2-core B, e>=3 exterior vertices, and p>=2 different core vertices having nonempty attached forests. A forest at v is the multiset F(v) of rooted branches at v, excluding v. Its weight is its exterior vertex count. Write A=Aut(B), and for each vertex orbit O of A let p_O count the sites in O with nonempty forests. Identify B up to isomorphism.

By the [forest-inventory lemma](FOREST-INVENTORY-BRANCH-DECODER.md), every ordinary deck mate has the same B, e, p and p_O, and the same multiset of entire forest types within each orbit O. In particular, all core orbits can be aligned as literal orbits of a single representative B, independently of how individual vertices are labeled. The exterior-deletion cards are precisely those of maximum raw core order and occur e times. The rooted forest at a core site changes only when a vertex in that forest is deleted; other sites are unchanged.

Fix an A-orbit R of ordered tuples of k DISTINCT core vertices. Let j_O be the number of coordinates of any tuple in R belonging to O. The multiset of original forest weights on O is known. Define W_R to be the sum over O of the j_O largest weights in that multiset, including zeros as necessary. Every tuple in R supports total exterior forest weight at most W_R, and the same upper bound applies to every deck mate.

**Joint-inventory lemma.** If W_R<e, the ordinary deck determines, for every ordered forest word (F_1,...,F_k), the number h(F_1,...,F_k) of tuples in R whose full attached forests have exactly these types.

**Proof.** Write F for a forest word and w(F) for its total exterior weight. In each exterior-deletion card count tuples in R and their visible forest words; let C(F) be the count of word F summed over the e card occurrences. For words P,F define m(P,F) to count deletions of one vertex in the union of the forests of P producing F at the k same ordered core sites. Detached components are discarded as before. This is determined by the literal ordered types, without knowing the rest of the graph: only one coordinate forest may shrink, and all others are unchanged. It is zero unless w(F)<w(P). Then

```math
C(F)=(e-w(F))h(F)+\sum_{w(P)>w(F)}m(P,F)h(P).
```


Indeed, every original tuple of word P survives e-w(P) deletions with its full word unchanged; each deletion within the union has exactly one smaller word. All core tuples are present in all exterior cards, since the bare core is unchanged. The bound W_R<e makes every diagonal positive for all possible original words. Invert the finite system downwards in weight, starting at W_R. No unknown word of weight e can contaminate the equations. This proves the lemma.

The criterion W_R<e is equivalent to j_O<p_O for at least one orbit O. In particular it holds for EVERY root tuple of k<p positions, even if the attached forest at one of the included sites is very large. The recursion recovers exact full-type joint marginals, not just low-order rooted subtree counts. The use of ordered distinct sites ensures that repeated isomorphic forests incur their true multiplicities.

## 2. A colored occupied-site deck and a logarithmic obstruction

Let X be the set of pairs (v,F(v)) for which F(v) is nonempty, in the ground set of core vertex/forest-type pairs. It has exactly p elements, one per occupied site. A acts on this ground set by moving only v. The full A-orbit of X determines G.

The preceding lemma determines the complete (p-1)-deck of X under A, in the usual group-action sense. For a subset of distinct sites, choose an ordering; its A-orbit together with the ordered forest types is exactly the joint-inventory query. Converting ordered tuple counts into counts of unordered colored subsets only requires the known finite number of orderings with that A-orbit (equivalently, sum over all ordered forms and divide by k!). Queries with repeated sites have zero multiplicity in X. This gives all group-equivariant subset counts of order below p. Therefore the ordinary reconstruction problem on G reduces, in this class, to a colored-set reconstruction problem for A.

An orbit O whose entire forest inventory is constant has its exact type assigned to every site in advance; those site coordinates can be removed from the permutation representation. Let A_eff be the image of A on all sites in the remaining, nonconstant orbits. It is known from the common inventory. The constant orbit assignment is automatically fixed by every element of A, so equality of A_eff-orbits on the remaining coordinates is equivalent to equality of the full graph types. The reconstruction statements below may use A_eff in place of A.

**Theorem 1.** If two nonisomorphic ordinary deck mates satisfy the hypotheses, their distinct full forest assignment orbit sizes b_X,b_Y under A obey

```math
2^p\le b_X+b_Y\le 2|A_{\mathrm{eff}}|.
```


In particular G is reconstructible if p>1+log_2|A_eff|. If some constant orbit has a nonempty forest at each site, G is reconstructible without the inequality: choose the complete remaining nonconstant site list, whose total capacity misses the positive weight in that orbit, and apply the joint-inventory lemma.

**Proof.** Encode all full forest assignments on the nonconstant orbits by a Boolean vector, with a bit for each possible nonempty forest type at each literal core site. The all-zero bits at a site encode the empty forest. Full assignments are distinct vectors. Suppose independent uniform distributions on two disjoint A-orbits of full assignments have signed difference f. Every monomial in these bits of degree<=p-1 has expectation difference zero: its distinct sites lie in a tuple with W_R<e, and the exact joint-inventory lemma gives its orbit-average. Repeated bits reduce to one bit, and a product asking for two distinct nonempty types at the same site is identically zero. Thus f annihilates all Boolean monomials of degree at most p-1.

For completeness, a nonzero signed measure on a Boolean cube annihilating all monomials of degree at most d has support at least 2^(d+1). For d=0 it has total mass zero and at least two nonzero masses. For d>=1 select a bit varying on the support. Both restrictions to that bit are nonzero and annihilate the degree<=d-1 monomials on the others, by multiplication by the bit or by its complement. Induct separately and add the support sizes. The claimed support lower bound follows. Since f is uniform-positive on one orbit and uniform-negative on the other, its support has size b_X+b_Y. Each orbit size is at most |A_eff|.

For a constant nonempty orbit, the joint query on the full list of all remaining sites simultaneously determines its literal forest word up to A: the complete remaining-site list has a positive capacity deficit, and its ordered tuple orbit consists of exactly the relabelings induced by A. The constant orbit forests are then restored. This is also seen by comparing a card deleting an exterior vertex in a constant orbit, identified by its total weight deficit there, and restoring the common forest at every site of that orbit.

The Boolean support obstruction is the usual signed-moment proof of a finite-group set reconstruction bound, not a new general group-theoretic bound. The graph-specific step is the exact transfer from arbitrary rooted forest pruning to the colored occupied-site deck.

## 3. Additional criteria from known group reconstruction numbers

For a finite group A let r_N(A) be the multiset reconstruction number of its regular action on itself. By [Radcliffe and Scott, Reconstructing under group actions](https://people.maths.ox.ac.uk/scott/Papers/actions.pdf), Theorem 3, the multiset reconstruction number of any action of the same finite group is at most r_N(A). Our colored occupied-site X is a set, hence a special multiset. By section 2,

```math
p>r_{\mathbb N}(A)
```


is a separate sufficient reconstruction criterion. As usual one may use the effective action on a reduced set of variable coordinates when the constant orbits are already known. For cyclic A, r_N(A)<=6 by the finite abelian group reconstruction results of Pebody, cited explicitly in Radcliffe–Scott's introduction; hence p>=7 suffices independently of the trunk order and all forest sizes. For an elementary abelian group of rank r, r_N(A)=r+1, as recalled in [Pebody, Set Reconstruction on the Hypercube (2017)](https://arxiv.org/pdf/1607.05675), so p>=r+2 suffices. For rank r the support argument in Theorem 1 already gives the same latter bound. The multiset bound is not the sharper set-reconstruction number of the regular action; that sharper number must not be transferred to arbitrary actions without proof.

The absolute number p may be much smaller than e. The next criterion uses low-cost rooted features to exploit this difference.

## 4. Recover invariant polynomials in low-cost forest features

For each core orbit O choose a finite list of nonempty rooted forest pattern types P. At each literal v in O set x(v,P) equal to the number of subsets of its exterior vertices inducing P with v as the attachment root (v is not counted in P). Require the selected exterior vertices together with v to be connected; they then include every ancestor on the paths to v. Assign this coordinate weight w(P), the number of selected exterior vertices.

The pattern lists can be chosen solely from the common marginal inventories. For each O require that the vector of selected counts distinguish every pair of distinct full forest types in that inventory, including the empty forest when present. For instance all patterns of order at most the largest original forest in the orbit suffice: at the largest order with a nonzero count, the unique full type has count one. Smaller lists can be enough. For an orbit carrying forests of leaves alone, the order-one feature is the exact number of leaves and distinguishes arbitrary multiplicities. Constant orbits require no features. These choices are invariant under A.

Let m be the maximum feature weight selected, taking m=0 if all orbits are constant. The whole feature vector x determines the literal forest assignment, given the marginal inventories, hence its A-orbit determines G. This is not an assertion that the feature vectors of all abstract assignments in a larger vector space correspond to graphs.

**Weighted moment lemma.** Every A-invariant polynomial in the feature variables of weighted degree strictly less than e is determined by the ordinary deck.

**Proof.** The action permutes coordinates and preserves their weights. Thus every invariant polynomial is a linear combination of orbit sums of monomials in the coordinate basis, and it suffices to treat one such sum. Expand a monomial into counts of tuples of rooted induced exterior subsets, one chosen subset per coordinate factor in the monomial. Repeated choices and intersections are allowed, exactly as required by products of counts. The union has b exterior vertices, where b does not exceed the weighted degree. Count the tuples in the orbit sum grouped by b in each exterior card. The sum over translates is invariant under the chosen bare-core labeling.

Deleting an exterior vertex not in the union preserves each tuple, because every selected subset contains its paths to the core root and its rooted induced shape is unchanged. Conversely a selected rooted subset in an exterior card existed in the full graph, since induced adjacencies and core roots are unchanged. Therefore every original tuple of union size b contributes to exactly e-b exterior cards. Divide each union-size total by e-b and sum. All denominators are positive. This computes the invariant monomial sum, and hence every invariant polynomial of the stated degree. Overlaps are handled by the union, not by assuming disjoint selected copies.

If m=0 all forests are already determined. Otherwise the following sufficient conditions result.

- For any A, e>m|A| suffices. Given feature vectors in different finite A-orbits, choose a linear functional taking different values on all distinct vectors in their union; the coefficients of the polynomial product over g in A of (z-l(gx)) are invariant of ordinary degree at most |A| and separate the vectors. Their weighted degree is at most m|A|. 
- For finite abelian A, e>m D(A) suffices, where D(A) is its Davenport constant. Diagonalize each weight subspace into character coordinates over the complex numbers. Invariant monomials correspond to zero-sum sequences of characters, and every such sequence is a union of minimal ones of length at most D(A). Thus generators have weighted degree at most mD(A). The sharper general separating bound beta_sep(A) can be substituted for D(A), as in [Domokos (2016)](https://arxiv.org/pdf/1602.06597), Theorem 3.10. Indeed homogeneous ordinary-degree separating polynomials of degree at most beta_sep have weight at most m beta_sep.
- Also e>m r_N(A) suffices for any finite A. The coordinates x are nonnegative integers, so view them as a multiset on the feature-index ground set. Each k-subset multiplicity of that multiset up to A is a sum over a coordinate-multiset orbit of products of binomial coefficients in x(v,P). This is an invariant polynomial of ordinary degree at most k, hence weight at most mk. The weighted moment lemma supplies its k-deck for k=r_N(A) whenever the displayed inequality holds. Apply Radcliffe–Scott Theorem 3 again. In particular for cyclic A the threshold e>6m is sufficient, and for elementary abelian rank r the threshold e>(r+1)m suffices.

In each case A can be replaced by A_eff because coordinates on constant orbits are not required. The conditions are recognized from the marginal inventory and bare core. In the case of only single-leaf branches (arbitrary many leaves per site), m=1 suffices, so the last criterion can depend on the total number e of leaves, rather than the number p of occupied sites. It is stronger than the site criterion when few sites carry many leaves, subject to the shared group bound.

These results are sufficient criteria only. They do not assert that every deck mate can be distinguished by low-order rooted features with the specified cutoff.

## 5. Prior art and scope

- [Bondy, On Ulam's conjecture for separable graphs (1969)](https://msp.org/pjm/1969/31-2/pjm-v31-n2-p02-s.pdf), Section 3, and [Annweiler (2019)](https://publications.rwth-aachen.de/record/771369/files/771369.pdf), Theorems 2.3 and 2.12: classical reconstruction of the trunk, limb inventory and descendant-orbit criterion. The common core and forest inventory are used as inputs, building on the previous file.
- An important directly checked earlier result is [Krishnamoorthy and Parthasarathy, On the reconstruction conjecture for separable graphs (1981)](https://doi.org/10.1017/S1446788700017201), [full text](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/91BB778CB6BD641AD69EFDCCBB86C947/S1446788700017201a.pdf/on_the_reconstruction_conjecture_for_separable_graphs.pdf), Section 5, Theorems 5.2–5.4. They study deletion outside the pruned center, including transitive and intransitive abelian actions under their branch hypotheses and a cyclic transitive case with all nontrivial branches single edges. Their regular-center Theorem 4.1 also concerns the full deck. In the single-block core case their deletion model overlaps ours. The present abelian sufficient criteria must NOT be presented as new for cases already covered by those theorems. They also construct exterior-deck ambiguities using alternating groups; this supports the need for a group-sensitive bound rather than a blanket claim about the exterior deck.
- [Radcliffe–Scott (2005)](https://people.maths.ox.ac.uk/scott/Papers/actions.pdf), Sections 2–4, especially Theorem 3: established group-action multiset reconstruction and the method of features. [Pebody (2004)](https://doi.org/10.1017/S0963548303005807) computes finite abelian multiset reconstruction numbers, and [Pebody (2017)](https://arxiv.org/pdf/1607.05675) gives sharp regular-action set reconstruction for elementary abelian groups. The group bounds and feature methodology are credited rather than claimed new.
- [Domokos (2016)](https://arxiv.org/pdf/1602.06597), Theorem 2.1 and Corollary 2.6: separating monomials from zero-sum relation lattices, and Theorem 3.10 for the uniform abelian bound. The local feature evaluation uses the preceding weighted exterior-card counting identity.
- [Vince and Yang (1996)](https://people.clas.ufl.edu/avince/files/Reconstruction.pdf) and later permutation-group work on large branches are relevant; the attachment-inventory problem is classical. A source search identified work on series-parallel trunks and large-branch permutation criteria, but no exhaustive comparison of all their hypotheses has been completed. [Reconstruction and edge reconstruction of triangle-free graphs (2024)](https://www.sciencedirect.com/science/article/abs/pii/S0012365X23004399) records the unresolved ordinary conjecture; subsequent current research continues to treat it as open. Bounded searches of formal libraries and public proof records did not identify an accepted general proof. 

Audit points: the system for exact joint forest inventories is inverted only where no tuple can cover the entire exterior; the capacity is computed with multiplicities from common orbit inventories. The signed measure uses the full de-labeled profile orbit, not a chosen alignment per card. The feature vector is injective only on the known forest type lists; the weight bound is applied to invariant polynomials and tuple unions, not the full size of each original forest. These steps directly transfer established group-action methods to a broader explicit ordinary-deck setting. Some resulting sufficient graph classes may already be known via older structural arguments. No independent review or priority determination, no claim of a general solution, and no main-branch promotion.
