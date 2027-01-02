# Kelly–Ulam: disjoint orbit gluing and connected spanning test criterion

2 January 2027. Research-only positive reconstruction theorem, directly self-audited; no independent mathematical review or formal verification. Builds on the [ordinary multiband active-star extraction](ORDINARY-MULTIBAND-ACTIVE-STAR-RECONSTRUCTION.md) and [private-component moment bounds](ORDINARY-ACTIVE-STAR-PATH-PACKING.md). The unrestricted conjecture remains open.

## 1. A stronger criterion for independently symmetric skeleton atoms

Use the same ordinary-deck hypotheses: the parent's realized degrees are grouped into at least two nonempty bands, no two degrees in different bands differ by less than two, and within each induced band graph the set of realized internal degrees has gaps of at least two. More generally, any deck-certified stable partition with the completion property in the first linked note suffices. The full named erased skeleton S (the disjoint union of the internal band graphs) is recovered from the ordinary deck, as is its group Γ of band-preserving automorphisms. Each deleted vertex's skeleton can be restored on the fixed survivors. The unknown cross-edge coordinates are E; the complete parent is determined by its Γ-orbit on {0,1}^E.

Assume Γ is the full product of the symmetric groups on a partition into nonempty skeletal atoms W_i, each contained in a band. Equivalently, Γ acts independently by every permutation on each of its vertex orbits. This includes complete or edgeless bands, but also groups of independently permutable twin classes with no quotient permutations.

**Theorem.** If

```math
|\Gamma|=\prod_i |W_i|! < 2^{n-2},
```

then G is reconstructible from the full ordinary vertex deck against arbitrary same-deck graphs. It is enough to replace |Γ| by a certified upper bound on the labeled cross-array orbit size of one candidate. This general threshold exceeds the preceding four-vertex-path packing threshold whenever a packing with at least two paths could occur. No assertion that the bound is necessary is made.

**Corollary.** Under the same stable skeleton hypotheses, if each independent symmetric atom has size at most three, the ordinary graph is reconstructible. In particular, this holds when each degree band itself has at most three vertices and the distinct internal degrees within it have gaps of at least two. There is no bound on the number of bands or the order of the graph. Low orders use the established McKay theorem, not a new numerical search.

## 2. The recovered signed moments

Suppose two distinct feasible cross-array orbits yield the same ordinary deck. Write f for the difference of their uniform probability measures on the labeled cube. Its signed moments are

```math
m(T)=\sum_x f(x)\prod_{e\in T}x_e.
```

The argument in the earlier active-star note recovers all vertex-star-deleted marginals, including the sharper forced-bit version erasing only D_v. Consequently any support test T with m(T) nonzero hits every D_v, and its physical edge graph (V(S),T) covers all vertices. An isolated vertex would contradict the vanishing corresponding marginal. Also f is Γ-invariant, so m(gT)=m(T) for g∈Γ.

For each nonempty coordinate motif B with endpoint set of size s<n, the polynomial

```math
I_B(x)=\sum_{U\in\Gamma B}\prod_{e\in U}x_e
```

is constant on both candidate orbits with the same value: the ordinary deck recovers it by summing retained motif-orbit counts over all aligned, completed skeletal cards and dividing by n−s. We sum distinct images. This is the proper orbit-count extraction proved in the preceding path-packing note. It does not cover a general spanning B.

Finally, if T is inclusion-minimal with m(T) nonzero, the signed marginal on all its bits is exactly the alternating pattern with magnitude |m(T)|, by expansion of factors 1−x_e and vanishing of every proper-subset moment. Thus each candidate orbit realizes at least 2^(|T|−1) distinct patterns there and has at least this many full arrays. This is the classical group reconstruction parity argument of [Alon–Caro–Krasikov–Roditty, Theorem 2.1](https://web.math.princeton.edu/~nalon/PDFS/Publications2/Combinatorial%20reconstruction%20problems.pdf).

## 3. Disconnected spanning tests vanish under independent symmetry

Let T have m(T) nonzero. Suppose its **physical** edge graph on all n vertices is disconnected, and let its components have nonempty edge sets B_1,...,B_l with disjoint endpoint sets partitioning the whole vertex set. The edge sets are nonempty since T hits every vertex. Each B_j is proper, so the product of the I_(B_j) is a common constant on the two orbits. Expanding, summing against f, and using x_e²=x_e yields

```math
0=\sum_{U_1\in\Gamma B_1,\ldots,U_l\in\Gamma B_l}
     m(U_1\cup\cdots\cup U_l).
```

The sum of the endpoint cardinalities of U_j is n. If any two endpoint sets overlap, their union omits a vertex; this moment vanishes by the star marginal. In every surviving tuple the endpoint sets partition the whole skeleton.

For such a tuple choose g_j∈Γ with g_j B_j=U_j. Restrict g_j to the endpoint set of B_j. These restrictions have pairwise disjoint domains covering the skeleton and pairwise disjoint ranges covering it as well. Their union is a bijection of the full vertex set. Each restriction preserves the named atoms W_i because each g_j does. Therefore the union permutation belongs to the full product Γ. It carries T to the union of the U_j. All disjoint tuples consequently give the same signed moment m(T); at least the original tuple contributes, so the positive integer coefficient is nonzero. This contradicts m(T)≠0.

The physical graph of any nonzero test must therefore be connected spanning, so |T|≥n−1. In particular a minimal test requires each competing orbit to contain at least 2^(n−2) arrays by the parity argument in Section 2. Since each orbit has size at most |Γ|, the stated strict inequality proves reconstruction.

This argument must use the physical coordinate graph, not only the mutual-active graph. A singly active or inactive coordinate can physically touch both endpoints; the proof does not silently discard such edges when testing connectivity.

## 4. Consequences for small symmetry atoms

For atoms of size at most three, factorials satisfy j!≤6^(j/3) for j=1,2,3, so |Γ|≤6^(n/3). For n≥15 we have 6^(n/3)<2^(n−2): at n=15 this is 7776<8192, and the ratio decreases thereafter because 6<8. At n=14 the maximum product of factorials over size-one, size-two and size-three atoms is 6^4·2=2592<4096=2^(14−2). Indeed replacing two pairs by a triple and singleton increases the product, and replacing two singletons by a pair increases it; the maximum uses the largest possible number of triples, with the remainder paired if possible. Alternatively, for fixed number a_3 of triples the product is at most 6^a_3·2^floor((14−3a_3)/2), maximized at a_3=4. The finite arithmetic is a boundary check of the general theorem, not a new graph enumeration. For 3≤n≤13, [McKay, arXiv:2102.01942v4](https://arxiv.org/abs/2102.01942v4), already proved the general reconstruction assertion computationally. Thus the corollary holds for all orders.

If a band has at most three vertices, the internal degree-gap condition forces it to be complete or empty: on three vertices the two remaining graph types have internal degrees {0,1} or {1,2}; the assertion is immediate for smaller bands. Such bands are themselves independent symmetric atoms. More generally, a large band may have small independently symmetric classes of twins with a rigid size/type-preserving quotient, so the group-size conclusion does not require the bands to be small. The theorem applies only when the earlier ordinary-deck skeleton completion hypothesis also holds.

For mixed atom sizes the exact factorial inequality is often sharper than a uniform size bound. For example any distribution with sum_i (|W_i|−log₂(|W_i|!))>2 suffices. This is a property of the deck-recovered skeleton, independent of the unknown cross edges.

## 5. General groups: a disjoint-gluing certificate and linear moment screen

The symmetry hypothesis in Section 3 can be weakened on a motif-by-motif basis. For arbitrary Γ, take a disconnected spanning coordinate set T and partition its physical components into two or more nonempty groups with union edge sets B_i. If every endpoint-disjoint tuple of Γ-images U_i has union Γ-equivalent to T, then the same product identity excludes m(T)≠0. The condition only depends on Γ and the labeled motif decomposition; in testing it one can omit tuples whose union misses any active set D_v, since their moments vanish.

For a two-piece split B,C, a sufficient group test is that the subgroup Stab_Γ(B) (setwise edge-set stabilizer) is transitive on the admissible images of C with endpoint set the complement of the endpoints of B. To see this, use Γ to bring the first image back to B. The complement endpoint set is then fixed, and a stabilizer element brings the second image to C, so the union is Γ-equivalent to T. This is a verifiable sufficient condition, not a necessary equivalence.

A systematic strengthening works even when there are several relative placements. At edge degree d choose one variable M_Q=m(T) for each Γ-orbit Q of d-element coordinate sets T that hit every D_v. Orbits eliminated by the earlier private-component identities can be omitted. For each list of proper motif-orbits whose endpoint cardinalities sum to n and whose edge cardinalities sum to d, form a row with coefficient at Q equal to the number of ordered tuples of their disjoint endpoint images whose union belongs to Q. These are exact nonnegative integers determined by the skeleton. The product identity above shows that every such row annihilates the M vector: overlapping endpoint sets omit a vertex, and the omitted-column moments are zero. Disconnected spanning monomials need not be individually determined by one row; the rank of several rows is what matters.

There are additional valid degree-graded rows. Suppose all moments of cardinality below d are zero. Take any nonempty proper B with |B|≤d, and any coordinate set A with |A|=d−|B|. Multiplying the common invariant I_B by the monomial for A gives

```math
0=\sum_{U\in\Gamma B}m(A\cup U)-i_B m(A).
```

Here |A|<d and hence the right-hand subtraction vanishes. Terms U meeting A also have union cardinality below d and vanish. Terms missing an active star vanish. Thus the row coefficient for Q counts admissible U disjoint from A with A∪U in Q. This is another entirely deck-visible integer matrix, not a system requiring the unknown cross array as input. If the combined row matrix has full column rank over the rationals, all moments of degree d vanish. Otherwise only the columns that are forced zero by its row space may be discarded. Iterate from the degrees already excluded by the path-packing bound. If all degrees below a threshold d_0 are excluded, each competing orbit has size at least 2^(d_0−1) by Section 2, and the group upper bound can certify reconstruction. If every available degree is excluded, f is identically zero by expansion of full indicator monomials.

No polynomial runtime is asserted. This is an exact structural certificate in terms of proper-orbit multiplication coefficients, which can be computed without enumerating all complete candidate cross arrays. The independently symmetric case above makes the disconnected-product rows isolate each disconnected orbit directly.

## 6. Attribution, scope and limitations

Tutte's earlier reconstruction of disconnected spanning subgraphs, as described in [Thatte (1994)](https://doi.org/10.1016/0012-365X(92)00061-U), and the product-cover argument of [Kocay, discussed by Thatte (2005)](https://arxiv.org/abs/math/0507375v2), are the established framework for Section 3. We explicitly use their counting idea with the deck-recovered band skeleton and independently symmetric atoms; we do not claim independent priority for the ordinary disconnected-spanning count theorem. The distinction for general groups is that component placements need not glue to a single automorphism, which is why Section 5 uses stabilizers or exact coefficient ranks instead of asserting arbitrary orbit-level spanning counts. [Alon et al. (1989)](https://doi.org/10.1016/0095-8956(89)90016-6) is prior art for the group-action parity lower bound. [Stacho (1992), Reconstruction of graphs with certain degree-sequences](https://emis.muni.cz/journals/AMUC/_vol-61/_no_2/_stacho/stacho.html) uses different degree-sequence and reconstruction-matrix criteria; the accessible excerpts confirm the classical gap-based degree observations and a distinct-neighbor deletion-type criterion, but the direct PDF was inaccessible, so no complete priority comparison with its later theorems is claimed. Focused searches for degree-separated graph reconstruction, small repeated-degree bands, and group orbit subgraph counts did not establish this precise conditional theorem in another source; this does not prove priority. Earlier campaign results on twin-block orbit moments, two-sided skeleton margins, active-star and path-packing bounds are expressly reused.

The scope is the recognized multiband skeleton, not arbitrary ordinary decks with anonymous vertices. The proof does not claim that all degree classes or all bands in an arbitrary graph meet the completion assumptions. The small-atom corollary is an all-orders structural statement using prior finite verification only at small orders. The general Kelly–Ulam conjecture remains open.
