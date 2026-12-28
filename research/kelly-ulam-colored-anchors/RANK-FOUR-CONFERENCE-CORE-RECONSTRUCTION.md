# The complete five-type conference core is reconstructible

28 December 2026. Structural partial theorem for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This proves reconstruction for the entire rank-four F3 signed discrepancy-core branch at full ordinary walk corank four, including repeated response rows, arbitrary class sizes and arbitrary exterior. It does **not** say that a rank-four difference of two isomorphic graphs is impossible, or resolve other signed cores, corank four generally, or the unrestricted conjecture. Written self-audit only; independent review and formal verification absent, no priority claim.

## 1. Exact theorem and signed conference core

Let G,H be finite simple graphs with equal ordinary multisets of vertex-deleted graphs. Align their vertex labels by matching deleted card occurrences, and write A,A' for their adjacencies. Let K be the common orthogonal complement of the all-ones walk space M, and D=A'-A. Assume dim(K)=rank(D)=4 and that the projective nonzero row-type core of D is the complete five-vertex signed conference core F3 of [Stanić, Characterization of signed graphs with rank at most four using star complements, Theorem 4.3 and Figure 1](https://amc-journal.eu/index.php/amc/article/download/3666/2272), up to switching isomorphism and signed twin blowups.

Then G and H are isomorphic.

The core has an explicit model C=J_5-I_5-2A(C_5), with negative edges the five-cycle and all other off-diagonal entries positive. To make its identification with the cited figure transparent: label the five displayed F3 vertices top-left, top-right, middle-left, middle-right, bottom by 1,2,3,4,5. Its three dashed negative edges are 15,24,25; every other pair is positive. Switching by signs (1,-1,-1,1,-1) leaves negative edges 12,13,25,34,45, a five-cycle. The matrix C has

```math
C\mathbf1_5=0,\qquad C^2=5I_5-J_5.
```

The first identity is immediate from two positive and two negative entries in each row. For the second, a diagonal entry of C² is four; for distinct indices the three summands in their offdiagonal inner product sum to -1, whether the pair are adjacent on the five-cycle or not (check by cyclic symmetry). In particular C has rank four and kernel span(1_5). These are facts about the signed discrepancy, not about either original graph's adjacency.

Write the five nonempty signed classes X_1,...,X_5 using an n-by-5 signed indicator matrix P, with i-th column p_i supported on X_i and entries sigma_u in {+1,-1} there. Exterior rows of P are zero. The factorization is

```math
D=P C P^T,\qquad K=\operatorname{range}(D)=P(\mathbf1_5^\perp).
```

The second equality uses injectivity of P on R^5, rank equality with K by deck extraction, and range(C)=1_5^perp. This signed representation absorbs switching into the column signs without changing the original graphs.

Let n_i=|X_i| and s_i=sum_{u in X_i} sigma_u. The equality of full matched degrees is D1=0, so C s=0 by injectivity of P. Hence all s_i equal a common signed imbalance s. We do **not** assume each class individually balanced at this point.

## 2. The invisible restriction is a scalar minus half the discrepancy

Since every pair of different core classes has a nonzero signed discrepancy entry, the cross blocks of the original binary adjacency are forced:

```math
A_{ij}=\tfrac12(\mathbf1_{X_i}\mathbf1_{X_j}^T-C_{ij}p_i p_j^T)\quad(i\ne j).
```

Here columns p_i,p_j and the ones vectors on the right are restricted to their respective classes when referring to the block. In particular A_ij p_j = s 1_{X_i}/2 - C_ij n_j p_i/2.

For a coefficient vector t in 1_5^perp, h=P t lies in K. The old adjacency A preserves K, by ordinary [deck extraction](ORDINARY-WALK-CORANK-TWO-RECONSTRUCTION.md); hence A h belongs to K. Its restriction to class X_i is

```math
(Ah)|_{X_i}
=t_i(A_{ii}p_i-s\mathbf1_{X_i}/2)
-\tfrac12p_i\sum_{j\ne i}C_{ij}n_jt_j.
```

This uses sum_{j ne i}t_j=-t_i. The right side must be a scalar multiple of p_i; choose t in 1_5^perp with t_i nonzero to conclude that A_ii p_i-s 1_{X_i}/2=a_i p_i for a real constant a_i. The exterior component of A h is zero by K invariance. Since A h is in P(1_5^perp), its five resulting coefficients sum to zero. Because 1_5^T C=0, that condition is sum_i a_i t_i=0 for every sum-zero t. Thus all a_i equal a common a.

Using D(Pt)=P C diag(n_i)t, we have proved the exact operator identities on K:

```math
A|_K=aI-D|_K/2,\qquad A'|_K=aI+D|_K/2 .
```

No scalar identity is asserted on the full space, where A,A' instead agree on M. The argument covers sign imbalance s nonzero and arbitrary unchanged edges inside each class.

## 3. Rooted cubic moments force all five class sizes equal

The ordinary matched deck gives equal full diagonal resolvents, hence equal respective diagonal powers, and A,A' agree on M. On K the two displayed operators have cubic difference 3a² D + D³/4. Since the diagonal of D is zero, the equality of cubic diagonals forces diag(D³)=0.

For any u in X_i an exact multiplication of D=P C P^T gives

```math
(D^3)_{uu}=2\sum_{j<k,\ j,k\ne i}C_{ij}C_{ik}C_{jk} n_j n_k .
```

This expression does not depend on the sign at u. If {l,m} is the complementary pair of indices to {i,j,k}, the product C_ij C_ik C_jk equals -C_lm. Indeed the product of all ten signed off-diagonal edges of C is -1, and the product of signs incident to any fixed vertex is +1. The product of the six edges between the complementary pair and the triple is therefore +1, since the product of incident signs at l and m counts their common edge twice. The asserted relation follows.

Divide the zero cubic diagonal equation at class i by the positive product of the four sizes n_j with j!=i. With r_i=1/n_i this gives

```math
\sum_{l<m,\ l,m\ne i} C_{lm}r_l r_m=0\qquad(1\le i\le5).
```

Summing these five equalities counts each pair three times and shows the full pair sum is zero. Subtract the i-excluded equality from the full one to obtain r_i(Cr)_i=0. All r_i positive, so Cr=0. The kernel of C is the all-ones line; therefore every n_i equals a common size m>=1.

Since P^T P=mI, the restriction of D to K is similar to mC|1_5^perp. There D²=5m²I, and the two eigenvalues of D are +m sqrt(5), -m sqrt(5), each twice (trace zero and rank four). It follows that A|K and A'|K each have exactly two eigenvalues a±m sqrt(5)/2, each with multiplicity two. The resolvent difference on the full space is

```math
E'-E=\frac{D}{(z-a)^2-5m^2/4}.
```

This uses the full equality on M and the scalar quadratic identity on K. It is the same scalar-pencil situation as [ONE-DIMENSIONAL-QUADRATIC-PENCIL.md](ONE-DIMENSIONAL-QUADRATIC-PENCIL.md), even though the space of diagonal-zero quadratic forms here need not be one-dimensional.

## 4. The singleton case gives an immediate isomorphism

If m=1, the equal imbalances s_i mean all five class signs are the same. The induced graph on their union is C5 in G and its complement in H, so they are isomorphic. Every exterior vertex has identical adjacency within each of the five active sites: its row is orthogonal to K, in terms of its cross adjacency to the signed classes. Indeed the exterior coordinate e_x belongs to K-perpendicular and A preserves that complement, giving P^T A e_x a multiple of 1_5; with singleton classes and common sign this means all five adjacency entries equal. Thus any isomorphism between the two five-cycles extends by identity on all exterior vertices. This case includes repeated full walk rows, as allowed in the theorem.

We can henceforth suppose m>=2 and, for the rest of the proof, not assume a graph isomorphism in advance.

## 5. Card permutations force balanced pairs

For m>=2 every nonzero vector of K has support on at least two whole classes, hence on at least four sites: a nonzero coefficient vector in 1_5^perp must have at least two nonzero entries. No two-site difference e_u-e_v belongs to K, so all full rational walk responses are distinct.

For any omitted vertex v in class i, the common scalar resolvent difference in section 3 changes the local paired fingerprints precisely at the union Y of the other four classes, which has size 4m. All full fingerprint lines have distinct slopes by the preceding paragraph. A cycle of an actual matched v-card isomorphism U may be compressed through unchanged points as in [the paired-card line-intersection argument](RANK-TWO-LINE-INTERSECTION-CYCLES.md). Each changed site lies in a compressed cycle of length at least three, since one-cycle self-pairs and two intersections of distinct lines are impossible. In fact each compressed cycle has even length, by summing its signed equal-magnitude changes, though we need only the no-one/two-cycle conclusion.

The two-eigenvalue case of the scalar-pencil lemma gives all invisible card eigenspaces simple at this active omission. Its proper orthogonal conjugator on K fixing e_v yields rank(U-U^T)<=4. Thus U has at most two conjugate nonreal eigenvalue pairs and at most eight sites in non-involutory cycles. Every changed site Y lies in such a cycle, so 4m<=8, implying m=2. Because |Y|=8, equality in the same budget means U has exactly two actual four-cycles on Y and only fixed points or transpositions elsewhere. There are no unchanged-site migrants in these two four-cycles.

The [double-conjugator saturation lemma](RANK-FOUR-NINE-TYPE-EXCLUSION.md), section 2, now gives

```math
K_v=\{h\in K:h_v=0\}\subseteq\operatorname{range}(U-U^T).
```

Its proof uses only a full-rank discrepancy on four-dimensional K and two invisible eigenvalues of multiplicity two with matched diagonal weights, not the nine-grid geometry. These hypotheses hold by section 3.

At opposite positions u,w of either actual four-cycle the skew range has opposite coordinate values. Thus h_u+h_w=0 for every h in K_v. But K_v=P{t: t_i=0, sum_j t_j=0}. If u,w belonged to two distinct remaining classes j,k, choose a third remaining class l distinct from j,k and take t_j=1,t_l=-1 with other coefficients zero. Then h_u+h_w equals the nonzero sign at u, contradiction. Hence opposite sites are the two vertices of the same class, with opposite signs (vary its coefficient freely in K_v). Since every class occurs among the changed sites for some other-class omission, all five classes consist of one plus and one minus vertex. In particular s=0.

The exact card permutation structure is therefore: for omission from class i, the eight sites of the other four classes lie in two actual four-cycles, each of which alternates between two class-pairs; opposite positions are the two members of one pair. The permutation induced on those four classes is a double transposition. Its within-pair sign multipliers in each swapped class pair have product -1, because squaring the four-cycle swaps both individual pairs. All positions outside Y are fixed or in transpositions. The within-class original edge indicators are all equal: section 2 with s=0 says A_ii p_i=a p_i, and for a balanced signed two-site pair the internal edge indicator e_i gives A_ii p_i=-e_i p_i, so e_i=-a for all i.

## 6. There is exactly one exterior vertex that distinguishes pair signs

For any exterior vertex x, e_x is perpendicular to K and so is A e_x by invariance. This implies P^T A e_x is a multiple of 1_5. In our paired notation put tau_x=A_{x,i+}-A_{x,i-}; it is independent of i and lies in {-1,0,1}. The primed value and all corresponding edges are unchanged since x exterior. Therefore:
- tau_x=0: x is adjacent to both or neither in each class, independently across classes.
- tau_x=+1 or -1: x is adjacent to exactly the same one sign in every class, the plus or minus sign respectively.

Fix any active omission v in class i, and let w be the surviving member of that class. The actual card permutation U maps Y onto Y and its complement onto itself. If some exterior x has nonzero tau_x, its neighbor set in Y consists of exactly one site of the same sign in each of the four intact pairs. The two four-cycles in U induce class swaps with opposite sign multipliers in each swapped class pair, as proved in section 5. Thus the image of that uniform one-per-class neighbor set consists of exactly one per class with two plus and two minus signs. In the new card, the only possible vertex outside Y with such a mixed one-per-class neighbor set is the surviving w: every exterior vertex has either uniform signs or both/neither in each pair. It follows that U maps every such x to w, and therefore there can be at most one exterior x with nonzero tau_x.

There must be at least one. Otherwise the five-dimensional subspace span(p_1,...,p_5) would be A-invariant: each internal pair preserves its signed vector, the cross checkerboard blocks send signed vectors to scalar multiples of signed vectors since all s_i=0, and there are no exterior components because every tau_x=0. All five vectors are orthogonal to full ones. For any h in this invariant subspace, symmetry gives h^T A^k 1=(A^k h)^T1=0 for every k, so the whole five-dimensional subspace would lie in K, contrary to dim K=4.

Let z be the unique exterior vertex with nonzero tau_z, and abbreviate tau=tau_z. Write E_0 for all other exterior vertices. For every active omission, U maps z to its surviving pair member w. Since outside Y all cycles are fixed or transpositions, U swaps z and w, and permutes E_0 among themselves. This exact conclusion holds for every class i and either omitted sign.

## 7. Port automorphisms and a switching sign character

Introduce six ports indexed 0,1,2,3,4,5: port 0 represents the singleton z; port i>0 represents the two vertices of class i. The vertices of E_0 form an ordinary induced graph, identical for G,H. Define a binary incidence relation from E_0 to the six ports: at port 0 use adjacency to z; at port i use adjacency to either member of pair i (equal because tau_x=0 for x in E_0). This relation too is unchanged between G,H. A port automorphism consists of a permutation of the ports together with a permutation of E_0 preserving its induced graph and this incidence relation.

Extend C to a complete signed six-by-six matrix S on the ports by placing C on ports 1,...,5, zero diagonals, and S_{0i}=S_{i0}=+1 for all i>0. For an ordinary active vertex use its physical pair sign. For z assign a virtual sign -tau in G and +tau in H. Then the adjacency rules between any two vertices in *different* ports can be written exactly:
- in G, adjacent iff the product of their signs (using G's virtual sign) equals -S_{jk};
- in H, adjacent iff the product of their signs (using H's virtual sign) equals +S_{jk}.

For two nonzero ports this is the forced checkerboard. For port 0 and class i, in G it says (-tau) sigma=-1 and in H it says tau sigma=+1, both equivalent to sigma=tau, exactly the actual z adjacency. No rule is needed between two vertices of the same port.

For each i>0 choose one actual deletion v in that class and one matched card isomorphism U_i. On the six ports it induces a permutation pi_i swapping 0 and i and double-transposing the other four ports. On E_0 it induces some permutation rho_i. By the equality of the ordinary card incidences, the pair (pi_i,rho_i) is a port automorphism of the described unchanged external structure. In particular, at the formerly two-member port i only its surviving member remains, but each E_0 vertex has equal adjacency to both, so that survivor still exactly records the port incidence. The singleton z and its swapped partner preserve their own incidences by the card isomorphism.

For each source port j there is a sign epsilon_j in {+1,-1} such that the H sign of an image survivor equals epsilon_j times its G sign: for a two-member port this is true for either orientation of its bijection, and for singleton ports choose the unique needed sign. All six ports have at least one surviving vertex. Equality of their cross-port edges in the actual card entails for every j!=k

```math
\epsilon_j\epsilon_k S_{\pi_i(j),\pi_i(k)}=-S_{jk}.
```

To justify this even for the two singleton ports, choose any survivor in each of the two ports. Its sign product is plus or minus one. Two equality tests against thresholds in {+1,-1} yield the same binary edge at that product if and only if the two thresholds are equal. Thus the identity holds for all port pairs. We call a permutation with such a choice of signs switching-anti; switching-preserving is the analogous identity with +S_{jk} on the right.

The group of port permutations having either property carries a well-defined homomorphism chi to {+1,-1}, with -1 for switching-anti and +1 for switching-preserving. To see closure and the character property, compose the permutations and their sign assignments, reindexing the second sign factors; the right-hand signs multiply. The inverse is similar. The two choices cannot hold simultaneously for the same permutation, because comparing them would give a sign switching taking S to -S without a permutation, impossible on a triangle: the three switching products multiply to +1 while negating three edges gives -1. This argument uses only that the six-port signed matrix is complete with nonzero offdiagonal entries.

Let Gamma be the subgroup of actual port automorphisms of the exterior structure generated by the five pairs (pi_i,rho_i). Its port-permutation image H_0 is a subgroup of the above signed permutation group, and chi is defined on H_0. All pi_i have character -1 and send 0 to i. In particular H_0 acts transitively on the six ports.

We claim there is a switching-anti port permutation pi in H_0 that fixes port 0. Suppose the contrary, so its stabilizer of 0 has character +1 throughout. Assign to each port j the sign chi(g) for any g in H_0 with g(0)=j; transitivity supplies such g, and the assignment is well-defined, since two choices differ by an element of the stabilizer. Port 0 has sign +, and every other port has sign - by its generator pi_i. But any generator of character -1 acts bijectively on the ports and reverses these assigned signs, by the homomorphism property. This is impossible when the two sign classes have sizes one and five. The claim follows.

Since H_0 is the image of Gamma, the anti permutation pi fixing 0 has a lift (pi,rho) in Gamma, an actual automorphism of the exterior incidence structure. By its signed relation, for j>0 the edge 0j gives

```math
\epsilon_0\epsilon_j S_{0,\pi(j)}=-S_{0j},
\qquad\text{so}\qquad \epsilon_j=-\epsilon_0
\quad(1\le j\le5).
```

Hence the sign multipliers on all five nonzero ports are uniform and cancel in every pair of them. The anti relation restricts to

```math
C_{\pi(i),\pi(j)}=-C_{ij}\quad(i\ne j,\ i,j>0).
```

This produces a class permutation that complements the signed core **and** respects the unchanged exterior incidence structure. The proof does not require a classification of the automorphism group of the conference matrix, or a consistent global choice of original card isomorphisms.

## 8. The full graph isomorphism

Define a permutation of the full vertex set from G to H by fixing z, sending every vertex of E_0 by rho, and sending each vertex of active class i with physical sign sigma to the vertex of class pi(i) with the **same physical sign** sigma.

This is an isomorphism:
- Among distinct active classes, G adjacency requires sigma sigma'=-C_ij, while the H image requires sigma sigma'=+C_{pi(i),pi(j)}=-C_ij.
- Within an active pair, the internal edge indicator is common to all classes and unchanged between G,H, as established in section 5.
- The distinguished exterior z is adjacent exactly to physical sign tau in each pair, so fixing z and keeping the physical signs preserves these edges.
- All E_0-to-class edges go to both or neither and are preserved by the actual port automorphism (pi,rho). The z-to-E_0 incidences are preserved because pi fixes port 0. The induced E_0 graph is preserved by rho by the definition of Gamma.

These cover every edge and nonedge. Thus G is isomorphic to H. Together with the m=1 case, this proves the theorem for all signed blowups of the five-type conference core.

## 9. Attribution and written audit

The signed core itself is part of Stanić's known [rank-four signed graph classification](https://amc-journal.eu/index.php/amc/article/download/3666/2272), accepted 31 July 2026, Theorem 4.3 and Fig. 1, DOI [10.26493/1855-3974.3666.43a](https://doi.org/10.26493/1855-3974.3666.43a). The prior quadratic-frame, card and higher-rank ambiguity directions are credited to [ProofAtlas's graph-reconstruction working record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/). Its full retained argument is unavailable. The new argument here is the deck-specific scalar invisible restriction, equal-size cubic condition, actual card cycle reduction and port-incidence character construction, not the signed matrix classification. Current bounded primary checks found no accepted full Kelly–Ulam resolution; precise priority of this restricted argument remains uncertain. No independent review, formal verification or general solution.

Self-audit:
1. The exact F3 model is obtained by a sign switch of the cited figure's signed complete five-vertex matrix; its C² identity is explicit. K=range D uses full rank and ordinary deck extraction. Equal s_i follows from C s=0, not claimed individual balance before the two-card cycle argument. 
2. The forced cross-block formula concerns the actual original binary edges. A preserves K, so the residual within each signed class must be proportional to its p_i for any t with t_i nonzero. The coefficient sum condition uses C's zero column sums and holds for all sum-zero t; it forces identical a_i even with nonzero s and unequal class sizes.
3. The cubic difference calculation is restricted to K and extends by zero to M where A=A'. Its diagonal vanishes by ordinary rooted diagonal equality. The complementary triangle sign relation uses the product of all ten signs and the two vertex incident products. Dividing by strictly positive four-class products and summing the five equations forces C r=0, not merely one global signed triangle condition. Equal sizes and the scalar two-eigenvalue pencil follow exactly.
4. Singleton case is genuinely isomorphic by a class permutation with identical exterior adjacency; no distinct-row assumption is needed there. For m>=2 the support lower bound on K excludes all repeated responses. At every active omission the two-eigenvalue pencil and actual card compression give 4m<=8; saturation gives exactly two four-cycles only at m=2, and contains all K_v using the earlier double-conjugator proof. Opposite sites in different classes are impossible by an explicit t with a third remaining coordinate available. Thus all pairs balanced, and the within-class edges are equal by section 2.
5. Exterior tau values derive from M invariance, not an assumption about exterior labels. A uniform-sign one-per-class adjacency maps to mixed signs under the two actual four-cycles; only the surviving singleton active w can have such a pattern outside Y. This proves uniqueness of possible z. Existence follows from the five-dimensional invariant signed-pair space if none exists, which would violate exact K dimension. Outside Y all cycles involutive so the actual permutation swaps z,w.
6. All six ports are present in every considered card, though two are singleton. External incidence at an omitted active class is recoverable from its sibling because E_0 has symmetric adjacency to each pair. The virtual z signs make the G and H cross-port rules exact; even singleton-singleton edge equality implies the signed threshold equation. A port anti-character is unique because complete signed triangles cannot be negated by a vertex sign switch alone, and it multiplies under composition. The group parity/color argument uses five specific card permutations each sending 0 to a different port, not assumed to generate any particular symmetric group. The anti stabilizer element has an exterior lift in the actual generated incidence automorphism group. Fixing port 0 forces uniform class sign multipliers, so the class permutation itself complements C. Choosing the same physical signs in the final isomorphism preserves the distinguished z adjacency and the unchanged external incidences.
7. The argument proves graph isomorphism in this complete five-type branch, not impossibility of a nonzero difference under arbitrary matched label alignment. Other signed cores and rank-two possibilities at walk corank four remain open. Keep on research pending independent review.
