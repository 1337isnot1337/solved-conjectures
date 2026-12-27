# Transverse-rank obstruction for ambiguous spectral classes

**27 December 2026 research checkpoint.** Partial progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Under the clean-card and complete typed fingerprint hypotheses of [empty-type fingerprint completion](EMPTY-TYPE-FINGERPRINT-COMPLETION.md), we give a local rank certificate that can work even when the full response span is not controllable. This is a self-audited partial theorem, not an independently reviewed result or a resolution of the general conjecture. No priority claim.

## 1. The constant transverse matrix

Retain the selected clean surviving core Q, decorated base D, adjacency A=A_Q, and

$$
M(z)=zI-A-H(z),\qquad H(z)=\operatorname{diag}(h_i(z)),
\qquad R(z)=M(z)^{-1}.
$$

Let the partition Pi of surviving sites consist of the base spectral fingerprint classes, each contained in a single whole forest type. Assume that the deck determines each class response multiset by the compatibility tests of the two preceding notes. This includes the empty forest type. No assumption of independent permutability of the classes, or of full response-span rank, is made.

Write E for the subspace of real vectors constant on every class, and W=E-perp for its orthogonal complement. Thus W is the space of vectors whose entries sum to zero within every class. Write P_E,P_W for the orthogonal projections. Define the **constant transverse matrix**

$$
C=P_E A\vert_W: W\longrightarrow E,\qquad K=\ker C\subseteq W.
$$

Everything defining C is known from the selected clean card; particular mask values are not needed. In a rational basis for W and E one can compute its rank by ordinary rational elimination. The diagonal H(z) preserves both W and E, since its entries are constant within a class.

Let b,c be the restored-root binary neighbor masks of any two ordinary deck mates aligned on the same clean card, and write u=b-c and r(z)=R(z)u. Equality of the response multisets in each class implies equality of their sums. Hence r(z) belongs to W over the rational functions. Its coefficient of 1/z is u, so u belongs to W as well. Now apply P_E to M(z)r(z)=u. The terms z r and H r vanish under this projection, and so does u. It follows that

$$
C r(z)=0,\qquad r(z)\in K\otimes_{\mathbb R}\mathbb R(z),\qquad u\in K .
$$

In particular full column rank of C implies equality of the masks. This is a small constant-matrix sufficient certificate, not a claim that projecting arbitrarily onto a class preserves every known spectral constraint.

## 2. Exact structure of the nullity-one obstruction

Suppose dim K=1. If u is nonzero, r(z)=lambda(z)u for a rational scalar lambda(z) with lambda~1/z; otherwise the masks are identical. Expand at infinity:

$$
R(z)u=\frac{u}{z}+\frac{Au}{z^2}+O(z^{-3}),
$$

since each h_i(z)=O(z^-1). Comparing coefficients in r=lambda u gives Au=theta u for a real constant theta. As u has coordinates in {-1,0,1} and A is integral, theta is an integer (use a coordinate with |u_i|=1). Substitution in the entire rational Schur equation gives

$$
H(z)u=\big(z-\theta-1/\lambda(z)\big)u.
$$

Thus every vertex in the support of u has the same rational forest root-coupling function h(z). The support may have different actual forest types with the same h; no converse implication of forest isomorphism is asserted. In fact

$$
R(z)u=\frac{u}{z-\theta-h(z)}.
$$

Conversely a nonzero vector in K that is an A-eigenvector and supported on a common h has this rational response. This is a converse only for the linear class-sum constraints, not for the full response multisets, generalized spectra or ordinary decks.

We obtain an explicit necessary obstruction from the known one-dimensional line K:

1. K must admit a nonzero ternary generator u, with sum zero on each class. Such a generator is unique up to sign, and every nonzero mask difference must be one of these two signs.
2. The generator must be an adjacency eigenvector of the bare surviving core.
3. Every vertex in its support must have the same h(z).
4. If its support has size two, the two vertices are in the same class and the masks nevertheless yield isomorphic completions.

For item 4, orient u=e_i-e_j. For any k other than i,j the kth row of Au=theta u gives A_ki=A_kj. Thus the transposition exchanging i,j is a graph automorphism of Q, preserves the two equal whole forest types, and extends to the decorated base. Since b-c=u, this transposition sends b to c (all other coordinates agree). It extends to the restored root and its forest F. Note that identical external neighborhoods permit either adjacency or nonadjacency between i and j; both cases are covered.

The support must have even size because each class sum vanishes. Therefore a nonisomorphic ordinary deck mate under nullity one requires a balanced ternary eigenvector supported on at least four sites, all with the same h. If the known line fails any necessary test, the graph is reconstructible under the stated class-response hypotheses.

Even in the exceptional case, there are at most **two distinct literal binary completions** satisfying all the class-sum constraints for the given deck: any pairwise difference is a multiple of the single generator, and along any nonzero coordinate of the line a binary mask takes only two possible values. This does not imply the two possible completions have the same ordinary deck, and is not a construction of a counterexample.

The same statements work for a coarser subset of known class-sum probes, if they form a full partition refining forest types, whether or not individual response multisets of those classes were recovered. For example the unconditional entire forest-type partition from the marker-free theorem may be used as Pi. For the permutation arguments below, however, the full response multisets of the chosen classes are required.

## 3. A single unresolved class of size at most three

Suppose the full spectral partition has at most one non-singleton class S, of size two or three, and that response multisets of all classes are known. There is no full-rank or almost-controllability requirement. We show that every ordinary deck mate completing this clean card is isomorphic to the original.

The subspace W is the zero-sum space supported on S, of dimension at most two. If C is nonzero, K has dimension at most one. The only possible nonzero ternary vector of sum zero on two or three coordinates has support two, so section 2 resolves the nullity-one case by a twin transposition, and nullity zero by equality.

If C=0, A preserves W and, by symmetry, E. In particular for every vertex outside S the neighbors in S consist of either all or none of S: the adjacency row annihilates every difference e_i-e_j supported in S. Also the vector A1_S is in E, so the induced subgraph on S is regular. Every regular simple graph on two or three vertices is complete or empty (a 1-regular graph on three vertices is impossible by parity). Therefore every permutation of S extends to a graph automorphism fixing its complement, and preserves its whole forest type. The response-multiset match within S yields just such a permutation mapping b to c by their leading coefficients; the singleton coordinates agree. This proves the result.

This is a class-level criterion of arbitrary graph order, not a finite-order computation or a claim that all graphs satisfying it were previously unresolved. Unlike the full response-span criterion, it does not require the Laurent vectors of U and Rb to span the entire coordinate space. The case C=0 here uses a specific structural fact about S; for larger regular classes it would be wrong to assume all permutations act by automorphisms.

## 4. Two unresolved pairs with different forest coupling functions

Suppose instead that every non-singleton class is a pair and there are at most two such pairs. If there are two, suppose the two pairs have different h functions. Again the full class response multisets suffice for reconstruction, without the response-span condition.

Indeed match the rational responses by a class-preserving permutation P. On each pair it is either identity or transposition. If the responses at both sites are identical, choose the identity on that pair. On a swapped pair the response difference r=R(b-c)=Rb-P Rb is nonzero as a rational vector on that pair. The leading coefficient still gives c=Pb, though their two masks need not differ on every swapped pair in advance.

Let W_P be the minus-one space of this involution, spanned by one difference vector for each swapped pair, and E_P its orthogonal plus-one space. Then r and u belong to W_P, and H preserves both spaces. The proof of section 1 applies with these spaces, giving C_P r=0 for C_P=P_{E_P} A|_{W_P}. The dimension of W_P is at most two.

- If C_P=0, symmetry of A implies both spaces are invariant under A. Because P acts as plus or minus identity on the two spaces, P commutes with A and is an automorphism of Q. It preserves the attached forests and maps the masks as required.
- If C_P has full column rank, r=0, and therefore b=c.
- Otherwise C_P is nonzero with one-dimensional kernel. The argument of section 2 again gives r=lambda u, Au=theta u, and common h on the support of u. Since lambda is nonzero and r is nonzero on each swapped pair, u is nonzero on each of them. With two swapped pairs their distinct h functions contradict the common-h condition. With one pair the full-rank or zero cases already cover every possibility (and a two-site eigenvector in any case gives a twin transposition).

Hence in all cases the completions are isomorphic. This also handles a single unresolved pair, of course. If the two pair types have identical h functions, this argument does not exclude a nonautomorphic two-pair matching.

For clarity, the proof for C_P=0 uses the entire involution simultaneously, not an unsupported claim that each of its constituent transpositions is individually an automorphism.

## 5. A many-pair certificate with a single rank check

There may be arbitrarily many two-site classes. Let Q have q such classes, and orient each pair (i_j,k_j). Form the matrix Z whose rows are the singleton vertices x and whose columns correspond to pairs:

$$
Z_{x,j}=A_{x,i_j}-A_{x,k_j}.
$$

This ignores other rows of the transverse matrix and hence may be less powerful; the gain is an especially simple fixed-row test, independent of which pairs are swapped in a response matching.

Suppose the rank of Z is at least q-1. For the difference r of any two completions, the response matching in the preceding argument makes r zero on singleton sites, and opposite on each pair, so write r(z)=sum_j t_j(z)(e_{i_j}-e_{k_j}). At a singleton row the Schur equation has left side -Ar and right side u_x=0. Hence Zt=0 identically. If rank is q, r=0. Otherwise its one-dimensional kernel forces r=lambda u exactly as above, and the same three algebraic tests on the lifted line apply.

If the nonzero generator has at least two pair coordinates and their h functions are not all equal, reconstruction follows. If only one coordinate is nonzero, its lifted eigenvector is a twin transposition. In particular, pairwise distinct h functions across the q pair classes and rank at least q-1 guarantee reconstruction, regardless of the total size of Q. More generally any null vector whose nonzero entries cannot all be scaled to signs is excluded by binarity, and an equal-h null vector must still be an adjacency eigenvector after lifting.

The rank hypothesis is a sufficient structural condition, not a universal rank bound. It can hold despite substantial linear dependencies in the full response walk span. The condition is deck-computable from the selected card and the recovered class partition.

## 6. What remains in the two-pair exceptional obstruction

Suppose the previous two-pair argument reaches a nonautomorphic rank-one transverse case with both swapped pairs, so u=e_a-e_b+e_c-e_d after orienting them. Both pair types have the same h. Put e1=A_ab and e2=A_cd, and write the interpair adjacency matrix (rows a,b; columns c,d) as [[p,q],[r,s]].

The equation Au=theta u at the four vertices gives, by adding the coordinates of each pair,

$$
p+r=q+s,\qquad p+q=r+s.
$$

Thus p=s and q=r. Comparing the a and c equations gives e1=e2 and theta=-e1+p-q. In particular the induced four-vertex subgraph is invariant under simultaneously swapping a with b and c with d. Its structure alone cannot cause the commutator obstruction.

For each outside vertex x, Au=theta u gives

$$
A_{xa}-A_{xb}=-(A_{xc}-A_{xd}).
$$

It follows that x is either balanced within both pairs, or is adjacent to exactly one vertex in each pair with opposite u signs. If all outside vertices are balanced the simultaneous swap is an automorphism after all. Any remaining obstruction therefore requires at least one outside vertex with these crossed adjacencies. The signs and the interpair structure are necessary conditions, not sufficient for equality of full ordinary decks. In particular one cannot conclude that a switching construction satisfying this pattern is a reconstruction counterexample.

A possible next step is to use further ordinary core or exterior card isomorphism information to exclude this exact four-site pattern when the response-span argument fails. The present proof does not do that.

## 7. Prior art and audit

- [Godsil, Controllable Subsets in Graphs](https://arxiv.org/pdf/1010.3231), sections 1–2, establishes the classical walk-space and automorphism context. [Wang–Wen–Guo (2025), final paper](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/), Theorem 3 and subsequent reconstruction applications, give generalized rooted cospectrality and almost-controllable card criteria. Those apply independently; this local rank test is not presented as replacing those results or as disjoint from every known reconstructible class.
- [Godsil–McKay, Constructing cospectral graphs](https://users.cecs.anu.edu.au/~bdm/papers/GodsilMcKayCospectral.pdf), supplies the classical switching framework related to the balanced four-site pattern. That pattern by itself is not a new switching theorem.
- Same-day primary-source searches for generalized cospectral overgraphs, clean decorated cards, twin-pair obstructions, and recent reconstruction results did not identify an accepted general resolution. [Zinchenko, arXiv:2611.13728v1](https://arxiv.org/html/2611.13728v1) treats the number of distinct ordinary card types, not the number of base fingerprint classes of a selected decorated core. This is a bounded comparison, not a proof of priority.

Audit: the constant transverse matrix arises by projecting only on a genuine class-constant subspace preserved by the rational diagonal potentials. No invariance of the full resolvent under an arbitrary class permutation is assumed. Nullity one gives a common rational direction, and the Laurent comparison yields an eigenvector of A before the exact equation proves equality of h functions on its support. Equal h is not equated with equal rooted trees. A two-site eigenvector forces equal adjacency to every other vertex, which is enough for an actual transposition preserving the equal whole forest type. The single three-site case uses regularity only when C=0. In the two-pair case the involution is chosen to fix pairs with equal response functions; therefore every swapped pair is active if the response line is nonzero. The many-pair rank check uses only truly singleton rows. The four-site pattern is a necessary residual obstruction, not an ordinary deck match. These are restricted structural sufficient conditions and reductions; no independent review, formal verification, general solution or main promotion is claimed.
