# A Lorentz-signature adjacency difference is necessarily rank two

28 December 2026. Structural partial progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Extends [ORDINARY-RANK-THREE-EXCLUSION.md](ORDINARY-RANK-THREE-EXCLUSION.md) from rank three to arbitrary rank when either inertia index is one. This is not a corank-four closure, a resolution of Kelly–Ulam, or a new classification of signed graphs. Written self-audit only; no independent review, formal verification, or priority claim.

## Theorem

Let G,H be finite simple graphs on the same labeled vertex set. Suppose every matched vertex has equal degree and equal number of incident triangles in the two graphs. Write D=A_H-A_G. If D is nonzero, then either

- its rank is two, with one positive and one negative eigenvalue; or
- it has at least two positive and at least two negative eigenvalues.

In particular every rank-four difference of ordinary hypomorphic graphs, under any matching of deleted card occurrences, has inertia (2,2,n-4). More generally all ranks r>=3 of signature (1,r-1) or (r-1,1) are impossible, with no walk corank assumption. The conclusion at rank three was proved separately in the previous note.

## 1. Reduction to a single positive eigenvalue

It suffices to exclude a difference D of rank r>=3 with exactly one positive eigenvalue: negating D interchanges G and H without changing the hypotheses. A nonzero symmetric matrix of zero trace has at least one positive and one negative eigenvalue. In the one-positive case write D=Z J Z^T, with Z of full column rank r and J=diag(1,-1,...,-1), by spectral decomposition.

Every row z_i of Z is null for J because D has zero diagonal. Nonzero null vectors have nonzero first coordinate, and their spatial part divided by that coordinate is a Euclidean unit vector. The J-pairing of two such vectors is zero exactly when the two unit vectors coincide, equivalently their original rows are proportional. Also a row of D is zero exactly when the corresponding row of Z is zero, by full column rank of Z and invertibility of J.

Hence on its nonzero rows the undirected signed support of D is complete multipartite: parts X_1,...,X_m are the classes of proportional nonzero rows of Z. Distinct parts have all entries in {+1,-1}, since each cross pairing is nonzero and D is ternary. There are at least r parts because the rows of Z span R^r. In particular m>=3.

Choose a representative row in each part. Every row in that part is a nonzero real multiple of its representative. Pairing with a representative of any other part gives a number of absolute value one both before and after multiplication, so the multiplier must be +1 or -1. Let p_i be the signed vector with those multipliers on X_i and zero elsewhere. If eta_ij is the representative cross entry, then

```math
D=\sum_{i<j}\eta_{ij}(p_i p_j^T+p_j p_i^T).
```

For any three distinct parts, the principal matrix on three representatives has zero diagonal and nonzero off-diagonal entries +-1, and determinant 2 eta_ij eta_ik eta_jk. This nonsingular trace-zero principal matrix has at most one positive eigenvalue by restriction of the quadratic form; hence its inertia is (1,2), and its determinant is positive. Therefore every representative triangle has sign product +1.

Fix sign s_1=1 and s_j=eta_1j for j>1. The positive triangle product gives eta_ij=s_i s_j for all pairs. Absorb s_i into p_i. The exact difference now has the form D=P(J_m-I_m)P^T, where P has columns p_i and J_m here denotes the all-ones m-by-m matrix (not the signature matrix above). The matrix J_m-I_m has eigenvalues m-1,-1,...,-1 and is invertible. P has full column rank by disjoint nonempty supports, so range(D)=range(P) and m=rank(D)=r.

## 2. The difference forces balanced sign classes

Degree equality is D1=0. Since D is symmetric, its range is orthogonal to 1. By the preceding exact range equality each p_i is orthogonal to 1. Thus each part X_i has even positive size n_i, with exactly n_i/2 sites of either sign.

All edges within parts and all edges touching an inactive vertex (a zero row of D) are unchanged. For distinct parts, writing p_i(u),p_j(v) for the sign labels, binary edges necessarily satisfy

```math
(A_G)_{uv}=\tfrac12(1-p_i(u)p_j(v)),\qquad
(A_H)_{uv}=\tfrac12(1+p_i(u)p_j(v)).
```

Let X be the union of the active parts. Within X, triangles entirely in one part are unchanged. For triangles meeting exactly two parts, fix the edge within a part. If the two signs of its ends differ, no common neighbor in the other part exists in either graph. If the signs agree, exactly half of the other part supplies a common neighbor in each graph. Thus the number of triangles meeting exactly two parts is unchanged.

For three distinct parts i,j,k, a G triangle would require all three pairwise sign products to be -1, impossible. In H all three pairwise sign products must be +1, which holds precisely when the three signs agree. There are two sign triples, each with n_i n_j n_k/8 choices. Consequently

```math
t(H[X])-t(G[X])=\tfrac14\sum_{i<j<k}n_i n_j n_k>0.
```

The strict inequality follows from m>=3 and all n_i>0.

## 3. No exterior compensation

Every triangle with two or three inactive sites is individually unchanged. For an inactive vertex z, its incident count of triangles with exactly one inactive site is also unchanged in aggregate: subtract the unchanged triangles having another inactive site from its stipulated equal local triangle count. Sum this equality over inactive z; every triangle with exactly one inactive site is counted once. Hence total triangle difference outside X is zero.

The total triangle count, however, equals one third of the sum of all local triangle counts, so it must be equal between G and H. This contradicts the strictly positive internal difference above. It proves the one-positive exclusion for all r>=3. By interchanging G and H we also exclude exactly one negative eigenvalue with rank>=3; this establishes the theorem.

## 4. Consequences and limits

For ordinary equal vertex-deleted decks on n>=4, the full edge and triangle counts are recovered by summing the corresponding card counts and dividing by n-2 and n-3 respectively. On any alignment by matched card occurrences, subtracting each card count from its full count yields the degree and local triangle count of its omitted vertex. Thus the theorem applies to every such alignment. On n=3, the rank>=3 one-positive case would require at least three balanced parts (at least six vertices), and independently the matched card edge counts determine the graph.

In the ordinary walk space formulation, D has range contained in the common invisible K. For dim K=4 a nonzero D therefore has rank two or four; in the latter case its range equals K and its signature there is exactly (2,2). For higher corank the same theorem removes every Lorentz-signature candidate. This is a genuine additional restriction but does not exclude mixed signature with both indices >=2.

For example a simple rank-four difference with signature (2,2) can occur even between *isomorphic* pairs with pointwise degree and triangle equality. On each of two disjoint four-vertex blocks split the vertices into two balanced signed pairs. In each block G takes the two opposite-sign cross edges, H the two same-sign cross edges, and there are no other edges. Both graphs are four independent edges; D is the direct sum of two rank-two signed rectangles. This is not a nonisomorphic deck mate. It shows why the local data alone cannot prove that every rank-four difference vanishes.

## 5. Prior art and verification

The one-positive signed support classification is established: [Signed Graphs With Small Positive Index of Inertia, ELA 31 (2016), Theorem 3.1](https://journals.uwyo.edu/index.php/ela/article/download/1655/1655#page=4), and [Sun–Liu–Lan, A note on eigenvalues of signed graphs (2022), Theorem 1.4](https://doi.org/10.1016/j.laa.2022.07.010). The direct primary-source indexed statement of the former was accessible today, although the complete PDF direct open failed. The latter primary publication was accessible through its abstract/statement. The null-cone argument above is included for the exact application to D, rather than a new claim for that known classification. [Stanić, Characterization of signed graphs with rank at most four using star complements](https://doi.org/10.26493/1855-3974.3666.43a), accepted 31 July 2026, [primary manuscript](https://amc-journal.eu/index.php/amc/article/download/3666/2272), gives a full rank-four signed graph classification. This is relevant prior structure for the remaining mixed-signature branch. It does not identify graph-deck mates. [ProofAtlas's graph reconstruction research record](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) explicitly retains higher-rank ambiguity control as an open direction. Targeted searches today for graph reconstruction with signed adjacency differences, local triangles and inertia did not locate an accepted theorem resolving the remaining branch or this exact all-rank application; this is bounded search, not priority certification.

Self-audit: rank and each inertia index count multiplicity, and the sign reversal is an actual interchange of the two graphs, not an arbitrary switching of their original adjacencies. The sign absorption into p_i changes only a representation of D. A nonzero pairing forces absolute proportionality multipliers to one. Triangle product is fixed by restriction of inertia; invertible quotient is what permits each sign class's balance from D1=0. The complete triangle count uses only the original binary edges and includes all inactive-site triangles; no arbitrary exterior labeling or assumption on the full spectra. All fractions count sign-halves of even-size classes. The conclusion is restricted exactly to the stated signature and local data. No independent review or formal verification. Keep on research.
