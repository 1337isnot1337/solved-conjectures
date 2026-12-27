# Synthetic boundary probes from the integer row lattice

**27 December 2026 research checkpoint.** Partial progress for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), under the [forward boundary extraction](FORWARD-EXTERIOR-BOUNDARY-TOMOGRAPHY.md) and [augmented transfer](LINE-GRAPH-BOUNDARY-COMPLETION.md) hypotheses. All nonempty forest sites X are canonically labeled and their principal dressed resolvent is known. Hidden sites Y have empty forests; m=|Y| is known. No independent review, formalization, priority claim or general conjecture resolution.

## 1. Synthetic binary observations are intrinsically certified by the ordinary deck

Let N be the binary X-by-Y incidence, A the unknown bare adjacency on Y, E(z)=(zI_Y-A)^-1, and W the matrix obtained by appending a row of ones to N. The previous note recovers the whole augmented transfer

$$
F(z)=W E(z) W^T
$$

from the ordinary deck, together with G_0=[z^-1]F=WW^T. Write d=W1_Y; this is the last column of G_0 and also its diagonal, since W is binary. The literal columns of W are not yet known.

For any integral coefficient vector c of the appropriate length define the unknown integer vector v=W^T c. Its squared norm and coordinate sum are known:

$$
\|v\|^2=c^TG_0c,\qquad \mathbf1_Y^Tv=c^T d.
$$

As t(t-1)>=0 for every integer t, equality of these two scalars is equivalent to every coordinate of v being 0 or 1. This is true for **every** binary factor compatible with the same G_0, not just the original one. We can therefore certify a synthetic binary observation v without knowing any individual Y label. Its weight is c^TG_0c. For two such observations c,b, and for the original observation rows, the complete exact transfer data are available:

$$
v^TE(z)W^Tb=c^TF(z)b,\qquad
W E(z)v=F(z)c,\qquad
Wv=G_0c.
$$

These are linear measurement combinations, not new graph cards or numerical eigenvector estimates.

In particular, if c^T G_0 c=c^T d=1, the synthetic observation is a single actual hidden vertex. The original incidence column Wv is known from its Gram product. Two such observations identify the same vertex if their Gram inner product is 1, and distinct vertices if it is 0. Hence deduplicate them using the known quadratic form. A negative unit vector (norm one, sum minus one) can be sign-reversed to this form.

There are finitely many distinct synthetic binary vectors of any given weight in the integer row lattice of W. In principle they can be enumerated from the data by quotienting the coefficient group by the integral kernel of G_0 and enumerating a bounded norm in a basis of this quotient. The kernel is primitive, since it is the kernel of the homomorphism c -> W^Tc into a torsion-free lattice. Thus the quotient is free abelian and its induced Gram form positive definite. This is a finite exact criterion; no efficiency claim is needed. The existence of enough explicit short-norm integral coefficient choices is already a sufficient certificate.

## 2. Unit observations permit boundary expansion on the hidden graph itself

Let S be any set of distinct hidden vertices identified by synthetic unit observations. From section 1 the principal block E_SS and all columns W E e_i for i in S are known, with labels given by the chosen observations. Their incidence columns W e_i are also known.

The induced graph A[S] follows from the z^-2 coefficients in E_SS. For each labeled i its full degree in the hidden graph is [z^-3]E_ii. Thus the number of its neighbors outside S is known. If i has exactly one such neighbor j, the same row propagation as in the forward tomography note (now with no forest potential on Y) gives, for every t in S,

$$
E_{jt}=zE_{it}-\sum_{k\in S,\,k\sim i}E_{kt}-\mathbf1_{i=t}.
$$

By symmetry we also know E_tj, and at t=j the same identity yields

$$
E_{jj}=zE_{ij}-\sum_{k\in S,\,k\sim i}E_{kj}.
$$

Label j by this forcing step without having to know its original fingerprint or identify it with a literal site in any card.

Crucially the observation columns propagate too. The column identity E(z)(zI-A)e_i=e_i, multiplied by W, gives

$$
W E e_j=zW E e_i-\sum_{k\in S,\,k\sim i}W E e_k-W e_i.
$$

Thus the enlarged principal block and the complete new observation column are known. Its leading coefficient at infinity is W e_j, whose original X rows give the entire X-to-j adjacency. Inductively repeat the step.

**Synthetic forcing theorem.** If the detected unit observations form a zero-forcing set of the hidden induced graph A, the complete labeled N and A are recovered. There is no assumption that N is determined by its Gram matrix, has full rank, or that the initially labeled X sites zero-force the whole bare core. This criterion requires the preceding ordinary-deck extraction of F, and does not assert that the unit set always forces.

For an arbitrary-order illustration, take Y to induce a path y_1,...,y_m, m>=3, and two nonempty boundary sites whose rows are respectively the all-ones row and the all-ones row with y_1 excluded. Both row weights are at least two, so no direct initial forcing step on the bare core from X is possible. The incidence N has rank two and for large m the full-rank/corank-one criteria are inapplicable. The difference of the two rows is the unit e_{y_1}; it is certified by the Gram and forces the entire hidden path. Attach distinct nonempty forest types to the two boundary sites, with at least three total exterior vertices, so their singleton boundary entries are available by the earlier matching tests. The core has minimum degree at least two. This is an illustration of a different sufficient hypothesis, not a claim that this family was not reconstructible by earlier classical techniques.

The propagation mechanism is the standard one-neighbor boundary inverse step (compare Burgarth 2017); its novel-purpose ingredient here is extracting synthetic unit observations from ordinary-deck transfer data, and propagating incidence to the original boundary rows as well.

## 3. Synthetic two-neighbor rows generalize the line-graph criterion

Enumerate the distinct certified binary observations of weight two, if any. Their pairwise Gram products are known; identical observations have inner product two. After deduplication their overlap graph (inner product one) is the line graph of a simple auxiliary graph T on Y. This T may have no edge row that appeared literally in N. Suppose T is connected and spans all m>=5 vertices of Y.

By the strong Whitney theorem cited in the preceding note, the edge-labeled line graph determines the synthetic incidence rows up to a common column permutation. (An alternative factor with the same line graph cannot omit any of the m vertices, since the nonisolated root has the same order.) Align this synthetic incidence matrix N_2 in all compatible candidates. For any row of W its products with these rows and its weight are known. The kernel of N_2 is zero for connected nonbipartite T, or the line spanned by the all-sign partite vector u for connected bipartite T. Thus:

- Nonbipartite T gives unique W immediately by full rank.
- Bipartite T leaves only the possible two rows given by the indicators of its two partite sets; any other row is unique from its endpoint sums. Unequal part sizes are distinguished by the row weight.
- If rank W=m-1, every W row lies in u-perp since the observed synthetic rows are in its row space. Neither partite indicator lies in u-perp. Thus all rows are unique even for equal part sizes. The full-support corank-one recovery lemma gives A from [z^-2]F=WA W^T.
- In the full-rank balanced bipartite case an already uniquely identified row with nonzero signed sum against u distinguishes every ambiguous row by its observed Gram product, as before. Such a row may be synthetic, not literal.

In all these cases W has rank m or rank m-1 with a full-support null vector. The first coefficient after G_0 therefore determines the symmetric zero-diagonal A, and the original X rows give N.

### An integer-lattice refinement of the last case

The edge rows e_i+e_j of a connected bipartite T generate over the integers precisely the lattice u-perp intersect Z^m. To see this, multiply coordinates by their signs in u, converting each edge sum into an oriented difference. Differences along the edges of any spanning tree generate every integer vector of sum zero, by successive leaf elimination. Conversely every edge difference has zero sum.

Since these edge rows lie in the integer row lattice Lambda of W, it follows that

$$
\Lambda=\{v\in\mathbb Z^m:\ u^Tv\in t\mathbb Z\},
$$

where t is the gcd of the signed sums of the rows of W; t=0 denotes the zero-signed-sum lattice. Indeed Bezout combinations generate every multiple of t as a signed sum, and the difference to any vector with that same sum lies in the edge lattice just proved. This equation is a lattice identity, not an assertion that every element is binary.

Suppose the part sizes are both r=m/2 and rank W=m. Then 1<=t<=r, since at least one literal binary row has nonzero signed sum and every binary row's absolute sum is at most r. If t<r, an indicator of t vertices in one side belongs to Lambda and is a synthetic binary observation. It is not a whole-side indicator, hence is uniquely recovered from its products with N_2, and has nonzero signed sum. It distinguishes all ambiguous rows. Thus the only residual balanced bipartite full-rank orientation ambiguity in this approach must have t=r. This claim is checkable without a prior ordering of the hidden vertices: after aligning the edge rows, every ambiguous signed sum has the same absolute magnitude whichever orientation is chosen, so the gcd is known.

If t=r, the original rows of W with nonzero signed sum are necessarily the whole-side indicators, and their mutual Gram products tell which ones use the same side. There are at most two possible W matrices relative to N_2, differing by a simultaneous reversal of all these side rows. Either may already be ruled out by the other transfer data. We next confine the possible residual case.

## 4. The two orientations require an actual signed adjacency eigenvector

Retain the residual t=r case above, with u entries plus/minus one and zero sum. Let

$$
Q=I-2uu^T/m .
$$

This is an orthogonal reflection. It fixes every balanced row and exchanges the two whole-side indicator rows. Hence if two compatible factors take opposite orientations then W'=WQ. They still have full column rank. From equality of the first moment W A W^T=W' A' W'^T and a left inverse of W, obtain A'=Q A Q.

Both A and A' are symmetric zero-diagonal adjacency matrices. Set a=u^T A u and tvec=A u. Directly expanding the reflected diagonal gives

$$
0=(QAQ)_{ii}=-4u_i tvec_i/m+4a/m^2
$$

because u_i^2=1 and A_ii=0. Thus u_i tvec_i=a/m for every i, i.e. Au=(a/m)u. In particular A commutes with Q, and A'=A. Consequently the opposite orientation is impossible unless the signed bipartition vector of the *auxiliary* graph T is an actual eigenvector of the hidden graph A. This condition can be checked on the unique linear reconstruction for either candidate orientation.

If that eigenvector condition does hold, the two W orientations may still give genuinely different decorated cores. Equal transfer is not equal ordinary deck; no general isomorphism or counterexample claim is made in this residual case.

## 5. Prior art and audit

[Chen–Song–Tao–Zhang, Symmetric Sparse Boolean Matrix Factorization and Applications, ITCS 2022](https://drops.dagstuhl.de/storage/00lipics/lipics-vol215-itcs2022/LIPIcs.ITCS.2022.46/LIPIcs.ITCS.2022.46.pdf) studies the same real binary Gram factorization problem (especially its average-case version), and explicitly connects the weight-two case to Whitney. [Bhattacharya–Godinho–Majumder–Singhi, arXiv:2104.14863](https://arxiv.org/pdf/2104.14863) treats hypergraph reconstruction from line graphs. [Burgarth 2017, Lemma 2](https://arxiv.org/pdf/1709.02932) gives the related iterative boundary-data recovery; [Whitney 1932](https://doi.org/10.2307/2371086) and the exact strong form in [Borel Line Graphs, Theorem 3.8](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/borel-line-graphs/4D1A37B022357B27ABFFD6C2C8ABA769) are classical. The elementary norm criterion, integer lattice operations and reflection algebra are not claimed novel separately. Direct source searches on 27 December did not locate this precise synthetic-observation method after ordinary-deck boundary extraction, but no exhaustive novelty determination is claimed. General Kelly–Ulam remains open (e.g. [Zinchenko 2026](https://arxiv.org/html/2611.13728v1) is restricted to two card types).

Audit: synthetic vectors are certified binary by an equality of norm and coordinate sum for integral coefficients, NOT by assuming every real linear combination of boundary masks is binary. The ones row is available from the prior coronal augmentation. Unit identities are invariant under any compatible factor, Gram deduplication labels only actual distinct coordinates. Hidden forcing determines the diagonal and all observation columns inductively, using known total degrees of the hidden graph. The synthetic auxiliary T is defined on actual Y coordinates and uses no assumption on A; connected spanning with at least five sites is a sufficient hypothesis avoiding strong-Whitney exceptions. The integer-lattice statement relies on connectedness and the integral spanning-tree edge basis, and t<r supplies a specific binary vector rather than inferring it from real rank. For the residual reflection, full column rank is essential to cancel W, and zero diagonal (not just trace) forces the signed eigenvector. The equal-h residual remains explicitly unresolved. No main promotion, independent review, or formal verification.
