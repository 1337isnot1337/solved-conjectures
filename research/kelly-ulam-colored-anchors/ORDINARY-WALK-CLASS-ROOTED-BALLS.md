# Walk-class-conditioned local reconstruction from the ordinary deck

1 January 2027. Research checkpoint for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Written self-audit only; not independently reviewed or formally certified. This gives a sufficient ordinary-deck reconstruction criterion with repeated walk rows and a more general local-inventory theorem. It is not a solution of the general conjecture.

## 1. Input and marked-pattern interpolation

Let $G$ be a finite simple graph of order $n\ge3$, $A$ its adjacency matrix and $x=(zI-A)^{-1}\mathbf1$. The ordinary deck determines the multiset of full-graph walk functions $x_i$, including each omission's function. Use the determinant argument in Rutz, [28 December preprint, pinned Section 2](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex), building on Godsil–McKay. In particular the $r$ distinct nonzero rational functions $\xi_1,\ldots,\xi_r$ and their multiplicities $h_i$ are deck invariants. These are walk classes, not eigenvalues or walk rank.

Rutz's weighted counts lemma (which has no distinctness requirement) determines, for each fixed labelled induced pattern $F$ on $m$ vertices and positive integral exponents $e_a$ with $\sum e_a<n$,

$$W(F,e)=\sum_{\phi:F\hookrightarrow G\text{ induced}}\prod_{a\in F} x_{\phi(a)}^{e_a}.$$

We use only this lemma, not the claimed all-distinct reconstruction theorem. Its proof is by downward induction on unit-exponent pattern order using the exterior walk equation and then induction on total excess exponent; the top unit-exponent order $n-1$ uses the given omission inventory. No labelled survivor alignment is assumed.

Mark $t$ distinct ordered positions $a_1,\ldots,a_t$ of $F$. For a class-index tuple $\mathbf i=(i_1,\ldots,i_t)$ define

$$Z_{\mathbf i}(z)=\sum_{\substack{\phi:F\hookrightarrow G\text{ induced}\\x_{\phi(a_j)}=\xi_{i_j}\ (1\le j\le t)}}\ \prod_{a\notin\{a_1,\ldots,a_t\}}x_{\phi(a)}.$$

If $m+t(r-1)<n$, the weighted counts give all moments $\sum_{\mathbf i} Z_{\mathbf i}\prod_j \xi_{i_j}^{p_j}$, $1\le p_j\le r$. Over $\mathbb Q(z)$ this is a tensor product of invertible Vandermonde matrices times invertible column scalings (the $\xi_i$ are distinct and nonzero). Thus all $Z_{\mathbf i}$ are determined. Because every walk function is $z^{-1}+O(z^{-2})$, the coefficient of $z^{-(m-t)}$ in $Z_{\mathbf i}$ is the number of embeddings with the specified full-graph class labels on the marks.

The following stronger budget is useful when classes have unequal sizes. Order the $\xi_i$ in any deck-determined order. Let $\mathcal S$ be a deck-known set containing all feasible class tuples (at least exclude excess multiplicity beyond $h_i$, and exclude each class with full degree outside the interval $[d_F(a_j),d_F(a_j)+n-m]$). Use basis functions

$$p_i(X)=X\prod_{u<i}(X-\xi_u),\qquad p_{\mathbf i}(\mathbf X)=\prod_jp_{i_j}(X_j).$$

For $\mathbf i\in\mathcal S$, all terms in the corresponding weighted moment have total exponent at most $m+\sum_j(i_j-1)$. Its matrix on $\mathcal S$ vanishes unless the column tuple is componentwise at least the row tuple; diagonal entries are nonzero. A linear extension of this coordinatewise order makes the square matrix triangular, so it is invertible. The exact sufficient condition is

$$m+\max_{\mathbf i\in\mathcal S}\sum_j(i_j-1)<n.$$

If $\mathcal S$ is empty the requested counts are zero. In particular define $\beta_t$ as the sum of the $t$ largest entries in the multiset containing $h_i$ copies of $i-1$ (for $t\le n$). Then $m+\beta_t<n$ suffices even without using the internal degree restrictions. Putting large classes first can lower the bound. For two classes with minority size $b$, put the majority first: $\beta_t=\min(t,b)$. This is the positive-exponent rational-function version of the Newton argument already used for original degrees in [DEGREE-DECORATED-MOTIF-MOMENTS.md](DEGREE-DECORATED-MOTIF-MOMENTS.md). It applies even when degrees coincide but higher walk counts differ.

## 2. Class-conditioned joint ball inventory

Assume $r\ge2$, choose $t\ge1$ and $k\ge0$, and put $B=n-1-\beta_t$. Assume $t\le B$. Allow all ordered tuples of $t$ distinct roots, or restrict them by a fixed allowed set of induced adjacency patterns on the ordered roots, for example ordered adjacent pairs. For such a tuple $\mathbf v$, let $U_k(\mathbf v)$ be the graph induced by the union of its radius-$k$ balls, with the $t$ roots distinguished in order (distances to unreachable vertices are infinite). Assume each allowed union has at most $B$ vertices.

**Theorem.** The ordinary deck determines the multiset of these ordered-root union graphs, with the original walk class of each root recorded. The size hypothesis is itself recognizable from the ordinary deck.

**Recognizability.** Since $r\ge2$, $\beta_t\ge1$ and $B+1<n$. If an allowed union has at least $B+1$ vertices, grow a set of exactly $B+1$ vertices starting at the roots, adding vertices by nondecreasing distance to the root set. Every new vertex of positive distance has a predecessor in the set at smaller distance, so in the induced graph on the chosen set each vertex has distance at most $k$ to a root. Root adjacencies are unchanged. Conversely any rooted induced occurrence of such a pattern forces its image into the actual union, hence forces a union of size at least $B+1$. All unweighted counts of the finitely many such patterns of order $B+1$ are ordinary Kelly counts. Their simultaneous vanishing is equivalent to the hypothesis; no assumption on an unknown deck mate is needed.

**Recovery.** Enumerate the finitely many ordered-root pattern types $F$ of orders $t,\ldots,B$ in which each vertex is at distance at most $k$ from some root and the root adjacency rule is satisfied. For each allowed root-class tuple $\mathbf i$, Section 1 determines $N_{\mathbf i}(F)$, the count of labelled induced injections of $F$ into the full graph whose roots have those classes. For each union type $T$ let $c_{\mathbf i}(T)$ count ordered root tuples with exactly that union type and class tuple. Then

$$N_{\mathbf i}(F)=\sum_T \operatorname{inj}_{\rm roots}(F,T)c_{\mathbf i}(T).$$

Here $\operatorname{inj}_{\rm roots}$ counts injections preserving edges, nonedges and matching the ordered roots. To justify the identity, each injection of $F$ has a unique ordered root image, and the height condition forces its whole image into that root image's actual union. Injections with roots fixed have no additional choice of the root tuple. Ordered by decreasing order, the matrix is triangular: a larger graph cannot inject into a smaller one, and at equal order an injection exists only for the same rooted isomorphism type. Its diagonal is the positive number of ordered-root-fixing automorphisms of the type. Solve for every $c_{\mathbf i}(T)$ by back substitution.

This is a root-class aggregate rather than a claim about arbitrary named omission occurrences. In particular it is consistent with pseudo-similar vertices. No connectivity is needed for the counting proof, although disconnected graphs and regular graphs are already classically reconstructible. The $r=1$ boundary for the size recognizer above is deliberately not asserted, since $B+1=n$ there.

## 3. An adjacency assembly certificate without full survivor names

Take $t=2$, and only ordered edges as roots. Suppose every two-endpoint radius-$k$ union has order at most $B_2=n-1-\beta_2$. Also suppose every single radius-$k$ ball has order at most $B_1=n-1-\beta_1$. (The second assumption follows for every nonisolated vertex from the first; for isolates the ball is a singleton.) Both conditions are deck recognizable as above. For a vertex $v$ define its signature

$$\sigma(v)=\bigl(x_v,\ [G[B_k(v)],v]\bigr),$$

where the second component is its uncolored rooted radius-$k$ ball isomorphism type.

The one-root inventory yields the population $m_s$ of every signature $s$. From each two-root union type we can recover the individual rooted balls of both endpoints: if a shortest path from an endpoint has length at most $k$, all its vertices lie in that endpoint's ball, hence in the union; conversely a path inside the union is a path in $G$. The union therefore reports both signatures including their root classes. Summing the recovered ordered-edge union inventory by this signature pair gives directed edge counts $E_{st}$. For distinct signatures $E_{st}=E_{ts}$ is the ordinary number of cross edges; $E_{ss}$ counts each internal edge twice.

If all $m_s=1$, these quantities give the entire adjacency relation on the signature names. More generally, if each off-diagonal $E_{st}$ is either $0$ or $m_sm_t$, and each $E_{ss}$ is either $0$ or $m_s(m_s-1)$, every signature block is empty or full. The graph is the uniquely specified blow-up with these block sizes and clique/independent-set choices; hence any ordinary-deck mate is isomorphic to it. Neither uniqueness nor saturation is assumed for a mate: the counts enforce it.

For $k=1$ a simple sufficient size bound is $2\Delta\le B_2$, since the union of the two closed neighborhoods of an edge has size at most $2(\Delta+1)-2=2\Delta$. In this case rooted one-balls distinguish the graph induced on the neighborhood, not just a walk row. The criterion uses repeated classes without trying to align those repeated occurrences by the omitted card. It is a sufficient criterion, not a necessary condition or a universal reconstruction proof.

For general $t$, the same theorem determines all induced $t$-position counts decorated by these signatures whenever all corresponding radius-$k$ unions meet the budget: read the root adjacency matrix and the $t$ individual rooted balls from each decoded union and sum its multiplicity. This offers a route to further refinement when the signature blocks are not saturated. It does not assert knowledge of every parent-colored card.

## 4. Audit and attribution

* The input is the ordinary vertex-deleted deck only. Weighted counts are explicitly credited to Rutz's working preprint; this checkpoint does not depend on the later distinct-row theorem or give an independent review of it. Positive exponents, strict total exponent $<n$, and nonzero walk functions are necessary in the displayed interpolation proof.
* Gonçalves–Thatte, [arXiv:2312.17022v1, Sections 1–2, Proposition 2.2](https://arxiv.org/html/2312.17022), exhibit the obstruction to recovering arbitrary rooted counts at a specified omitted vertex, then derive the uncolored ball multiset when radius exceeds $k$. The triangular inversion is their established idea here applied to multiple ordered roots with full walk-class decorations. Our root aggregates do not remove their pseudo-similarity obstruction.
* The overlap assembly principle is classical: Mossel–Ross, [arXiv:1504.07682v3](https://arxiv.org/abs/1504.07682), and [Shotgun assembly of random graphs, Lemma 8](https://doi.org/10.1007/s00440-025-01380-x) explain recovery when neighborhoods uniquely identify their roots. The specific additional input here is the walk-class-conditioned **edge-union** inventory from the ordinary vertex deck, from which both endpoints are identified without coloring every survivor. The block saturation argument is elementary.
* Direct primary-source checks of the above papers and Rutz's pinned Section 2 found these component methods, not a verified identical combined bound and certificate. Searches covered ordinary vertex deck, rooted Kelly counts, walk-sequence-weighted rooted profiles and shotgun assembly. No priority assertion; this is a bounded search rather than an exhaustive literature review.
* General Kelly–Ulam remains unresolved in this campaign. In particular, large local unions can exceed the cost budget, repeated signatures can have unsaturated cross-blocks, and the weighted method does not recover individual arbitrary pseudo-similar roots. No independent mathematical review or Lean check has been performed. This is research only under the repository's consolidated publication policy.
