# Kelly–Ulam: path packing and private-component moments improve the active-star threshold

2 January 2027. Direct written theorem and self-audit on the research branch, building on [ordinary multiband active-star reconstruction](ORDINARY-MULTIBAND-ACTIVE-STAR-RECONSTRUCTION.md). General Kelly–Ulam remains open; independent mathematical review and formal verification are not yet available.

## 1. Statement

Use the hypotheses and all the ordinary-deck extraction of the preceding note. In particular the stable degree bands and their erased skeleton are known, Γ is its band-preserving automorphism group, E is the set of potential simple cross-band edges, and D_v is the deck-visible active coordinate set at vertex v after filling the forced orbit blocks. The graph L of mutually active edges contains uv exactly when uv belongs to both D_u and D_v. If any D_v is empty, the preceding result reconstructs immediately.

For a graph L, let p_j(L) denote the maximum number of vertex-disjoint ordinary subgraphs isomorphic to the path on j vertices, not necessarily induced. Let p_*(L,Γ) denote the maximum number of mutually vertex-disjoint trees K in L satisfying all of the following:

* K has at least two vertices and is not a star.
* Its edge set has a distinct image under Γ that uses exactly the same vertex set and meets D_v for every v in that vertex set.

Waive the second condition for a spanning non-star tree. For the second condition only the erased, labeled skeleton, its group, and D_v are used, not the true cross-edge array. This is a finite test, even if its computation is expensive. Every eligible tree contains a four-vertex path, so p_*≤p_4≤p_3≤ν(L).

**Theorem.** Each of these successive bounds suffices for ordinary reconstruction, the last strongest:

```math
|\Gamma|<2^{n-p_3(L)-1},\qquad
|\Gamma|<2^{n-p_4(L)-1},\qquad
|\Gamma|<2^{n-p_*(L,\Gamma)-1}.
```

In particular the four-vertex-path bound has exponent n−p_4≥ceil(3n/4), in place of the previous universal exponent ceil(n/2). More precisely, any two distinct feasible array orbits with the same ordinary deck would each have at least 2^(n−p_*−1) distinct labeled arrays. Thus a certified smaller upper bound on the size of even one candidate orbit can substitute for |Γ|. The theorem applies against arbitrary same-deck graphs because the stable bands and their internal graphs are already recognized by the ordinary deck. There is no assumption that the comparison graph was pre-labeled.

## 2. Signed moments and full parity projections

Suppose two different feasible orbits give the same ordinary deck. Let f be the difference of their normalized uniform measures as functions on {0,1}^E. Their supports are disjoint, f is Γ-invariant, and all its marginals erasing D_v vanish. For a set T of cross-edge coordinates define

```math
m(T)=\sum_x f(x)\prod_{e\in T}x_e.
```

If T misses D_v for some v, then m(T)=0, since its integrand is a function of retained coordinates only. Some m(T) is nonzero: full binary indicator monomials with factors x_e or 1−x_e expand into these ordinary squarefree monomials and isolate individual points.

Choose an inclusion-minimal T with m(T) nonzero. For any pattern on T with one-set U and zero-set T minus U, inclusion-exclusion gives its f-marginal

```math
\sum_{U\subseteq B\subseteq T}(-1)^{|B|-|U|}m(B)
=(-1)^{|T|-|U|}m(T).
```

There are 2^(|T|−1) patterns of each sign, and every positive pattern requires at least one support point of the first orbit, each negative pattern one of the second. Consequently **each** orbit has at least 2^(|T|−1) points. This elementary parity argument is the group-action reconstruction mechanism of Alon–Caro–Krasikov–Roditty, not an original support lemma. Unlike a raw signed-support bound, it is also valid separately for each orbit, without assuming their sizes agree. We next show that any such test T has large cardinality.

## 3. Fixed weight excludes every doubly-private edge

All support points have the same total number q of present cross edges (known from the full edge count and the skeleton). Suppose e_0=uv in T is the unique coordinate hitting D_u and also the unique one hitting D_v. Put T'=T minus {e_0}. Multiply the identity sum_(e in E) x_e=q by the monomial for T', and sum against f. Since x_e²=x_e,

```math
0=\sum_{e\in E}m(T'\cup\{e\})-q\,m(T').
```

The last moment vanishes since T' misses D_u and D_v. Every summand except e=e_0 also vanishes: a single coordinate can hit both absent stars only if it is the one simple edge uv. Thus m(T)=0, a contradiction. This argument uses fixed total weight; the abstract alternating cube on a matching does not respect that weight.

Classify the coordinates of T as mutually active (hit both endpoints), singly active (hit exactly one), or inactive (hit neither). On all n vertices form the graph of the selected mutually active edges. Its connected components partition the vertices, including isolates. Charge each mutually active edge to its component and each singly active coordinate to the component of its sole hit vertex. Discard inactive ones from the count, which can only lower the counted cost. Every vertex is hit. An isolated vertex has cost at least one. A two-vertex component with only its mutual edge and no singly active coordinate would violate the preceding doubly-private identity, so its cost is at least two. Each larger connected component has cost at least its vertex count minus one, with equality only for a tree and no singly active coordinates. Every cost-saving component therefore contains a three-vertex path, and these paths in different components are disjoint. Hence |T|≥n−p_3(L). Section 2 proves the first bound.

## 4. All proper orbit-motif counts are available from the ordinary deck

For any fixed nonempty edge set B⊆E with s distinct endpoints, define the polynomial

```math
I_B(x)=\sum_{U\in\Gamma B}\prod_{e\in U}x_e,
```

summing over the distinct images, not over group elements with repetition. If s<n, its value is an ordinary-deck invariant in this multiband setting. In a card with completed marked skeleton, count the images U whose endpoints avoid the omitted vertex and whose cross edges are present. The count is invariant under changing the alignment by Γ, because the orbit is invariant and the marked vertex travels with the alignment. Sum over all card occurrences: every image with its edges present in a parent is seen exactly n−s times. Divide by n−s. This is a direct orbit-refined form of the classical subgraph-counting lemma.

In particular I_B is constant on both support orbits, with the same common value i_B. This remains true for any proper labeled motif B of the cross positions, including a star, a tree, or a disconnected set, independent of whether other cross edges on those endpoint vertices are present. These are non-induced monomial counts.

## 5. Exclude private components by orbit-motif identities

Let W be the vertex set of one of the cost-saving components from Section 3. Its selected mutual edges B form a tree on W, and no singly active coordinates hit W. Accordingly T'=T minus B hits none of the D_v for v∈W. If |W|<n, multiply I_B(x)=i_B by the monomial belonging to T', and sum against f:

```math
0=\sum_{U\in\Gamma B}m(T'\cup U)-i_B\,m(T').
```

The last term is zero. A summand can be nonzero only if U hits all D_v for v∈W. Since a Γ-image of B has exactly |W| endpoints and every active coordinate is incident with its hit vertex, any such U must have exactly W as its vertex set. Therefore, if the only such U is B, this identity forces m(T)=0. More generally any component saving a coordinate must admit a distinct such U. It is not sufficient that there be an abstract band-preserving permutation of W: the image has to come from Γ and hit the D_v.

A star B on W cannot have a distinct such image on W. For a star with at least two edges, its center is of a different band from every leaf (all edges are cross-band); hence the center is the unique vertex in its band within W. The Γ action preserves the band and the central degree of the star, so any image with endpoint set W has the same center and all the same leaves. For an edge the conclusion is immediate. Thus no **proper** star component can save a coordinate in a nonzero test.

For a spanning star B on the whole vertex set, the same conclusion holds by a separate deck invariant. Its center is the sole vertex of its band because every other vertex is a cross-band leaf. Its full original degree is consequently known from the parent degree multiset with band labels. The monomial of the spanning star is exactly the indicator that this vertex has degree n−1: all possible neighbors lie outside its singleton band. It is constant on both orbits, with the same value. If the saving component spans the skeleton, then T consists of its edges together with possible inactive coordinates; multiplying this fixed monomial by those inactive factors and summing against f gives zero, since the remaining factors miss all D_v. Hence a spanning star also cannot save a coordinate.

If a spanning non-star tree is the only saving component, the orbit-motif counting argument itself does not apply (n−s=0). However its edge set already admits a distinct image under Γ hitting all D_v, unless its orbit has size one among the hitting images. In the latter case a separate argument is needed, so for the strongest p_* criterion treat **every spanning non-star tree of L as eligible**, regardless of orbit ambiguity. Explicitly, in the definition of p_* above, waive the distinct-image requirement when K spans all n vertices. With this convention the argument is uniform. This exception does not affect p_4 or p_3, and prevents an unjustified spanning-motif reconstruction assumption.

Every saving component is therefore an eligible tree for p_* (with the spanning exception). Count the components exactly as in Section 3. Each nonsaving component costs at least its vertex count, each saving component costs exactly one less. Their number is at most p_*. Hence

```math
|T|\ge n-p_*(L,\Gamma)\ge n-p_4(L)\ge n-p_3(L).
```

The last two inequalities follow because a non-star tree contains a four-vertex path (its diameter is at least three), and that path contains a three-vertex path. The parity lower bound for each orbit proves all claimed reconstruction criteria.

## 6. Example and source audit

In the four-band example in the preceding note, L is K_(m,m) on bands 1 and 3 plus the isolated other two bands. Every four-vertex path in L uses two vertices in each side, and one can partition floor(m/2) pairs on each side into such paths. Thus p_4=floor(m/2). The previous matching exponent was 3m, while the new path exponent is 4m−floor(m/2), at least 3.5m. The example illustrates improved numerical strength of the sufficient condition on an infinite structural class, not a claim that this separates it from every other known reconstruction theorem.

Primary sources checked: [Alon, Caro, Krasikov, Roditty, Combinatorial Reconstruction Problems (1989), Theorem 2.1 and Remark 2.2](https://web.math.princeton.edu/~nalon/PDFS/Publications2/Combinatorial%20reconstruction%20problems.pdf) contain the prior minimal-test parity mechanism for group actions and connect it to null designs. Their setting is subsets with edge-style deletion decks, not this ordinary vertex-star extraction. [Thatte, G-reconstruction](https://arxiv.org/abs/math/0608071) supplies earlier group-reconstruction context. [Thatte, Some results and approaches for reconstruction conjectures (1994)](https://doi.org/10.1016/0012-365X(92)00061-U) credits Tutte's 1979 reconstruction of disconnected spanning subgraphs; [Thatte, Kocay's lemma and reconstruction](https://arxiv.org/abs/math/0507375) explains the proper-motif/product counting setup. We do not infer arbitrary **orbit-specific** spanning motif counts from those uncolored results. The new use here is the private-component identity from properly supported orbit counts, together with the active-star graph's path-packing support barrier, not a claim of priority for Kelly counts, group parity, or Kocay products. The earlier research active-star and two-sided orbit-marginal files are expressly reused. Focused searches did not identify an earlier source for this precise conditional criterion; priority remains uncertain. No claim is made that the thresholds are necessary, attained by fixed-weight orbit trades, or applicable without the multiband skeleton recognition.
