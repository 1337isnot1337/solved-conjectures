# Class-balanced reduction of rank-two discrepancies and pinned signed paths

31 December 2026. Partial research for Kelly–Ulam [#1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This treats **non-equitable** response classes of size at most two, at unrestricted walk corank. It uses the earlier general cyclic splitting (prior overlap attributed in [that file](RANK-TWO-CYCLIC-SPLIT.md)) and [weighted duplicate-class propagation](RANK-TWO-WEIGHTED-TWO-REPEAT-DIRECTIONS.md), itself based on [Rutz's earlier Section 2 weighted count lemma](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex). The general conjecture remains open; no priority claim.

## 1. Reduction to a discrepancy supported inside the response difference space

Let A,A' be actual aligned ordinary deck mates with common full response x and nonzero rank-two D0=A'−A. Write D for the space of constant vectors balanced on each full-response class (span of same-class vertex differences), and S=D^perp. Assume every response class has size one or two. There is no assumption that either matrix preserves S.

The rank-two signed rectangle theorem gives D0=pq^T+qp^T with disjoint signed balanced vectors p,q. Equality of all actual diagonal resolvents and full spectra yields the disjoint-coordinate cyclic split of the earlier file; in particular Ap=Hp−||p||² q/2 with Hp supported away from supp(q). The weighted edge argument in the propagation file proves at least one of p,q belongs to D; take p in D.

If q in D the discrepancy already lies in D on both sides. Otherwise p is the sum of disjoint signed pair differences p_j, one per active response class (each class size at most two); ||p_j||²=2. The general propagation lemma applies, with p_C=p_j for each active class, and gives

    h_j=A p_j+q ∈ D.

Its proof only needs the cross saturation on supp(q), does not assume that the entire D is invariant, and works with arbitrary spectators.

Let E=span(p_j), P its orthogonal projection and T=I−2P. T is the literal product of transpositions at those pairs; it fixes x, because both vertices of every transposed pair have the same full response. In particular B=T A'T is also an ordinary deck mate and has the same full x. Tp=−p,Tq=q. Write g_j=(I−P)h_j in D, since E subset D. Then

    (I−P)AP = (1/2) sum_j (g_j−q)p_j^T.

Expanding TAT−A=−2[(I−P)AP+PA(I−P)] now gives

    B−A = TAT−A−D0
        = −sum_j (g_j p_j^T + p_j g_j^T).

The right side vanishes on S and maps into D. This proves:

**Every actually aligned rank-two ordinary deck discrepancy when all response classes have size at most two can, by a literal pair relabeling on one mate, be reduced to a discrepancy supported on D.** It is not necessary that the relabeled discrepancy still have rank two, nor that the original card matching survive the relabel. We retain only the ordinary deck and common full x, sufficient below.

The same reduction works with larger classes if the balanced factor p has exactly one signed pair of sites in each of its active classes, since the general propagation statement supplies A p_j+q in D there as well.

## 2. Exact signed switching problem, including pins

Now start with any two ordinary deck mates A,B having common full response x, size-one or size-two classes, and (B−A)S=0. This includes the reduction above. Use the orthonormal basis of class constants s_i=1_C/sqrt(|C|) and signed pair differences d_i=p_i/sqrt(2) for all pairs. Write n=2m+s, with m pairs and s singletons, and blocks

    A = [[C,M],[M^T,F]],  B = [[C,M],[M^T,F']].

The quotient C and mixed block M are identical since the difference is supported D, but M need not vanish. Equal full x does not make an arbitrary response partition equitable.

The diagonal F'−F is zero: diagonal values on original vertices force every coefficient along d_i d_i^T to vanish. Between two different pairs, the difference of their binary two-by-two block can only be a multiple of [[1,−1],[−1,1]]; if nonzero, binary entries force the difference entries to be ±1 and hence the two blocks are opposite perfect matchings. In the orthonormal basis this means F_ij=±1 and F'_ij=−F_ij. Unchanged off-diagonals agree, including any fractional entries from non-equitable blocks. Thus F and F' have identical diagonal, off-diagonal support H, and absolute entry values. Define the edge ratio rho_ij=F'_ij/F_ij in {+1,−1} on H.

Call pair i *pinned* if its column M_i is nonzero. A class-preserving graph isomorphism is precisely a product of pair transpositions (every singleton fixed), and acts in the displayed basis by fixing all of S and negating chosen d_i. In fact every graph isomorphism between A and B must preserve these classes, since it preserves the entire full response x and every distinct class has a unique response value.

Therefore A and B are isomorphic iff there exist signs epsilon_i with

    epsilon_i epsilon_j=rho_ij for every edge of H,
    epsilon_i=+1 for every pinned i.

Necessity follows from literal conjugation of F and M. Sufficiency follows by the same conjugation, preserving C and M. Equivalently, every simple cycle in H has rho product +1, and every path between two pinned vertices in the same component has rho product +1. To see sufficiency, propagate signs from a root along a spanning tree; cycle products guarantee all nontree edges, and path products between pins allow choosing the common root sign to make all pins +1. These are exact conditions, not just spectral tests. In particular a forest H with at most one pin in each component immediately yields isomorphism at any discrepancy rank.

## 3. Detect a shortest bad pinned path by weighted ordinary homomorphisms

Assume H is a forest. A bad path connects two pinned vertices with rho product −1. If none exists, §2 finishes. Otherwise let h>=1 be the minimum bad path length. Suppose exactly one unoriented bad path of length h exists, with endpoints i,j. This, for example, holds whenever only one component of H has multiple pins and that component has exactly two pins. The unique shortest condition is applied only to bad paths; other paths at that length may exist.

Let f_a be the S-coordinate vector for the full coordinatewise power x^a, namely (f_a)_C=sqrt(|C|) x_C^a. Let X denote the diagonal matrix of full responses in the orthonormal basis, with each pair response appearing on both its S and D coordinate. Use a path graph with h+2 edges, weights a,c at its two ends and unit weights at the h+1 interior positions. Rutz's positive weighted homomorphism count is intrinsic for

    a,c>=1, a+c+h+1<n.

The count is f_a^T times the alternating A and X product times f_c, using endpoints in S. Expand in basis index sequences. A segment from S through M into D, following F edges (including unchanged diagonal loops) and returning through M^T, is an excursion; its endpoints in D must be pinned. On a forest the rho product of any nonzero F walk equals that on the unique simple path between its endpoints, since removing backtracks and loops does not alter the ratios. Thus a differing excursion must use at least h F steps. If it uses h, it must be precisely a shortest bad pinned simple path: any repetition or loop makes the simple path shorter than h. A differing excursion already costs h+2 edges including the two M steps; hence in a term contributing to the minimal weighted-path difference it uses the whole path, with no extra C steps or other excursion. All other terms match individually.

By the unique shortest bad path assumption the only remaining terms are its two orientations, yielding

    0=K(t) [U_a V_c+V_a U_c],
    U_a=f_a^T M_i, V_a=f_a^T M_j,

where K(t) is the difference of the two F sign-weight products along the oriented path, times the product of x at its h+1 D positions. It is nonzero because all edges on that path are nonzero, rho product is −1, and all x are nonzero rational functions. The factor may depend on t but is common to the two orientations.

Let r_i and r_j be the numbers of nonzero coordinates in M_i,M_j, respectively (class-constant basis coordinates). Both columns are nonzero because the endpoints are pinned. Also M^T f_0=0: the full degree vector A1 is constant within each response class, as follows from the second Laurent coefficient of x. The class responses are pairwise distinct; Vandermonde with the nonzero column coefficients times sqrt(|C|) therefore bounds the first positive nonzero moments U_a,V_c by a<=r_i−1,c<=r_j−1. The bilinear two-term expression cannot cancel at these first indices: if they agree it is twice a nonzero product, and otherwise the reversed term is zero at the smaller index.

Consequently the deck yields a contradiction whenever

    r_i+r_j+h−1 < n.

In particular this holds if the two mixed columns have disjoint support, since then r_i+r_j<=m+s and h<=m−1, so r_i+r_j+h−1<=2m+s−2=n−2. This proves the stated shortest pinned path exclusion without equitability or rank restriction. If more than one shortest bad pinned path exists, the difference is a sum of the corresponding bilinear expressions and the cancellation obstruction is not automatically resolved.

## 4. Scope and audit

The reduction uses actual aligned rank-two spectral structure only before the literal relabeling; after that the graph-intrinsic path counts and common x suffice. The mixed block M is not discarded, and fractional signed-block entries cause no problem because changed entries are necessarily matching sign flips and the unchanged ratios are +1. The path proof explicitly allows same-vertex diagonal F steps (unchanged) and multiple excursions; the total path length excludes any extra steps once a shortest differing excursion occurs. The zeroth moments vanish from actual common class degrees, not from an unavailable weighted count of a zero-weight path. The minimum nonzero moments use support class counts, and the strict cost is checked.

Source scope: the cyclic-split normal form has acknowledged prior overlap (ProofAtlas) and is used as a dependency, not a new discovery claim. Rutz's Section 2 weighted count lemma is the explicitly credited earlier tool. Earlier current signed-graph sources and distinction between vertex-sign-switching decks and ordinary vertex-deleted graph decks are recorded in the equitable-pair files. The fresh four-hour source and repository audit is [#156 comment8263434475](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8263434475). No identical non-equitable class-balanced reduction or pinned path criterion verified in bounded prior review; historical priority not certified.

A partial reduction and structural criterion, not unrestricted Kelly–Ulam or unrestricted rank-two reconstruction. The remaining issues are general signed support cycles and multiple/minimally overlapping bad pin paths, as well as larger response classes with multiple active sign pairs. Self-audited only, no independent or formal verification; retain on research.