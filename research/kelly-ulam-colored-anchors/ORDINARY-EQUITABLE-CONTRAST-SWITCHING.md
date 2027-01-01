# Ordinary-deck reconstruction by equitable contrast and class-restricted switches

1 January 2027. Research checkpoint for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This strengthens the earlier spectral-width certificate when an equitable partition can be recovered from the ordinary deck, and provides a separate finite-motif criterion for potentially nonequitable classes. The underlying switch and transposition facts are classical, with precise attribution below. General reconstruction remains open. Written self-audit only, no independent review or formal verification.

## 1. The named margin premise

For a partition of the full vertex set into classes with canonical names, record, for each class $C$, the multiset of the vectors

$$q(v)=(|N(v)\cap D|:D\text{ a named class}),\qquad v\in C.$$

Suppose this inventory is determined by the ordinary deck. This does not require labeling surviving vertices of any particular card. Two deck mates can be relabeled to have the same named classes and the same vector $q(v)$ at each corresponding vertex, by matching occurrences separately within each class.

A **class-restricted switch** has four distinct vertices $a,b,c,d$ with $a,b\in C$, $c,d\in D$ (possibly $C=D$), edges $ac,bd$, and nonedges $ad,bc$. It removes the two edges and adds the two nonedges. It preserves every vertex's vector $q(v)$. Such switches connect every two realizations of the fixed labelled margin data: on each distinct-class block use Ryser's binary-matrix interchange theorem to match its row and column sums; on each diagonal block use the simple-graph degree-sequence switch theorem. Process blocks one after another, since each switch changes just its block and transpose (or just its diagonal block).

Call the row pair of a switch clean if $a,b$ have the same adjacency to all vertices outside $\{a,b,c,d\}$, and the column pair clean if the analogous statement holds for $c,d$. A clean row pair makes the switch precisely the transposition $(a\ b)$ of the full graph; a clean column pair makes it $(c\ d)$. This is Barrus, [arXiv:1110.4977v1, Lemma 2.1](https://arxiv.org/pdf/1110.4977), specialized to named classes. Both permutations preserve the classes, including when $C=D$. Therefore:

**Margin-switch criterion.** If every class-restricted switch of $G$ has at least one clean pair, then $G$ is determined up to named-class isomorphism by the inventory above. Indeed, start with $G$ and follow the blockwise switch path to any realization of the labelled margins. Every step is a class-preserving isomorphism, and the property that all class-restricted switches have a clean pair is preserved under such isomorphisms. Induction proves that the endpoint is isomorphic to $G$.

This is stronger than requiring all blocks saturated: some nonsaturated blocks may be nontrivial but all their permitted switches are just permutations. It is not a converse to the criterion: a switch without a clean pair may still be an isomorphism by a more complicated permutation.

## 2. A sharper residual spectral condition for an equitable partition

Suppose the ordinary deck determines the equitable partition's named class populations and quotient $B$, where $B_{CD}$ is the common number of neighbors in $D$ of every vertex in $C$. Examples of certified ordinary-deck input are the closed, adjacency-invariant weighted profile algebra of [ORDINARY-WEIGHTED-PROFILE-ALGEBRA.md](ORDINARY-WEIGHTED-PROFILE-ALGEBRA.md), or the case in which the full-walk-space span of the ordinary deck is exactly the span of its full walk-class indicators. In the latter case, its action by adjacency is known from the walk columns, hence the quotient and equitability are known; no assumption that the walk functions are distinct is needed.

Let $U$ be the span of the indicators and $K=U^\perp$ in the standard Euclidean inner product. Equitability gives $AU\subseteq U$, symmetry gives $AK\subseteq K$, and the residual characteristic polynomial is the known quotient

$$p_K(z)=p_G(z)/\det(zI-B).$$

The full characteristic polynomial is reconstructible from the ordinary deck (Tutte, or the Rutz determinant argument). If $K=0$, every class is a singleton and the quotient already gives the graph. Otherwise let $\ell,h$ be the extreme eigenvalues on $K$ and $\delta=h-\ell$. For two different vertices $a,b$ in one class set

$$s=(e_a-e_b)/\sqrt2,\qquad \epsilon=A_{ab}\in\{0,1\}.$$

Then $s\in K$ is a unit vector and $s^\top A s=-\epsilon$, so $\ell\le-\epsilon\le h$. Positivity of $(A-\ell I)(hI-A)$ on $K$ gives

$$\|(A+\epsilon I)s\|^2\le(h+\epsilon)(-\epsilon-\ell).$$

To check the identity, expand the polynomial inequality as $s^\top A^2s\le(\ell+h)(-\epsilon)-\ell h$ and subtract the squared Rayleigh mean $\epsilon^2$. This is the elementary spectral form of the Bhatia–Davis variance bound.

Coordinates $a,b$ of $(A+\epsilon I)s$ vanish. Its squared norm is exactly half the number of exterior vertices whose adjacencies to $a,b$ differ. In every class, the exterior differences of those adjacencies sum to zero: the original equal class counts subtract to zero, and in the class containing $a,b$ their contributions to that difference cancel. Thus every class contributes an integer number of units to this squared norm.

If $a,b$ are the row pair of a class-restricted switch, the two columns $c,d$ have opposite differences in one class, contributing exactly one unit. If there is any additional differing exterior vertex, there must be a second one with opposite difference, since the already used two contributions cancel in that class. The norm squared is then at least two. Hence the row pair is clean whenever the variance bound is strictly below two.

**Theorem.** The graph is ordinary-deck reconstructible if its deck determines such an equitable partition and quotient and

$$\max_{\substack{\epsilon\in\{0,1\}\\-\epsilon\in[\ell,h]}}(h+\epsilon)(-\epsilon-\ell)<2.$$

One may restrict the maximum further for each nonsingleton class to $\epsilon=0$ or $1$ when its internal block is respectively empty or complete. In particular, the theorem applies if $\delta<2\sqrt2$. Indeed, the product in the maximum equals $\delta^2/4-(\epsilon+(\ell+h)/2)^2$. At residual midpoint $-1/2$, it suffices that $\delta<3$. These strict criteria improve the earlier sufficient $\sqrt6$ width in the equitable setting. At equality no exclusion is asserted.

Proof: every permitted switch has a clean row pair by the variance argument. The margin vectors are given by the quotient. Apply Section 1. This proves graph isomorphism, not literal equality under an arbitrarily chosen alignment of repeated classes.

If the maximum is less than one, every pair within a class has identical exterior adjacency, since any difference contributes at least one unit. All such classes are twin blocks, recovering the elementary saturation case. Under the less-than-two bound the exterior differences of each pair are either zero or exactly two, so arbitrary nontrivial quotient blocks are allowed.

## 3. Cellwise variance bounds, without a small global spectral width

For equitable classes $C,D$, write $b_{CD}=B_{CD}$, $m_C=|C|$, and let $K_C$ consist of sum-zero vectors supported on $C$. The block $A_{DC}$ maps $K_C$ into $K_D$ by equitability, and its restricted transpose relation is exact. If $C\ne D$, the contribution of cell $D$ to the above pair variance is $\|A_{DC}s\|^2$. It has the upper bounds

$$b^{\rm comb}_{CD}=\min(b_{CD},m_D-b_{CD}),\qquad b^{\rm spec}_{CD}=\|A_{DC}|_{K_C}\|^2.$$

The first follows because two subsets of $D$ of the same cardinality $b_{CD}$ differ on at most twice that minimum. The second is the squared largest singular value on the contrast space. For $D=C$, exclude $a,b$ themselves and use

$$b^{\rm comb}_{CC}(\epsilon)=\min(b_{CC}-\epsilon,m_C-2-(b_{CC}-\epsilon)).$$

Only values $\epsilon$ realizable in the class are used. If the internal residual spectrum on $K_C$ has extremes $\ell_C,h_C$, the same variance proof applied to the symmetric block $A_{CC}$ gives the second bound $(h_C+\epsilon)(-\epsilon-\ell_C)$. If $K_C$ is zero there are no pairs to check.

All combinatorial bounds are deck known from the quotient. There are also direct deck-known upper bounds on the spectral ones: for cross blocks the squared Frobenius norm on the contrast space is

$$m_C b_{CD}-b_{CD}b_{DC},$$

by subtracting the squared singular value on the normalized constant vectors from the full sum of squared entries. For real finer bounds, higher trace moments can be recovered as follows.

Suppose each actual cell indicator has a known rooted profile expression of cost at most $c_C$ as in the previous note, and let $\gamma_C$ bound the cost of an expression with positive root exponent in each term. We may always multiply by $x/\xi_C$ when the cell's full walk function is $\xi_C$, giving $\gamma_C\le c_C+1$ and keeping the indicator exact. A closed alternating walk with $j$ positions in each of $C,D$, giving every position the associated indicator expression, has ordinary-deck reconstructible count when $j(\gamma_C+\gamma_D)<n$. This is a weighted homomorphism count with rooted attachments (no disjoint-image requirements); the count is $\operatorname{tr}((A_{CD}A_{DC})^j)$. At $j=1$ discard a duplicated edge, which does not change the binary adjacency product. Subtract $(b_{CD}b_{DC})^j$ to get the positive semidefinite contrast power sum $s_j$. It gives the exact upper bound $b^{\rm spec}_{CD}\le s_j^{1/j}$. If all moments through $j=\min(m_C-1,m_D-1)$ fit the budget, Newton identities recover the entire nonzero squared singular-value multiset, with zero roots padded to that dimension. If either class is singleton, this contrast block is zero already. Likewise the internal trace $\operatorname{tr} A_{CC}^j$ is obtainable when $j\gamma_C<n$ using a closed walk on $j$ class-marked positions ($j=1$: no loops, count zero). Subtract the constant eigenvalue $b_{CC}^j$. Moments through $m_C-1$ give the exact internal contrast spectrum. None of these estimates assumes the size of any local union of balls is small.

For each class $C$ and feasible $\epsilon$, sum over $D$ the integer floors of the minimum of all applicable nonnegative upper bounds on these individual cell contributions. Each pair contribution is an integer by equitability, so the floors are justified. Also take the floor of the global variance bound in Section 2 if available and use the smaller total. If this upper bound on the total is at most one for every feasible $\epsilon$, call $C$ **small contrast**. Singleton classes also satisfy that condition vacuously. Every switch with a row or column pair in such a class has that pair clean.

Thus it is sufficient that every nonsaturated cross-class block has at least one small-contrast class as an endpoint, and every nonsaturated diagonal block belongs to a small-contrast class. This is another recognizable sufficient reconstruction condition by Section 1, even if other classes have much larger variance. The conditions are not necessary.

## 4. An exact finite-motif certificate, also for nonequitable classes

Use the named margin premise of Section 1, whether or not the partition is equitable. Assume that the class indicators have rooted profiles with positive-root representations of cost $\gamma_C$. Exact class indicators are not essential here: a positively rooted profile which equals $x_v$ on the requested class and zero elsewhere is also sufficient for the vanishing tests below. Starting from any exact indicator expression of cost $c_C$, multiply by $x$, at cost $c_C+1$, to obtain one of this latter form.

For every pair of named classes $C,D$ (including $C=D$), consider a partially specified induced pattern consisting of:

- four distinct switch vertices $a,b\in C$ and $c,d\in D$ with edges $ac,bd$ and nonedges $ad,bc$;
- a witness $u$ outside these four adjacent to exactly one of $a,b$;
- a witness $v$ outside the four adjacent to exactly one of $c,d$.

The witnesses may coincide. Use the five-position pattern when they coincide and the six-position pattern when distinct. Enumerate both possible choices of adjacency direction; all unspecified pairs remain free. Mark the four switch positions by the chosen positive-root class profiles and put one factor of $x$ on each witness. The resulting weighted count is reconstructed when

$$2\gamma_C+2\gamma_D+2<n.$$

Here is a precise justification despite the attached patterns. Expand the rooted expressions, attach each to its corresponding core position, and multiply by the witness weights. Every graph position has positive exponent (the roots are positive by assumption); the total exponent is bounded as displayed. To impose nonedges on core pairs, expand the product of $1-A_{ij}$ factors. To impose distinct core images, use inclusion-exclusion over equal-image events of the core positions; merge any identified positions, sum their positive exponents and discard terms containing a loop. Duplicate edge requirements may be reduced to one because entries are binary. Attached noncore images need not be distinct and are not included in this injectivity test. Every remaining term is among Rutz's reconstructible weighted homomorphism counts. Because the unexpanded expression counts each actual occurrence with a positive product for sufficiently large real $z$, its vanishing as a rational function is equivalent to absence of that pattern. The coefficients used in expressing the class labels may have signs; positivity is used only after those expressions evaluate to their exact indicator (or positive multiple).

These are precisely the colored versions of the obstruction configurations in Barrus's Theorem 2.2, which ensures that a switch without either exterior witness is an isomorphism by transposition. The test recognizes that **every permitted switch has a clean pair** if the weighted counts for both witness cases and all class pairs vanish. Then Section 1 proves ordinary reconstruction under the named margin premise. No residual width bound, equitability, locality radius, or survivor alignment is needed.

One cheaper sufficient test for a given equitable class $C$ is absence of the six-position pattern consisting of two distinct class-$C$ vertices and four other distinct vertices each differing in adjacency to that pair. It has cost $2\gamma_C+4$. Its vanishing is exactly the statement that the class is small contrast in the actual graph (pair variance at most one); use it in the cellwise condition of Section 3 even if spectral estimates are not sharp.

For the original **degree partition**, the named margin premise holds unconditionally by the neighborhood degree lists from the ordinary deck, as explained by Barrus–Donovan, [arXiv:1507.08212v1, Section 1](https://arxiv.org/html/1507.08212). The earlier [DEGREE-DECORATED-MOTIF-MOMENTS.md](DEGREE-DECORATED-MOTIF-MOMENTS.md) gives direct proper-support interpolation for four original-degree marks, so the five/six-position obstruction tests work whenever the degree-decoration budget fits (in particular $6+4(r_d-1)<n$ for $r_d$ distinct degrees). This latter route does not require the walk-weighted alphabet. Barrus–Donovan's N-switch connectivity is another direct source for the degree-partition margin path; the added feature here is deck certification of the colored obstruction absence.

More general named margin distributions can come from the conditional profile-moment procedure of the preceding research note. If the partition has varying neighbor-count vectors within a class, align the two candidates by those vectors as described in Section 1. A clean switch acts by a transposition of two vertices in the same base class, whose row counts to every class necessarily agree (the two changed neighbors are in a single class). Hence this argument does not silently require equitability.

## 5. Illustration and audit

Take $m\ge3$ cliqued center vertices, each with $k\ge3$ pendant leaves, and no other edges. The center and leaf classes are equitable and distinct by degree. The only nonsaturated block connects the centers to the leaves. Every leaf pair differs to at most two other vertices, so the leaf class is small contrast. Thus Section 3 or 4 recognizes the margin certificate. On the residual space, the center contrasts couple to leaf contrasts in identical pairs via singular value $\sqrt k$ and have internal eigenvalue $-1$; the two eigenvalues solve $\lambda^2+\lambda-k=0$, with additional zero eigenvalues on the leaf residual. Hence the hidden width is $\sqrt{1+4k}$, unbounded as $k$ grows. This elementary family is already reconstructible by other means; it only illustrates why a one-sided small-contrast certificate is not logically implied by the global width bound.

Sources and scope:

- [Earlier main spectral-width proof](../../results/kelly-ulam-nonmain-spectral-width/PROOF.md) sets the preceding $\sqrt6$ switching criterion. The refined variance inequality is the standard Bhatia–Davis inequality, [A Better Bound on the Variance, DOI 10.1080/00029890.2000.12005203](https://doi.org/10.1080/00029890.2000.12005203), proved directly here by the spectral polynomial. The improvement uses *per-class* equitable balance to force pairs of exterior differences, not a new variance theorem.
- Michael D. Barrus, [On 2-switches and isomorphism classes, arXiv:1110.4977v1, Lemma 2.1 and Theorem 2.2](https://arxiv.org/pdf/1110.4977), already establishes the clean-pair transposition and the five/six-vertex witness configurations. They are not new here. Barrus–Donovan, [Neighborhood degree lists of graphs](https://arxiv.org/html/1507.08212), gives the corresponding degree-margin data and N-switch connectivity. The classical blockwise paths use Ryser ([DOI 10.4153/CJM-1957-044-3](https://doi.org/10.4153/CJM-1957-044-3)) and the degree-sequence switch theorem (see [Approximate Counting of Graphical Realizations](https://pmc.ncbi.nlm.nih.gov/articles/PMC4498913/)). 
- The positive-root homomorphism budget comes from Rutz's pinned weighted counting lemma, explicitly credited in the preceding algebra note. Direct primary source review of Barrus's actual Section 2 and Dell–Grohe–Rattan, together with targeted searches for equitable reconstruction, non-main spectral width and color-restricted switching, found these components. No verified identical combined ordinary-deck criteria were located. Priority is uncertain.
- Audit: $K$ uses ordinary Euclidean orthogonality, not the weighted Gram used to find the partition. Equitability makes the quotient factor of the characteristic polynomial exact. The Rayleigh mean is $-\epsilon$, including when the row pair is adjacent. Difference count ignores the two row vertices; all class sums remain zero. All bounds are strict where needed. A switch path need not itself keep the full deck fixed; it keeps the class margin data fixed, and inductive class-preserving isomorphism keeps the structural certificate valid. Spectral traces use repeated images intentionally; obstruction patterns demand distinct core images only. General Kelly–Ulam is unresolved, and no independent proof review or formalization has been performed.
