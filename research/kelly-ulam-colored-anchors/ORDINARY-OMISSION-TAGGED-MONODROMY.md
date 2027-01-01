# Per-omission monodromy length tags and automorphism orbits from diagonal resolvents

1 January 2027. Research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). Strengthens [the single-mark local monodromy theorem](ORDINARY-ROOT-LOCAL-MONODROMY.md): if the equitable class of an omission is known, the diagonal resolvent supplies all its closed-walk moments with **no weighted-count budget**. The new part is an exact per-omission inversion of these moments through arbitrary uniform-fiber attachments, giving the monodromy orbit length and a refined automorphism-orbit quotient. Not a solution of the unrestricted conjecture; written self-audit only, no independent review or formal verification.

## 1. Classical diagonal input (and a simplification of the earlier note)

The ordinary deck determines the full adjacency characteristic polynomial $p_G$ (Tutte, or the determinant argument in [Rutz's pinned manuscript](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex), Section 2). For each actual card occurrence $G-v$, Cramer's rule gives the classical identity

$$((zI-A)^{-1})_{vv}=\frac{p_{G-v}(z)}{p_G(z)}=\sum_{k\ge0}(A^k)_{vv}z^{-k-1}.$$

Thus **all** rooted closed-walk moments are reconstructible at the omitted vertex, not merely their aggregate and not merely through order $n-1$. This is a standard spectral identity, e.g. Godsil–Smith, [Strongly Cospectral Vertices, arXiv:1709.07975, Theorem 3.1 and equation (3.1)](https://arxiv.org/pdf/1709.07975), used in the ordinary-deck context with the reconstructible parent polynomial. The omitted full walk function $x_v=((zI-A)^{-1}\mathbf1)_v$ is also known from the same card by Godsil–McKay's rooted walk reconstruction or Rutz's input lemma. Consequently any full walk class, or another class recoverably identified at each omission, has its entire local trace sum available just by summing the diagonal moments of those omission occurrences.

This corrects the cost interpretation of the earlier single-mark note: its positive-root weighted counting proof is valid for profile-defined classes known only as aggregates, but unnecessary when the class is already known at each omitted vertex. In the latter setting no class-marker expression, size budget or interpolation of root moments is needed. We do not infer that surviving vertices of a given card have been classified.

In what follows suppose the ordinary deck determines a named equitable partition and quotient $B$ and additionally associates the actual class $C$ of every omitted vertex to its card. Examples are the actual full walk classes whenever their equitable quotient is recognized, as in the earlier notes. The partition is assumed intrinsic: its names are graph invariants, so graph automorphisms respect the classes. Define $U$ as the span of the indicator vectors and $K=U^\perp$ in ordinary Euclidean inner product. Both are adjacency-invariant. For a vertex $v$ in class $D$ of size $m_D$, the quotient contribution to its $k$th diagonal moment is

$$\langle P_Ue_v,A^kP_Ue_v\rangle=\frac{(B^k)_{DD}}{m_D}.$$

Indeed $P_U e_v=\mathbf1_D/m_D$, and the normalized class-indicator representation of the quotient is diagonally similar to $B$. The contribution from any other connected component of the mixed class graph on $K$ vanishes; complete and empty cross blocks vanish on contrasts.

## 2. Unicyclic core and arbitrary uniform-fiber attachments

Assume a mixed component is of the type of [ORDINARY-UNIFORM-FIBER-QUOTIENTS.md](ORDINARY-UNIFORM-FIBER-QUOTIENTS.md): unique simple cycle of length $L\ge3$, all cycle classes of common size $m\ge2$, each core block a matching or complement of matching, all internal cells clique or independent, and all off-cycle branches directed away from the core with a uniform-fiber function on each edge (possibly encoding nonneighbors). Normalize the selected matchings on the cycle except one, giving a permutation $P$ at the exceptional edge, and let $S=\pm1$ be the product of the signs of the cycle edges. If two core classes are related by the chosen tree paths, identify their monodromies by transport; reversing orientation inverts the permutation and does not affect fixed-point tests.

Write $C_0,C_1,\ldots,C_d=D$ for the unique path from the nearest core class to a specified class $D$ in the component; $d=0$ is permitted. On the edge from $C_{i-1}$ to $C_i$ its selected function sends children to parents and has constant fiber size $t_i=m_{C_i}/m_{C_{i-1}}$. Let

$$T=\prod_{i=1}^d t_i=m_D/m,\qquad T_{i,D}=\prod_{a=i+1}^d t_a.$$

Empty products equal one. For a vertex $v\in D$ let $u$ be its ancestor vertex in the core class $C_0$ under these functions. We will recover the length of the $P$-orbit of $u$ directly from the omission of $v$; the actual identity of $u$ need not be reconstructed.

On a uniform-fiber edge, the function matrix $F$ satisfies $F^\top F=t_iI$. The normalized inclusion $L_i=F/\sqrt{t_i}$ is isometric, preserves normalized constants, and carries $K_{C_{i-1}}$ into $K_{C_i}$. The residual edge block is its signed scalar multiple $\pm\sqrt{t_i}L_i$, and the reverse block is the transpose. Thus

$$K_{C_i}=L_iK_{C_{i-1}}\oplus W_{C_i},\qquad W_{C_i}=\ker L_i^\top.$$

The latter equality is in the child coordinates: the full domain of $L_i$ includes constants, so its transpose kernel is contained in the child contrast space. Its orthogonal projector is $I-L_iL_i^\top$, whose diagonal at every child coordinate is $1-1/t_i$.

As in the preceding spectral decomposition, each off-cycle birth space $W_E$ propagates isometrically through all descendants, giving invariant subspaces corresponding to the scalar weighted descendant tree on classes rooted at $E$. Call this known scalar matrix $Q_E$; each diagonal is $-1$ or $0$ for internal clique or empty cell, and edge weights are the signed $\sqrt{t}$ factors. The transpose across the edge upward from its birth class vanishes. Distinct seeds give orthogonal spaces, and at each class the recursive splitting spans the entire contrast space. The remaining component is seeded by the core contrasts, with permutation matrices on the core edges and scalar weights on the attached trees.

## 3. Exact local diagonal subtraction

Fix any integer $k\ge0$. On the birth subspaces of class $C_i$ for $1\le i\le d$, the projection of $e_v$ has squared norm

$$T_{i,D}^{-1}(1-1/t_i).$$

To verify this at the coordinate $v$, the transpose of the composite normalized inclusion from $C_i$ to $D$ sends $e_v$ to $T_{i,D}^{-1/2}e_{u_i}$, where $u_i$ is its ancestor at $C_i$. Project this coordinate to $W_{C_i}$ and use the diagonal of its projector just computed. Each of the resulting seed-coordinate basis vectors acts by the same scalar descendant matrix. Therefore the total contribution to $(A^k)_{vv}$ from these birth subspaces is

$$\sum_{i=1}^d \frac{1-1/t_i}{T_{i,D}}(Q_{C_i}^{\,k})_{DD}.$$

A birth subspace outside this ancestor path has no coordinate at $D$ and contributes zero. All terms in this sum are known from the quotient, including the fiber sizes and matrix entries; they do not depend on the choice of any actual parent or labels.

Define the remaining local diagonal moment

$$U_{v,k}=(A^k)_{vv}
-\frac{(B^k)_{DD}}{m_D}
-\sum_{i=1}^d\frac{1-1/t_i}{T_{i,D}}(Q_{C_i}^{\,k})_{DD}.$$

It is available for each actual omission occurrence. It measures just the core-seeded modes.

Let $Z(w)$ be the known scalar matrix on one copy of the whole mixed component from the earlier proof: signed weights on core and tree edges, scalar diagonals, formal factor $w$ on the exceptional oriented edge and $w^{-1}$ on its reverse. At a core class $C_0$ the matrix-valued analog on its seed coordinate space replaces $w$ by the residual permutation $P$ (in an orientation convention; reverse gives $P^{-1}$). Tree edge maps after normalization act as the corresponding signed scalar times the identity on the propagated seed coordinates. Hence if

$$(Z(w)^k)_{DD}=\sum_a c_{D,k,a} w^a,$$

the corresponding operator on the seed contrast space at $D$ is $\sum_a c_{D,k,a}P^a|_{\mathbf1^\perp}$. On projecting $e_v$ into this space, the ancestor coordinate is $T^{-1/2}(e_u-\mathbf1/m)$, so

$$U_{v,k}=\frac1T\sum_a c_{D,k,a}
\left(\mathbf1_{\{P^a(u)=u\}}-\frac1m\right).$$

This also follows by diagonalizing $P$ over $\mathbb C$ and summing each eigenphase with its actual local spectral weight, but the operator argument directly handles arbitrary repeated eigenvalues. All coefficients can be computed by finite matrix multiplication in a Laurent polynomial ring; the algebraic square-root edge weights may be retained exactly.

## 4. Per-occurrence inversion at the first possible winding length

Put $t_{v,j}=\mathbf1_{\{P^j(u)=u\}}$. We have $t_{v,0}=1$ and $t_{v,-j}=t_{v,j}$. For positive $j$ set

$$k_j=Lj+2d.$$

By the closed-walk flow argument, every walk starting and ending in $D$ with nonzero net cycle winding $a$ must traverse every edge of the path from $D$ to its nearest core class in both directions at least once, costing $2d$, and uses at least $L|a|$ core steps. At length $k_j$ the only walks with winding $+j$ or $-j$ make that unique path in and out and go around the core cycle $j$ times in the indicated direction. There is exactly one of each; no stationary, tree-detour, or reverse-core steps can occur. Their weights are $T S^j w^j$ and $T S^j w^{-j}$, because each tree weight is squared along the in/out path. Hence

$$c_{D,k_j,a}=0\quad(|a|>j),\qquad
c_{D,k_j,j}=c_{D,k_j,-j}=T S^j.$$

Combining with the preceding local diagonal identity gives the explicit recurrence

$$t_{v,j}=\frac1m+
\frac{U_{v,k_j}-T^{-1}\sum_{|a|<j}c_{D,k_j,a}(t_{v,a}-1/m)}
{2S^j}.$$

The denominator is nonzero and all lower moments on this same omission have already been recovered. Its output is exactly zero or one. This is the earlier local trace inversion at the level of **individual omitted vertices**, including variable-size pendant fibers. Tree factors, signs, and starting depth do not introduce an ambiguity. All orders $k_j$ are available from the rational diagonal resolvent, without a finite motif support restriction.

Since $P$ is a permutation of $m$ letters, the smallest positive $j$ for which $t_{v,j}=1$ exists and is at most $m$. Call it $\ell(v)$. This is the actual orbit length of the core ancestor of $v$, attached to the precise omitted card occurrence.

For vertices of the same class $D$, the recovered length determines the entire sequence $t_{v,j}$ (it is one exactly on multiples of the length), and the formula in Section 3 then determines **every** diagonal moment. Conversely, if two such vertices have different lengths, let $j$ be the smaller length at which their fixing bits differ; the recurrence with common lower bits and nonzero extremal coefficients forces their diagonal moment at $k_j$ to differ. Thus within one original class:

$$p_{G-v}=p_{G-w}\quad\Longleftrightarrow\quad
\ell(v)=\ell(w).$$

This equivalence is only asserted for the prescribed unicyclic component and original same class. The full walk class plus the deleted characteristic polynomial is therefore an exact local orbit-length tag in that setting.

## 5. A reconstructed equitable refinement and actual automorphism-orbit tags

Refine every original class $D$ in this component by the length $\ell(v)$. Each refined class's population is known from the actual omitted-card inventory. The population at a core class for length $q$ is a multiple of $q$; dividing by $q$ gives the number of $q$-cycles of $P$, so the full monodromy type is recovered. This already proves ordinary reconstruction under the same named quotient hypotheses, with no global width or weighted-pattern budget.

There is a stronger structural conclusion. This refinement is equitable and its entire quotient is known. Here are the explicit rules.

- On the core, selected matchings preserve the length: the identity-normalized edges obviously do, and the exceptional permutation preserves its own cycle lengths. Thus within a given length, the selected block is a matching, and between different lengths it is empty. If the original block is a complement, these descriptions are complemented within the corresponding refined cross block.
- On a tree edge from parent $C$ to child $D$ with fiber size $t$, the length of a child equals that of its parent by definition. The selected map restricted to length $q$ has one parent neighbor per child and $t$ children per parent; other length pairs have no selected incidence. For a nonneighbor-selected block complement these counts within each refined pair: for example the child's degree to its own parent tag is $m_{C,q}-1$, and to parent tag $r\ne q$ it is $m_{C,r}$; the reverse degree in its own tag is $m_{D,q}-t$. All populations are known and child population for tag $q$ is $t m_{C,q}$.
- An original empty or complete internal block stays empty or complete between every different refined type inside that class; inside a refined class its degree is zero or its population minus one. All old saturated cross blocks remain saturated, with counts given by refined populations.

No choice of how actual vertices are aligned among cards enters this construction. Every restored quotient count follows from the forced fiber structure and known tags.

Moreover these refined classes are exactly the orbits of the group of class-preserving automorphisms on this component. In a permutation, the centralizer acts transitively on the union of all cycles of any one length: it can rotate each cycle and permute the equally long cycles by position-preserving bijections. Such a centralizer action on the normalized core labels specifies a class-preserving core automorphism. Extend it into all attached trees by arbitrary bijections within corresponding parent fibers, as in the forest assembly theorem. This permits an automorphism sending any descendant to any other descendant of its class whose core ancestor is same-length: first match those core ancestors, then choose the child fiber bijections along their paths to send each selected descendant-coordinate ancestor to the next, and extend all remaining branches. Complete/empty internal blocks and every saturated join to another mixed component are preserved; set the automorphism to identity on the other components. No automorphism can change the length tag, because the tag is determined by the invariant class and diagonal resolvent. Hence the orbits are exactly these refined types. If the original named classes are intrinsic, this is also the ordinary graph's automorphism-orbit partition there, not just the orbits of an artificially restricted class-preserving group.

In a tree component from the earlier theorem with vertex-transitive root internal block (in particular any of the listed regular unigraphs), each entire named class is an automorphism orbit by the same recursive fiber extension. Consequently for a graph all of whose mixed components meet these forest/unicyclic conditions, with a deck-recognized omission-tagged equitable partition as above, **the full automorphism-orbit partition, its populations, and its equitable quotient** are determined and the orbit of every omitted card is identified. This does not imply that each survivor of each given card has an identifiable orbit label from that card alone.

## 6. Sources and limits

- The local closed-walk diagonal identity is classical; Godsil–Smith [arXiv:1709.07975, equation (3.1) and Theorem 3.1](https://arxiv.org/pdf/1709.07975) explicitly contains the deleted-polynomial ratio and the local spectral-moment characterizations. The ordinary deck supplies the parent polynomial and the omission's walk signature (Godsil–McKay 1981 and Rutz Section 2, as already credited). No novelty claim for these spectral invariants. This is why the earlier weighted single-mark cost is unnecessary when omission class tags are actually known.
- The permutation-covering spectrum and normalized cycle conjugacy inputs are classical; see Gross–Tucker [1977](https://doi.org/10.1016/0012-365X(77)90131-5) and Dalfó–Fiol–Pavlíková–Širáň [Spectra and eigenspaces of arbitrary lifts of graphs](https://link.springer.com/article/10.1007/s10801-021-01049-3). The preceding uniform-fiber note provides the direct orthogonal decomposition for attached unequal fibers and signed matching complements. The per-vertex inverse and quotient refinement above are proved explicitly.
- Current targeted prior-art search on ordinary-deck local spectral measures and graph lifts found these component tools; no verified identical combined omission-tagged unicyclic orbit quotient result was found. No priority claim, and not an exhaustive literature review.
- Audit: $P_Ue_v=\mathbf1_D/m_D$ gives the quotient contribution with the correct factor. For each birth projector its diagonal is $1-1/t$ on the full child space's incoming-image complement, which lies in the contrast space. Composite adjoints give the factor $1/T_{i,D}$ on squared projection norms. The core ancestor has coefficient $1/T$ after squaring; unique extremal winding walks have multiplicative factor $T S^j$, which cancels exactly in recurrence. The formal Laurent variable is distinct from the resolvent variable. Same length implies all powers' fixing bits agree, not just the first return. Class refinement and orbit extension are within actual quotient fibers, and saturated edges do not couple different mixed components on contrasts. Structural hypotheses and the class-aware omitted card assumption remain essential. General Kelly–Ulam remains open; no independent review or formalization has been performed.


### Exact arithmetic self-check

Use the signed triangle and two-level uniform expansions of the preceding uniform-fiber note: sizes $(m,m,m,2m,4m)$, internal cliques in classes 2 and 4, matching 1–2, complemented matching 2–3, exceptional matching 1–3, two-to-one child map 1–4, its complemented two-to-one version 4–5, and complete saturated join 2–5. All other cross blocks empty. Child indices map to their integer quotient by two. In exact BigInt matrix power checks, the known diagonal correction multiplied by $m_D$ becomes

$$m_D (A^k)_{vv}-(B^k)_{DD}
-\sum_{i=1}^d(m_{C_i}-m_{C_{i-1}})(Q_{C_i}^k)_{DD}
=\sum_a c_{D,k,a}(m t_{v,a}-1).$$

This avoids rational arithmetic entirely in the recurrence. For the scalar matrices use the diagonally similar rational form, with forward/backward tree weights signed $t$ and signed $1$ instead of signed $\sqrt t$ each; the closed-walk diagonal coefficients are unchanged. Direct multiplication of the actual adjacency and quotient matrices gives the left side; formal Laurent walk multiplication gives the right-side coefficients.

For $m=3$ with a transposition and a fixed point, $m=4$ with a 3-cycle and a fixed point, and $m=5$ with a 2-cycle and 3-cycle, the recurrence recovered every fixing bit for $j=1,\ldots,m$ at every vertex (81, 144, and 225 individual checks at orders 27, 36, and 45 respectively). The refined populations in each of the three core classes were respectively $(1,2)$, $(1,3)$, $(2,3)$ for the two lengths present, and doubled and quadrupled in the two attached classes, as predicted. All coefficients and divisions were exact. This is an illustrative finite self-check of the general argument, not a proof by enumeration.
