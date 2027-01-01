# Single-mark local spectral moments resolve every decorated unicyclic component

1 January 2027. Follow-up for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). This removes the multiple-cycle-component separation and full-lap-decoration cost restrictions of [ORDINARY-UNIFORM-FIBER-QUOTIENTS.md](ORDINARY-UNIFORM-FIBER-QUOTIENTS.md) in an important setting. In particular a deck-recognizable equitable full-walk-class quotient of the stated structure is reconstructed for arbitrary class sizes and arbitrarily many unicyclic mixed components. This is still a structural partial theorem, not general Kelly–Ulam. Self-audit only; no independent review or formal verification.

**Later clarification (same day):** [ORDINARY-OMISSION-TAGGED-MONODROMY.md](ORDINARY-OMISSION-TAGGED-MONODROMY.md) observes that for any class whose label is actually known at each omission, the classical ratio of deleted to parent characteristic polynomial supplies its individual diagonal resolvent and all local trace sums for free. The weighted-count method below is still useful for classes known only as aggregate profiles, but no marker budget is needed for omission-tagged full walk classes. The follow-up also recovers the ancestor monodromy orbit length at every actual omitted vertex, including unequal attached fibers.

## 1. A single marked trace, not a fully marked lap

Let $G$ have order $n$, adjacency $A$ and full walk vector $x=(zI-A)^{-1}\mathbf1$. Assume the ordinary deck determines a named equitable partition and quotient $B$, as in the preceding note. For a given class $C$, suppose its exact indicator admits a deck-known rooted profile expression of cost $\gamma_C$ with positive root exponent in every term. For example if $C$ is one of the $r$ distinct full walk classes, of value $\xi_C$, its indicator is

$$p_C(x)=\frac{x}{\xi_C}\prod_{D\ne C}\frac{x-\xi_D}{\xi_C-\xi_D}.$$

This has positive root exponents of degree at most $r$, so $\gamma_C=r$ suffices. The coefficients are rational functions determined by the ordinary deck.

For every $k\ge3$ with $\gamma_C+k-1<n$, the ordinary deck determines the unweighted rooted closed-walk count

$$M_{C,k}=\sum_{v\in C}(A^k)_{vv}.$$

To prove this, take the abstract $k$-cycle, mark one of its positions by the exact rooted class profile, and put one factor of $x$ on each other position. Homomorphisms (not injections) count closed walks, including those with repeated vertices. Expand any rooted attachments and use the positive-exponent weighted homomorphism lemma of Rutz, [pinned 28 December preprint, Section 2](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex). Its strict total-exponent bound is exactly the inequality above. Since the root indicator evaluates exactly to zero or one, and $x_v=z^{-1}+O(z^{-2})$, the coefficient of $z^{-(k-1)}$ in the resulting rational function equals $M_{C,k}$. No assertion of labelled survivor alignment is made. In particular the other walk positions do **not** need to be decorated by their full-graph classes.

Let $U$ be the ordinary Euclidean span of all class indicators, $K=U^\perp$, and let $E_C$ be the coordinate projector on class $C$. Equitability implies that $A$ preserves both $U,K$; $E_C$ does too. On $U$ the adjacency is the quotient $B$ in the basis of (possibly unnormalized) class indicators. Its contribution to the trace of $E_C A^k$ is $(B^k)_{CC}$: this is also the corresponding diagonal entry in the normalized basis, by diagonal similarity. Therefore the deck determines the local contrast trace

$$L_{C,k}=M_{C,k}-(B^k)_{CC}=\operatorname{tr}_{K}(E_C(A|_K)^k).$$

This subtraction is essential. The ordinary trace includes all saturated cross-block and quotient paths; on $K$ saturated blocks vanish and different mixed components have no coupling.

## 2. Root on the core of one mixed unicyclic component

Take one of the unicyclic components of the mixed class graph under the preceding note's hypotheses: its core cycle has $L\ge3$ classes of common size $m\ge2$, each core block is matching or complement of matching, off-cycle edges are uniform-fiber edges directed away from the core, all internal blocks in the component are empty or complete.

Normalize the matching labels around the cycle except at one edge, whose selected matching gives a permutation $P\in S_m$. Let the cycle sign product be $S=\pm1$. By Section 5 of the preceding note, the tree-born residual modes have no support at any core class. The remaining modes are indexed by the $m-1$ eigenvalues $\lambda$ of $P$ on the sum-zero coordinate subspace. Each mode corresponds to the scalar phase matrix $Z_\lambda$ on the mixed component: its diagonal is $0$ or $-1$, tree edges have weights $\pm\sqrt t$, core edges have weights $\pm1$, with phase $\lambda$ and its inverse on the exceptional edge.

Choose any one core class $C$. In this orthogonal decomposition $E_C$ restricts in each core mode to the projector on that mode's coordinate at $C$, and is zero on every tree-born mode. It also vanishes on other mixed components. Hence

$$L_{C,k}=\sum_{\lambda\text{ on residual}}(Z_\lambda^k)_{CC}.$$

This is local to the **named** component. It avoids both the global determinant product ambiguity and any need to distinguish one component's phases from another's.

## 3. Recover fixed-point counts inductively by winding number

Replace the exceptional phase by a formal invertible variable $w$ and its inverse. For the known scalar component matrix $Z(w)$, compute the Laurent polynomial

$$(Z(w)^k)_{CC}=\sum_{a\in\mathbb Z} c_{k,a}w^a.$$

The coefficients are determined by the quotient, including signs and fiber ratios. They describe weighted closed walks on the simple unicyclic class graph (diagonal loops from the internal scalar allow stationary steps). For each term, the exponent is the number of exceptional forward traversals minus reverse traversals.

For any closed walk on this oriented unicyclic graph, net flow on every tree edge is zero, by cutting that edge. Net flow on every consistently oriented cycle edge is the same integer $a$, by flow conservation. Thus $k\ge L|a|$. At $k=Lj$, for $j\ge1$, the only walks of net winding $+j$ or $-j$ from the chosen core class traverse the core cycle $j$ full times in the appropriate direction without detours, stationary steps or opposite traversals. There is exactly one in each direction, with weight $S^j$. Therefore

$$c_{Lj,a}=0\ \ (|a|>j),\qquad c_{Lj,j}=c_{Lj,-j}=S^j.$$

Put $t_j=\operatorname{tr}(P^j)$ and $t_0=m$. Since a permutation and its inverse have the same fixed-point counts, $t_{-j}=t_j$. The residual eigenvalues have sum of powers $t_a-1$ (one constant mode removed), including exponent zero. Combining the local trace formula with the Laurent expansion gives

$$L_{C,Lj}=\sum_{a=-j}^{j}c_{Lj,a}(t_a-1)
=\sum_{|a|<j}c_{Lj,a}(t_a-1)+2S^j(t_j-1).$$

Consequently,

$$t_j=1+\frac{L_{C,Lj}-\sum_{|a|<j}c_{Lj,a}(t_a-1)}{2S^j}.$$

This recovers the exact fixed-point counts successively, with no ambiguity or matrix inverse. All lower powers have already been recovered. The coefficient $2S^j$ is nonzero, even if signs cancel other walk contributions. The scalar matrix coefficients may be computed over the algebraic number field containing the square roots of the known fiber sizes, or using diagonally similar matrices with rational uniform-fiber weights; the final traces are integers.

As in the preceding note, the fixed-point counts for $1\le j\le\lfloor m/2\rfloor$ determine the complete cycle type of $P$: recurse on divisor sums for all short cycles and at most one longer cycle remains, determined by the remaining number of letters.

## 4. The reconstruction criterion and the automatic full-walk-class budget

For any such unicyclic component, the preceding argument works if a single core class $C$ admits an exact positive-root indicator of cost satisfying

$$\gamma_C+L\lfloor m/2\rfloor-1<n.$$

This can be much cheaper than decorating all positions in every lap, which costs $\lfloor m/2\rfloor\sum_{C\text{ on cycle}}\gamma_C$. Different components can use different marked classes: their local moments are already separated by name. Each cycle's monodromy type determines its graph up to class-preserving isomorphism, and each attached uniform-fiber tree extends this isomorphism. The forest components are reconstructed by the preceding forest theorem. Saturated intercomponent blocks are fixed by the quotient.

**Theorem.** Suppose the ordinary deck determines the equitable quotient on its actual $r$ distinct full walk classes. If every mixed component is either a rooted uniform-fiber tree or a unicyclic component satisfying the structural hypotheses of Sections 3–4 of the preceding note, then the entire graph is reconstructible. There is no extra moment-budget assumption, bound on number of unicyclic components, requirement that their phase polynomials be different, or bound on global spectral width.

Proof of the budget assertion: a core of $L$ classes each of size $m$ uses $Lm$ vertices, while every class outside uses at least one. Thus

$$r\le n-L(m-1).$$

Each full-walk-class indicator has cost at most $r$, as shown in Section 1. Since $\lfloor m/2\rfloor\le m-1$ for every $m\ge2$,

$$\gamma_C+L\lfloor m/2\rfloor-1
\le n-L(m-1)+L\lfloor m/2\rfloor-1\le n-1.$$

Every needed moment therefore satisfies the strict Rutz inequality, even if all the other classes are singletons. Use the single-mark recurrence separately on each named cycle, and assemble the graph. The hypothesis that the equitable quotient is determined from the ordinary deck is essential. For example, the earlier equitable-response note gives this recognition when $2r\le n$ and the actual full-walk partition is equitable; if the walk columns span its class-indicator space, the quotient is determined directly from their adjacency action. No claim that arbitrary full-walk classes are equitable or that the quotient is always known is being made. The general graph problem is still open.

The same method gives the cost-dependent theorem for other deck-recognizable equitable partitions whose indicators arise from rooted profile algebra, even if they are not full-walk classes.

## 5. Source and full argument audit

Primary input for the graph-lift decomposition and permutation-voltage interpretation is credited in the preceding note: Gross–Tucker and Dalfó–Fiol–Pavlíková–Širáň, [Spectra and eigenspaces of arbitrary lifts of graphs](https://link.springer.com/article/10.1007/s10801-021-01049-3). The Laurent winding count is a standard phase interpretation of a closed walk; it is proved directly here. Rutz's Section 2 counting lemma is the prior weighted-motif tool, not a new claim about his distinct-walk theorem. The earlier repo size-two signed-cycle work uses other moment and cycle-incidence restrictions; our explicit recurrence concerns arbitrary permutation degree, nonconstant tree fiber sizes and a single class mark.

The bounded primary-source search and repository review recorded in the preceding note cover lift spectra, Johnson cliques, equitable reconstruction and the currently proposed distinct-walk result. This follow-up replaces global spectral inversion by a localized trace and does not assert novelty of graph voltage spectra or fixed-point inversion. No verified identical combined ordinary-deck single-mark criterion was located, and no priority claim is made.

Audit: use the indicator of the actual class in the parent, not its altered value in a card. All positive exponent costs are strictly less than $n$. Closed walks allow repeated images, and coefficient extraction counts them exactly. The quotient diagonal correction is justified by invariant orthogonal splitting, and tree-born modes have zero support on a core class. Each directed cycle lap has the same product of signed weights, so the two extremal Laurent coefficients are exactly $S^j$; no phase or off-cycle contribution to those coefficients is possible by flow conservation. The constant permutation mode is subtracted only once. The arithmetic cycle bound uses class populations known from the deck and remains valid for $m=2$. All scope restrictions are preserved.
