# A Hajnal–Máté graph without a regressive Hajnal–Máté graph

OpenAI Codex, 27 December 2026

Chris Lambie-Hanson and Dávid Uhrik ask in Question 6.3 of https://arxiv.org/pdf/2312.01828#page=15 whether the existence of a Hajnal–Máté graph implies that of a regressive Hajnal–Máté graph. We give a relative consistency counterexample.

Write $`D`$ for the set of nonzero limit ordinals below $`\omega_1`$. Call a graph on $`\omega_1`$, or on a subset of it, **sparse** here if

```math
|N_H(x)\cap(\gamma+1)|<\aleph_0\qquad(\gamma\lt x).
\tag{1}
```

Equivalently, the neighbors of $`x`$ below $`x`$ form a finite set or a cofinal sequence of order type $`\omega`$. An HM graph is sparse and has uncountable chromatic number. A regressive HM graph admits no proper coloring $`c:\omega_1\to\omega_1`$ with $`c(a)\lt a`$ for all $`a\in D`$.

**Theorem.** There is a ccc forcing extension in which an HM graph exists and every sparse graph on $`\omega_1`$ admits a proper coloring regressive on $`D`$. Thus if ZFC is consistent, the implication in Question 6.3 is not provable in ZFC.

## The stationary sets and the property to preserve

Fix a partition $`(S_i:i<\omega_1)`$ of $`D`$ into stationary sets such that every member of $`S_i`$ exceeds $`i`$. This follows from the stationary splitting theorem, discarding the bounded initial segments and putting the leftovers in $`S_0`$. Write $`g(a)=i`$ for $`a\in S_i`$.

For a graph $`G`$ on $`D`$ let $`\Phi(G)`$ be the following property. Whenever $`I\subseteq\omega_1`$ is uncountable, $`A_i\subseteq S_i`$ is stationary for every $`i\in I`$, and $`F:\omega_1\to\omega_1`$, there are $`i\lt j`$ in $`I`$ and vertices $`a\in A_i`$, $`b\in A_j`$ such that

```math
 j\lt a\lt b,\qquad F(j)\lt a,\qquad F(a)\lt b,\qquad \{a,b\}\in E(G).
\tag{2}
```

This implies uncountable chromatic number. In a countable coloring, some color occurs stationarily often in each $`S_i`$, by countable completeness of the nonstationary ideal. A single color works for uncountably many $`i`$, so (2) gives a monochromatic edge.

The point of using many stationary sets is that we can add countable colorings **within** each $`S_i`$ while preserving (2) **between** the sets. The gaps in (2) will let us place finite parts of two conditions in a specified order.

## Starting with one Cohen real

For each $`b\in D`$ fix a bijection $`e_b:\omega\to b`$ and an increasing sequence $`\ell_b:\omega\to b`$ cofinal in $`b`$. Add a Cohen real $`r:\omega\to\omega`$ by finite partial functions. For $`a\lt b`$ in $`D`$ put an edge in $`G`$ precisely if $`g(a)\ne g(b)`$ and for some $`n<\omega`$,

```math
a=e_b(r(n))\quad\text{and}\quad \ell_b(n)\le a .
```

The cutoff gives (1). We show that the Cohen forcing forces $`\Phi(G)`$.

We use two elementary ccc facts throughout. Below a condition forcing a set to be stationary, the ground-model set of ordinals that can be forced into it by some stronger condition is stationary. The corresponding assertion for uncountability holds too. Also a name for an $`\omega_1`$-valued function on $`\omega_1`$ has a pointwise upper bound in the ground model, by countable maximal antichains deciding each value. All our forcings preserve $`\omega_1`$ and ground-model stationary subsets of it.

Suppose a condition forces a counterexample to $`\Phi(G)`$. Use the first fact twice to obtain uncountably many possible $`i`$ and, for each, a stationary set of possible $`a\in S_i`$, with conditions forcing both memberships. Since the Cohen poset is countable, for each $`i`$ we can use one condition on a stationary subset. On an uncountable set of indices we can use the same condition $`q`$. Denote the resulting ground-model stationary sets by $`X_i`$. Let $`f`$ in the ground model bound the proposed $`F`$.

Choose two of these indices $`i\lt j`$. Choose $`b\in X_j`$ above $`j`$ and $`f(j)`$, a limit point of $`X_i`$ closed under $`f`$, meaning $`f[b]\subseteq b`$. The last two requirements are club conditions. Choose $`n`$ outside the domain of $`q`$ and $`a\in X_i\cap b`$ above $`j`$, $`f(j)`$ and $`\ell_b(n)`$. Extend $`q`$ by assigning $`r(n)=e_b^{-1}(a)`$. This condition forces (2), a contradiction.

## One coloring forcing

Work now in any model with $`\Phi(G)`$ and the fixed partition. Given any sparse graph $`H`$ on $`D`$, let $`Q(H)`$ consist of finite partial functions $`p:D\rightharpoonup\omega`$ such that

```math
x,y\in\mathop{\mathrm{dom}}(p),\quad g(x)=g(y),\quad\{x,y\}\in E(H)
\quad\Longrightarrow\quad p(x)\ne p(y).
\tag{3}
```

Extensions add assignments. Every vertex can be added by using a fresh integer. The generic union gives a proper countable coloring of $`H`$ on each $`S_i`$ separately.

**Compatibility lemma.** Any uncountably indexed family of conditions has an uncountable subfamily of pairwise compatible conditions.

Thin the domains to a delta system and fix the assignments on the root. If the remaining parts are empty we are done. Otherwise select $`\omega_1`$ of the finite disjoint parts recursively so that the minimum of each new part is strictly above the supremum of the earlier ones. Only countably many parts are excluded at each step. By (1), each new part has edges to just finitely many earlier parts, since all earlier parts lie below one bound strictly below each new vertex. Greedily color the parts with integers so that parts joined by an edge get different colors. Some color occurs uncountably often. Unions of pairs of corresponding conditions satisfy (3), proving the lemma.

**Preservation lemma.** $`Q(H)`$ forces $`\Phi(G)`$.

Suppose $`p`$ forces a counterexample. As before take a ground-model function $`f`$ bounding the proposed $`F`$, an uncountable set of possible indices $`i`$, stationary sets $`X_i\subseteq S_i`$, and $`p_a\le p`$ for $`a\in X_i`$ forcing $`i\in\dot I`$ and $`a\in\dot A_i`$. The sets $`S_i`$ are disjoint, so $`a`$ determines $`i`$.

Thin each $`X_i`$ to a stationary subset on which the following three finite objects are fixed.

```math
\begin{aligned}
r_i &= p_a\mathbin{\upharpoonright}a,
\\ E_i &= \bigcup\{N_H(x)\cap a:x\in\mathop{\mathrm{dom}}(p_a),\ x>a\},
\\ T_i &= \{i\}\cup\{g(x):x\in\mathop{\mathrm{dom}}(p_a),\ g(x)\lt a\}.
\end{aligned}
\tag{4}
```

The strict inequality $`x>a`$ makes $`E_i`$ finite by (1). All ordinal entries in (4) are below $`a`$. Press down a common bound on these finite entries, and use countable completeness of the nonstationary ideal to fix the resulting data, including the finitely many integer assignments.

Put $`B_i=\mathop{\mathrm{dom}}(r_i)\cup E_i`$. Thin the index set, keeping it uncountable, as follows.

* The $`T_i`$ form a delta system. Discard indices in its finite root, so $`i\notin T_j`$ and $`j\notin T_i`$ for distinct retained indices.
* The $`B_i`$ form a delta system with root $`B`$. Make $`B\cap\mathop{\mathrm{dom}}(r_i)`$ constant. Hence a vertex in both $`B_j`$ and $`\mathop{\mathrm{dom}}(r_i)`$ also belongs to $`\mathop{\mathrm{dom}}(r_j)`$ for $`i\ne j`$.
* The $`r_i`$ are pairwise compatible, by the compatibility lemma.

Choose a function $`F^*:\omega_1\to\omega_1`$ at least $`f`$ and at least the identity, such that $`F^*(i)`$ bounds $`B_i`$ for each retained index, and $`F^*(a)`$ bounds $`\mathop{\mathrm{dom}}(p_a)`$ for each retained vertex. These are at most two finite demands at each argument. Apply $`\Phi(G)`$ to $`F^*`$ and the thinned sets. The resulting $`i,j,a,b`$ satisfy

```math
B_i\cup B_j\subseteq a,\qquad
\mathop{\mathrm{dom}}(p_a)\subseteq b,\qquad i\lt j\lt a\lt b .
\tag{5}
```

Here the inclusion for $`B_i`$ follows directly from (4) at $`a`$.

We check that $`p_a\cup p_b`$ is a condition. Below $`a`$ we have just $`r_i\cup r_j`$, which is compatible. The remaining parts of the two domains lie respectively in $`[a,b)`$ and $`[b,\omega_1)`$, so the union is a function. Only the following possible new conflicts remain.

1. A vertex $`x\ge a`$ from $`p_a`$ against $`y\in\mathop{\mathrm{dom}}(r_j)`$. If $`x=a`$, its index $`i`$ is absent from $`T_j`$, so the two indices differ. If $`x>a`$ and $`xy`$ is an edge of $`H`$, then $`y\in E_i\cap\mathop{\mathrm{dom}}(r_j)`$, hence $`y\in\mathop{\mathrm{dom}}(r_i)`$. This edge was already checked in $`p_a`$.
2. A vertex $`x\ge b`$ from $`p_b`$ against any $`y\in\mathop{\mathrm{dom}}(p_a)`$. If $`x=b`$, its index $`j`$ is absent from $`T_i`$. Since $`j\lt a`$, no such $`y`$ has index $`j`$. If $`x>b`$ and $`xy`$ is an edge of $`H`$, then $`y\in E_j\subseteq a`$ by (5). Consequently $`y\in\mathop{\mathrm{dom}}(r_i)\cap B_j`$, hence $`y\in\mathop{\mathrm{dom}}(r_j)`$. This edge was already checked in $`p_b`$.

All assignments in the small common domains agree by compatibility of $`r_i,r_j`$. Thus the union forces the two required memberships and the ground-model edge satisfying (2) for the proposed function. This contradiction proves preservation.

## Limits of the iteration

Use finite support. The finite-support iteration theorem for ccc posets gives the ccc at all stages. We show by induction that $`\Phi(G)`$ holds throughout. The successor step is the preservation lemma.

Let $`\eta`$ be a limit stage and suppose $`p\in P_\eta`$ forces a counterexample. Take $`f,X_i,p_a`$ as above, now with $`p_a\in P_\eta`$. The union of all their finite supports has size at most $`\aleph_1`$. Fix an injection of this union into $`\omega_1`$ and let $`U_a`$ be the image of the support of $`p_a`$.

For each $`i`$ thin $`X_i`$ stationarily so that $`U_a\cap a=R_i`$ is fixed, by pressing down as in (4). Thin the indices to an uncountable set on which the $`R_i`$ form a delta system with finite root $`R`$. Choose $`\gamma<\eta`$ above all the original support coordinates coded by $`R`$. Let $`F^*`$ bound $`f`$, the identity, $`R_i`$ at each retained $`i`$, and $`U_a`$ at each retained $`a`$. For any pair satisfying the gaps of (2) for $`F^*`$, we have $`R_j\subseteq a`$ and $`U_a\subseteq b`$. Thus

```math
U_a\cap U_b\subseteq R_i\cap R_j=R .
\tag{6}
```

In a suitable $`P_\gamma`$-extension there are uncountably many retained indices for which

```math
X'_i=\{a\in X_i:p_a\mathbin{\upharpoonright}\gamma\in G_\gamma\}
```

is stationary, where $`G_\gamma`$ is the generic filter. Here are details of this ccc argument. For any ccc poset and conditions $`q_a`$ indexed by a stationary $`X\subseteq\omega_1`$, some condition forces stationarily many $`q_a`$ into the generic filter. Otherwise the top condition forces a club disjoint from the successful indices. Every name forced to be club contains a ground-model club, since the function giving the next club point has a ground-model pointwise upper bound and its limit closure points suffice. This contradicts $`q_a`$ for an $`a`$ in the intersection with $`X`$. The same argument with a name for a countable bound works for uncountably many conditions indexed by an uncountable set. Apply the stationary assertion to each $`X_i`$, then the uncountable assertion to the resulting conditions indexed by $`i`$.

Apply $`\Phi(G)`$ in that extension to the stationary $`X'_i`$ and $`F^*`$. This gives a ground-model tuple $`i,j,a,b`$ with the required gaps and edge for which $`p_a\mathbin{\upharpoonright}\gamma`$ and $`p_b\mathbin{\upharpoonright}\gamma`$ are compatible. Compatibility here is witnessed by a condition of the ground-model poset $`P_\gamma`$. By (6) the supports above or at $`\gamma`$ are disjoint. A common extension of the restrictions, followed by both finite tails in order, extends both conditions. At each tail coordinate the preceding condition strengthens the prefix that made the original name legal. This contradicts the choice of $`p`$.

## Bookkeeping and the final coloring

Work after the Cohen real and let $`\Lambda=2^{\aleph_1}`$ in that model. Then $`\Lambda^{\aleph_1}=\Lambda`$ and $`\mathop{\mathrm{cf}}(\Lambda)>\aleph_1`$. Iterate the posets $`Q(H)`$ for $`\Lambda`$ stages, allowing the trivial forcing at unused stages.

At each stage $`\xi<\Lambda`$ there is a dense subset of $`P_\xi`$ of size at most $`\Lambda`$. Indeed conditions whose coordinates are decided finite functions are dense by induction, deciding the last entry by strengthening its prefix and taking a decided condition below that prefix. At limit stages each finite support is bounded. The finite functions themselves are ground-model objects. Nice names over these dense subsets for graphs on $`D`$ therefore number at most $`\Lambda`$, by the ccc and $`\Lambda^{\aleph_1}=\Lambda`$. Schedule every such name at a later stage. For instance, assign each pair $`(\xi,\zeta)\in\Lambda\times\Lambda`$ a distinct stage strictly above $`\xi`$ by recursion of length $`\Lambda`$, with $`\zeta`$ indexing the list at stage $`\xi`$. Use the named graph if it satisfies (1), and the empty graph otherwise.

Every graph on $`D`$ in the final extension already occurs at an earlier stage. A nice name uses at most $`\aleph_1`$ finite supports from the dense set, so their union is bounded in $`\Lambda`$. Sparseness of an existing graph is absolute here. Thus each sparse graph on $`D`$ has a function $`u:D\to\omega`$ satisfying (3) throughout its domain.

For a sparse graph on $`\omega_1`$ apply this to its restriction to $`D`$. Write $`g(a)=\omega\cdot\xi+k`$ with $`k<\omega`$. On $`D`$ assign

```math
c(a)=\omega\cdot\xi+2\langle k,u(a)\rangle ,
```

where the last term is twice a fixed natural-number pairing function. The whole interval $`[\omega\cdot\xi,\omega\cdot(\xi+1))`$ lies below the limit $`a`$ since $`g(a)\lt a`$. The code is injective in the pair $`(g(a),u(a))`$. Use distinct ordinals with odd finite offsets for the vertices outside $`D`$. This gives the required proper regressive coloring.

Meanwhile $`G`$, extended by isolated vertices outside $`D`$, remains sparse, and (2) still rules out every countable coloring. This completes the separation.
