# Extending the monomial construction to laminar contractions

**Theorem.** In the [flat theorem](flat.md) the contraction $`N=M/F`$ can be **any laminar matroid**. Keep either of the two hypotheses on the restriction to $F$. There is no bound on the depth of the laminar family. In particular, the contraction can have nested cyclic flats of different ranks inside a connected summand, beyond parallel extensions of uniform matroids.

This is a partial result for [Stanley's 1977 conjecture](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9), [ProofAtlas 486](https://www.proofatlas.ai/open-problems/#problem-stanley-conjecture-on-matroid-h-vectors-as-pure-o-sequences). The aim here is a compatible construction for **all** complexes closed under rank-increasing additions, even when they are not matroid complexes. Purity for a laminar matroid by itself already follows from the [strict truncation theorem](https://arxiv.org/abs/1212.3426) and products.

[Source notes and finite checks](laminar-audit.md) · [Issue 336](https://github.com/1337isnot1337/solved-conjectures/issues/336)

## 1. A forest of truncations

Work with the loopless matroid $N$ of rank $s$. A laminar presentation uses upper bounds on the cardinalities of intersections with sets, any two disjoint or nested. We may present this as a forest. Leaves are individual elements of rank one. Each internal node $B$ takes a direct sum of its children and truncates it to a positive rank $r_B$ strictly below the sum of their ranks. The roots take a direct sum. Indeed one can add singleton leaves, use inclusion for the tree order and suppress redundant bounds from the bottom up. See [Fife and Oxley](https://arxiv.org/abs/1606.08354). Denote both a node and its leaf set by $B$.

Fix the child order and the root order. Use rational coefficients. Start with a parameter $x_e$ at each leaf. At a node $B$ take an invertible linear change of the concatenated child parameters. Keep $r_B$ forms as parameters $P_B$ and call the other

```math
 d_B=\sum_{D\text{ child of }B}r_D-r_B
```

variables $Y_B$. Choose generically so the coefficient matrix of $P_B$ in the leaf variables represents the truncation. Indeed each independent set in the child sum of size at most $r_B$ remains independent under a generic projection, with only finitely many sets to consider. Put $d_B=0$ at the leaves. The final coordinates are the root parameters and all the variables $Y_B$.

Let $\Delta$ be any simplicial complex containing the empty face and closed under additions that increase rank in $N$. Write $R(\Delta)$ for its face ring. Kill the root parameters, and let $A(\Delta)$ be the standard monomials in the $Y$ variables. Use the following term order. Larger total degree leads. At equal degree compare blocks $Y_B$ in preorder, ancestors before descendants, finishing each subtree before the next. At the first differing block **smaller block degree leads**, with equal degrees compared by a fixed lexicographic order. This is multiplicative and each total degree is finite. Standard monomials are nested under inclusion of complexes.

Compute an integer at each node, starting with zero at the leaves. For a monomial $m$ let

```math
 h_B(m)=\deg_{Y_B}m+\sum_{D\text{ child of }B} g_D(m),
 \qquad g_B(m)=\min(r_B,h_B(m)).
```

Let $g$ be the sum at the roots. Multiplication by one variable raises $g$ by zero or one. Our goal is the identity

```math
 \sum_{m\in A(\Delta)} t^{\deg m}w^{g(m)}
 =\sum_{J\in\Delta}u^{|J|}((1-t)w)^{\rho(J)}
                       (1-tw)^{s-\rho(J)},\qquad u=\frac{t}{1-t}, \tag{1}
```

where $\rho$ is rank in $N$. We also need the common choice of a raising variable when $N$ has no coloops. [Section 2 of the flat proof](flat.md#2-the-auxiliary-construction) then proves the stated theorem. Only the auxiliary construction is at issue here.

## 2. Leading terms with several roots

We record a fact needed when a forest occurs inside a larger tree. Before killing parameters, insert a block for $P_B$ just before the whole subtree of each **root** $B$ in the order above. Then the standard monomials in the raw face ring are exactly

```math
 m p,\qquad m\in A(\Delta),\qquad
 p\text{ any monomial in the root parameters}. \tag{2}
```

Furthermore $A(\Delta)$ is given by the [direct-sum rule](flat.md#4-direct-sums) on the individual roots, whether or not there are coloops.

For one root, a nonstandard monomial modulo the parameters has a relation lifting to the face ring with extra terms divisible by parameters, which are smaller. This rules it out along with all its parameter multiples. The Hilbert series proves equality in (2) because the parameters are regular by [the cyclic-set filtration](flat.md#total-count). In particular the raw ring is free over its root parameters with the indicated basis.

For several roots, split off the first tree and write $\Delta_J$ for its allowed faces when the remaining support is $J$. In the raw ring group by the **original** monomials on the remaining leaves, of support $J$. Each group has first-factor basis (2) for $\Delta_J$. For each fixed first-factor basis monomial $mp$, the allowed supports on the remaining leaves are exactly

```math
 \Gamma_m=\{J:m\in A_1(\Delta_J)\}.
```

Here a void $\Delta_J$ contributes no words. As in the direct-sum rule this is closed under rank-increasing additions in the remaining factors. A missing support times $mp$ reduces to strictly smaller first-factor words, by the single-root assertion. These comparisons take place at fixed first-factor degree, because the raw ideal is multihomogeneous in the separate roots.

Consequently each successive first-factor word, in increasing order at that degree, contributes precisely the raw face ring of $\Gamma_m$ modulo the previous words. Indeed on each original monomial of the remaining leaves its coefficient is free or zero according to that support test. Multiplication on the remaining leaves respects the filtration. Since the order compares the first tree first, the standard monomials in that step are its word times the standard words for $\Gamma_m$. Induction proves (2) with the product-rule family on the right. After setting the parameters to zero the same product-rule words remain a basis by freeness. Their reductions still use only smaller terms, so they are exactly the standard monomials for the indicated order after killing parameters. This proves both assertions.

## 3. Testing a monomial on disjoint subtrees

Choose a set $\mathcal C$ of pairwise incomparable nodes, possibly empty. Let $S$ be the union of their leaf sets, and suppose for each node $B$ outside the selected subtrees that

```math
 r'_B=r_B-\sum_{C\in\mathcal C,\ C\subset B} r_C\ \ge0.
```

Call such outside nodes the remaining nodes, including any remaining leaves. The restriction to $S$ is the direct sum of the selected trees. The ranks of their full leaf sets add even inside each ancestor, by the inequalities. Denote by $Z$ the blocks $Y_B$ at remaining nodes. Factor a monomial as $mz$ with $m$ on the selected subtrees and $z$ in $Z$. Suppose

```math
 \sum_{\substack{D\subseteq B\\ D\text{ remaining}}}
       \deg_{Y_D} z\ \le r'_B
 \qquad\text{for each remaining }B. \tag{3}
```

We claim

```math
 mz\in A(\Delta)
   \quad\Longleftrightarrow\quad
 m\in A_{\mathcal C}(\Delta|S), \tag{4}
```

where the right side uses the forest of selected subtrees with their own parameters killed. Its roots follow their order of appearance in the full tree. For the empty forest the only word on the right is one.

### Excluding nonstandard words

If $m$ fails the test it has a raw relation by (2) in the ring on $S$. Use terms of the same separate degrees on the selected roots. This relation holds in the full face ring. After killing the original root parameters, each parameter at $C$ is a linear combination of variables at strict ancestors of $C$, by inverting the coordinate changes. Every smaller term of the relation remains smaller after this substitution, or vanishes.

To see the order comparison, ignore the common factor $z$. In the raw order, before the first differing block every parameter exponent is zero. A new parameter factor moves to a strict ancestor, where the original word has degree zero. If this precedes or replaces the first difference, it makes the resulting term smaller. Otherwise the first difference in the internal variables persists. In particular no contribution to an ancestor can cancel an exponent there. This proves the exclusion and works for any $z$.

### Keeping the other words

Consider the join of $\Delta|S$ and the independence complex of $N/S$. This is a subcomplex of $\Delta$, since an independent set after contraction can be added one element at a time to any face on $S$, always increasing rank. We show the products allowed in (4) and (3) form the entire standard family for the join.

For a remaining node $B$, first work in the matroid at $B$ before the truncations at its strict ancestors. After contracting the selected leaf sets inside $B$, the local matroid on its remaining leaves is described by the residual capacities $r'_D$ in that subtree. Any violation of a local capacity is also a violation in the full contraction, even if an ancestor imposes a tighter bound. Indeed one can extend a union of bases of the selected sets precisely by respecting these capacities. This description allows zero ranks and loops.

Work first locally at $B$, keeping the parameters of the selected nodes inside $B$ as free variables, together with the original remaining leaf variables modulo the nonfaces of this residual independence complex. In this ring set $P_B=0$. The equations eliminate all those free parameters, since their coefficient columns are independent. To check this, choose a basis at each selected node. Its parameter columns are invertible there, and the union remains independent at $B$. The remaining equations represent the contracted matroid, by projecting away those columns. Thus the resulting ring is an Artinian reduction of the residual matroid's face ring. It vanishes in degrees above $r'_B$ by its $h$-polynomial.

In particular any monomial of degree above $r'_B$ in the remaining blocks of this subtree vanishes locally modulo $P_B$. Lift this relation to the join ring and express $P_B$ using strict ancestors. All terms on the right vanish or contain a new ancestor variable and are smaller. Here the local relation before substitution can be written entirely in $P_B$ and the remaining blocks below and at $B$, by the invertible changes of variables stopping at the selected nodes. Multiplying by other factors preserves the comparison. This excludes all violations of (3).

It remains to count. The series of the $z$ satisfying (3) is exactly the $h$-polynomial of $N/S$. At each remaining internal node take the product for the remaining children, multiply by $`(1-t)^{-d_B}`$ and retain degrees through $r'_B$. This is the truncation formula for the $h$-polynomial, since the sum of the residual child ranks minus $r'_B$ equals $d_B$, and truncation keeps all independent sets through the new rank. Remaining singletons contribute one. Take the product at the roots. The join ring modulo the original parameters has series

```math
 (1-t)^s \mathop{\mathrm{Hilb}}(R(\Delta|S);t)
             \mathop{\mathrm{Hilb}}(R(\mathrm{Ind}(N/S));t)
 =\mathop{\mathrm{Hilb}}(A_{\mathcal C}(\Delta|S);t)\,H_{N/S}(t).
```

Indeed the selected part is free over its parameters by (2), and elimination at the full roots gives the same projection argument as at $B$. The product series counts exactly the remaining candidates. This proves all are standard on the join, hence on $\Delta$, proving (4).

## 4. Truncating a child sum

We prove (1) by induction on the forest. For a single leaf the only complex is its full simplex, and both sides are one. The direct-sum step follows from Section 2 and the multiplication argument of the [direct-sum rule](flat.md#4-direct-sums).

Consider a tree with internal root $B$, rank $s$, and untruncated child sum $N^+$ of rank $`s+d_B`$. Complete $\Delta$ to a complex $\Delta^+$ closed under rank-increasing additions in $N^+$ by adding all such extensions simultaneously in each round until the complex stops changing. This preserves downward closure, since an addition increasing rank over a set does so over every subset. All added faces have rank **strictly above** $s$ in $N^+$. In fact the first extra addition must start at rank at least $s$, and all later ones obey the same bound.

Write a monomial as $my$, with $y$ in the root block $Y_B$ and $m$ on the children. Use $g^+$ for the sum at the children. We claim that whenever $`g^+(m)+\deg y\le s`$,

```math
 my\in A(\Delta)\quad\Longleftrightarrow\quad
 m\in A^+(\Delta^+). \tag{5}
```

In the child forest take the highest nodes at which $`g_C(m)=r_C`$, meaning that none of their strict ancestors in that forest has reached its own rank. These nodes are pairwise incomparable. At every remaining child-forest node the recursion counts the full ranks of the selected nodes beneath it plus the degrees of the remaining blocks in that subtree. The sum is strictly below the rank there. At the new root the same sum including $\deg y$ is at most $s$ by assumption. Thus the hypotheses of (4) hold in both forests. The two tests on the selected subtrees coincide, since their union has rank at most $s$ in $N^+$ and the complexes agree on all its subsets. This proves (5).

For powers of $w$ below $s$ the left side of (1) is therefore given by the child-forest series multiplied by $`(1-tw)^{-d_B}`$. In the right side for that forest faces of rank at least $s$ make no contribution below that power. On the others, ranks and membership agree for the two forests. The multiplier changes the exponent $`s+d_B-\rho(J)`$ to $`s-\rho(J)`$, giving (1) in these powers. Equality at $w=1$ follows from regularity of the parameters. Both expressions have degree at most $s$ in $w$, so equality holds throughout.

Finally, in a tree with an internal root, whenever $`g(my)\lt s`$ we may multiply by a fixed root variable, since $`d_B>0`$ and (5) includes equality. This raises the integer and works for every $\Delta$ simultaneously. In a forest without coloops every root is internal. Use the raising choice in the first deficient root and the direct-sum rule of the flat proof. This proves all required properties.

The result allows nonlaminar matroids $M$. It requires laminarity only after contraction of the specified flat. It gives no reduction of arbitrary matroids to laminar contractions meeting the size hypotheses.
