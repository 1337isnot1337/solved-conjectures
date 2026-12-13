# A separator argument for the Holroyd–Talbot range

Written partial theorem, 12 December 2026. [Issue #348](https://github.com/1337isnot1337/solved-conjectures/issues/348). The proof uses imported exterior trace estimates. No independent review or Lean verification.

## Scope

Let $G$ be a finite graph, $H=\overline G$ its complement, and call the maximal cliques of $H$ **facets**. These are the maximal independent sets of $G$. Write $\mu$ for their minimum size. The stars at rank $k$ consist of all $k$-cliques through one vertex.

[Holroyd and Talbot, Conjecture 12](https://arxiv.org/pdf/math/0307073) asks for the maximum-star bound on an intersecting family of independent $r$-sets when $1\le r\le\mu/2$, with a strict clause in the displayed conjecture for $2\lt r\lt\mu/2$. The following gives both conclusions in a class of complements. In particular it applies to **every chordal complement in which all maximal cliques have the same size**. Chordality here refers to the graph whose cliques we count.

Fix $1\le k\le R$ and assume $\mu\ge R+k$. Join facets when they have at least $k+1$ common vertices. Impose the following conditions on each connected component of this graph of facets.

1. The facets in the component have a common size $m$, which may depend on the component.
2. They can be put at the nodes of a tree in which the nodes containing each vertex form a connected subtree whenever nonempty. Every edge of $H$ between vertices in the union of these nodes belongs to some node of the tree.

For a single node both conditions hold. In particular, **pairwise intersections of at most $k$** suffice, without restrictions on the number of facets through a vertex, or on their individual sizes above the threshold. There is no tree condition between components. For a chordal $H$ with equal facet sizes, use a clique tree and cut its edges with intersections of size at most $k$. The running intersection property identifies the resulting components. If two vertices in one component occur together in an outside node, the first node of the component on the path back to it contains both.

**Theorem.** For any intersecting family $\mathcal F$ of nonempty cliques of sizes at most $R$, a single nonnegative vector $\pi$ of total mass at most one satisfies

```math
 |\mathcal F_k|\le \sum_x \pi_x d_k(x)
```

at every $k$ satisfying the preceding hypotheses. Here $d_k(x)$ counts all $k$-cliques of $H$ through $x$. At $k=R$, if $\mu>2R$, equality with a positive left side forces a common vertex in the entire family.

Taking $R=k=r$ gives Holroyd–Talbot under the two conditions. In the strict range an extremizer lies in a star, so equality of cardinalities gives the full star. The same vector allows arbitrary positive rank weights on any set of eligible ranks. If the top rank $R$ has positive weight and $\mu>2R$, equality with a maximum weighted star forces a full star on the admitted ranks. Indeed, a nonempty member extends to a clique of size $R$, which can be adjoined if missing, so an extremizer has a top-rank member.

The class still excludes many graphs. It includes arbitrary branching in the clique tree, with separators as large as $m-1$. The two hypotheses become important at different points of the proof.

## The imported estimate

Use [Peng and Wu, *Exterior traces, strict Erdős–Ko–Rado theorems, and stability of nilpotent exterior subspaces*, Theorem 2.1 and Lemma 2.5](https://doi.org/10.5281/zenodo.25029036), with the second family empty. See also [Peng and Wu, *Exterior-rank sampling*, Lemma 3](https://doi.org/10.5281/zenodo.25021477) for the bag identification method. For an intersecting family $\mathcal A$ of nonempty sets of size at most $R$, use their averaged, unpadded weights $\pi$. For any $m$ disjoint nonempty bags with union $U$, the number of distinct supports of members of size $k$ using one label from each of $k$ bags and no other labels satisfies

```math
 b\le C_m \pi(U),\qquad
 C_m=\binom{m-1}{k-1},\qquad m\ge R+k.
```

Take $C_s=0$ when $s\lt k$. At $k=R$ and $m>2R$ a tight test with $b>0$ forces a common vertex for all of $\mathcal A$. Use throughout the same weights for all bag systems and eligible ranks.

We will also use dummy labels of zero mass. Close $\mathcal A$ upward through size $R$ on the enlarged ground before applying the estimate. The weights in the cited proof come from a random operator determined by the exterior span of the lifted generators. Each generator $B$ contributes $v_B\wedge\bigwedge^{R-|B|}V$. A superset gives a subspace of this summand, so the span is unchanged by upward closure. In particular the operator is independent of the dummy columns and every conditional increment at a dummy is zero. It suffices to add as many dummies as there are vertices. Keeping the unpadded weights matters for the quoted equality clause.

## A weighted bound on a separator

Let $S$ be an $s$-set of ordinary labels, $0\le s\le m$. Let $a_t$ count the $t$-subsets of $S$ in the upward closure through rank $R$, with $a_0=0$. Put $p=m-s$. For $m\ge R+k$ we claim

```math
 L:=\sum_{0\le t\lt k}a_t\binom{p}{k-t}
 \le (C_m-C_s)\pi(S).                                      \tag{1}
```

First, $M=L+a_k\le C_m\pi(S)$ by the singleton bags on $S$ and $p$ dummies. This proves (1) for $s\lt k$. For $s\ge k$ we prove the additional inequality

```math
 \frac{M}{C_m}\le \frac{a_k}{C_s}.                           \tag{2}
```

Here only $m\ge 2k$ is needed. Fix a cyclic ordering of $S$ and let $h_t$ count the starts of intervals of length $t$ in the family. Set $h_0=0$. Intervals of length $s$ have $s$ starts, even though they give just one set.

If $h_t>0$, extending intervals at either end gives $h_k\ge\min(s,h_t+k-t)$. Indeed, at each step a nonempty set of starts and its one-step translate gain at least one position unless all starts were already present. If $h_k\lt k$, we get $h_t\le t h_k/k$ for all $t\le k$.

Suppose $h_k\ge k$. When $2t\le s$ we have $h_t\le t$. To see this for a nonempty selection, start a winning interval at zero. Every other possible start occurs in one of the $t-1$ pairs $(-j,t-j)$ for $1\le j\lt t$. The two intervals in each pair are disjoint. For $s/2\lt t\le k$, complementary intervals give $h_t+h_{s-t}\le s$. With $w_t=\binom{s}{t}\binom{p}{k-t}$ we have $w_t\le w_{s-t}$ in this range. Indeed, $k-t\le k-s+t$ and these two lower indices sum to $2k-s\le p$. Thus, pairing these terms, the excess of $h_t$ over $t$ is covered by the deficit at $s-t$. It follows that $\sum_t w_t h_t\le\sum_t w_t t$.

In both cases

```math
 \sum_{t=0}^k w_t h_t\le \frac{h_k}{k}\sum_{t=0}^k w_t t
   = \frac{h_k}{k}s C_m .
```

Average over cyclic orders, using $\mathbb E h_t=s a_t/\binom{s}{t}$. This is (2). Therefore $L=M-a_k\le (1-C_s/C_m)M$, which proves (1).

## Selecting the facets

Enlarge the given family to a maximal intersecting family $\mathcal B$ of nonempty cliques of size at most $R$, by inclusion. Every eligible clique meeting all members is then in $\mathcal B$. Use the preceding weights with $\mathcal A=\mathcal B$. For a fixed rank $k$, keep every facet that meets all members of $\mathcal B$. Every facet supporting a selected $k$-clique is kept. The extra kept facets will be useful.

Within each component the kept nodes form a subtree, possibly empty. Indeed, for any $A\in\mathcal B$ the nodes meeting $A$ are a union of vertex subtrees. The nonempty subtrees in this union meet pairwise, by the edge condition and because $A$ is a clique. Their union is connected. Intersect these subtrees of nodes over $A$.

**Observation.** A $k$-clique $B$ in kept nodes of two different components belongs to $\mathcal B$. Otherwise choose $A\in\mathcal B$ disjoint from $B$. If $X,Y$ are the two kept nodes, choose $x\in X\cap A$ and $y\in Y\cap A$. Each is adjacent to all of $B$, and they are equal or adjacent. Hence $`B\cup\{x,y\}`$ lies in a facet meeting both $X$ and $Y$ in at least $k+1$ vertices. This joins the components, a contradiction. The connecting facet need not have been kept.

## Folding one kept subtree

In a nonempty kept subtree $\mathcal T$, write $U$ for the vertices occurring in its nodes. Give all vertices in $U$ colors from $[m]$ so each node uses each color exactly once. Starting at any node, retain the colors on the parent intersection and use the remaining colors bijectively on the new vertices. Running intersection makes this consistent.

For each edge $e$ of the subtree let $S_e$ be the intersection of its nodes and $s_e=|S_e|$. Deleting $e$ gives two sides whose vertex unions intersect exactly in $S_e$. There is no edge of $H$ between their two exclusive parts. In fact, the subtrees of two such vertices cannot meet even in the original tree, and the edge condition would force a common node.

Let $\mathcal B(\mathcal T)$ count each selected $k$-clique in its nodes once, and let $b(\mathcal T)$ be the number of distinct sets of colors it uses. Then

```math
 |\mathcal B(\mathcal T)|\le b(\mathcal T)
       +\sum_{e\in E(\mathcal T)}(C_m-C_{s_e})\pi(S_e).          \tag{3}
```

For one node this is injectivity. Split along any edge $e$ and write $S=S_e$. A color support counted on both sides has representatives $B_1,B_2$. Let $T\subseteq S$ consist of those vertices whose colors occur in the support. Each $B_i\cap S$ is contained in $T$ even if some colors of $S$ were reused far from the cut. A clique in $\mathcal B$ missing $T$ would have to meet both exclusive parts to hit $B_1,B_2$, which is impossible. Consequently $T$ is nonempty and belongs to $\mathcal B$ by maximality.

For $|T|=k$ the support is precisely that of the selected clique $T$ in both sides. Such duplications cancel when counting the union of the two actual families. Conversely every actual repeated clique is in $S$ and has this kind of support. The other shared supports number at most $\sum_{t\lt k}a_t\binom{m-|S|}{k-t}$, since their colors outside $S$ have at most that many choices for each $T$. On subsets of $S$ the upward closure agrees with $\mathcal B$. Apply (1) and induct over the two sides. This proves (3).

Now $b(\mathcal T)\le C_m\pi(U)$ by the bag estimate on the color classes. The right side after substitution in (3) is exactly the sum of $\pi(B)$ over the distinct $k$-cliques $B$ in the nodes of $\mathcal T$. Indeed, sum $C_m\pi(X)$ over nodes $X$ and subtract $C_{s_e}\pi(S_e)$ over edges. The nodes containing each clique form a subtree, so the clique is counted once. Applying the same count to individual vertices gives $\sum_X\pi(X)=\pi(U)+\sum_e\pi(S_e)$, as required.

## Finishing the count

Sum the bounds over the nonempty kept subtrees. If a $k$-clique $B$ occurs in $q>1$ components, it is selected by the observation. Correcting multiplicities therefore subtracts $q-1$ on the left and $(q-1)\pi(B)\le q-1$ on the right. This preserves the inequality. Adding the nonnegative weights of cliques outside the kept nodes gives the claimed weighted sum of stars. Restricting back from $\mathcal B$ to $\mathcal F$ only reduces the left side.

For strictness, if the original count is positive and the final inequality is tight, a kept subtree with a positive count has equality in its color-bag estimate. For $k=R$ and $\mu>2R$ the strict clause of the imported estimate puts a single vertex in every member of the enlarged family and hence of the original one.

## Checks and remaining questions

Run the [finite check](check_clique_trees.py) from the repository root with Python 3.10 or later.

```sh
python3 results/holroyd-talbot/check_clique_trees.py
```

It enumerates all 2,745 intersecting antichains of nonempty subsets summed over ground sizes one through five, including one empty family per size. It checks (2) on their distinct count profiles in 3,132 parameter tests. It also generates 192 sample clique trees at ranks two through four, chooses maximal intersecting families greedily and checks 750 merges. In 1,616 duplicate supports a color of the separator is used by a different vertex in some representative. These checks test the elementary arguments. They do not verify the imported exterior results.

A paired example clarifies the threshold in the gluing step. Two distinct maximal cliques can overlap in exactly $k$ vertices, but a disjoint witness forcing the contradiction gives a common extension with $k+1$ vertices on each side. The components must therefore be formed using the latter threshold. Keeping only nodes which already contain a selection could disconnect a tree, so the proof keeps nodes meeting all selected cliques.

A stronger interpolation of exterior rank after deleting a label fails. In the graph whose cliques we count, join an edge $ix$ to $b$ disjoint edges, retaining the edge $ix$. Every facet has four vertices. There are $5b+1$ pairs, $2b+1$ through $x$, and $2b$ through $i$ avoiding $x$. The latter wedges have rank three in dimension four and two in dimension three for $b\ge 2$. The proposed charge of the rank drop divided by $\binom31$ on every pair through $x$ would require $2b+(2b+1)/3\le(5b+1)/2$, which fails for $b>1$. We use no such interpolation.

The proof still needs a way of comparing unequally sized facets along large separators, and of replacing the tree when its cuts fail to separate the two exclusive parts. The [November note](https://github.com/1337isnot1337/solved-conjectures/blob/99ed4da99dec528dee5cc19fea764af8e5c722f2/research/holroyd-talbot/README.md) concerns a different type of compression. See the [source and eligibility record](https://github.com/1337isnot1337/solved-conjectures/issues/348#issuecomment-7649312792) for the unrestricted problem, including the later work on ordinary coronas. The present specialization was also checked against Peng and Wu's simplex, two-facet, bounded vertex multiplicity and ordered-clique cases, and by targeted searches on chordal complements, clique trees and small overlaps. These searches did not locate this extension. They do not certify priority.
