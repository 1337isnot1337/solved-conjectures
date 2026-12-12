# A restriction on all finite Burling representations

**Theorem.** Assume every tree of height and size $\omega_1$ is B-special. Let $G$ be a graph of size at most $\aleph_1$. Suppose each finite subgraph of $G$ is isomorphic to a subgraph of a finite Burling graph. Then $G$ is countably colorable.

The hypothesis follows from the Proper Forcing Axiom by Baumgartner's theorem. See [Lambie-Hanson and Stejskalová, Definition 5.1 and the paragraph following it](https://arxiv.org/pdf/2303.01366#page=17). Here a B-special coloring is a map $b$ to the natural numbers such that whenever $x\lt y$ and $x\lt z$ and the three have the same color, $y$ and $z$ are comparable. The order on a tree places ancestors first. No bound on level sizes is imposed.

Together with the [Baire tree construction](baire.md), this separates two set-theoretic regimes for a restricted form of [Erdős, Hajnal and Szemerédi, Problem 2](https://users.renyi.hu/~p_erdos/1982-11.pdf#page=4). The obstruction concerns the entire finite representation class, with no coherence required between different finite subsets. Bounded Hall ratio alone gives no such representation here.

## From pseudotrees to trees

Call a partial order $P$ a pseudotree if the strict predecessors of each point form a chain. They need not be well ordered.

**Lemma.** Under the hypothesis of the theorem, every pseudotree of size at most $\aleph_1$ admits a B-special coloring.

Enumerate its points without repetitions by an initial segment of $\omega_1$. For each point $x$, let $a(x)$ be the least index of a point above or equal to $x$. Each nonempty class $C_i$ of points with $a(x)=i$ is a chain, since all its members lie below or at the point of index $i$. The index map is nondecreasing.

On the nonempty classes put $i\prec j$ when the indices are distinct and some point of $C_i$ is strictly below some point of $C_j$. This implies $i\lt j$. In fact if $x\in C_i$ is below one member of $C_j$ then $x$ is below every member of $C_j$. Indeed comparability inside $C_j$ and the chain of predecessors give comparability with $x$, and the indices determine the direction.

It follows that $\prec$ is transitive. Moreover the classes preceding any given one are comparable, by comparing their witnesses below a common point. They are well ordered because $\prec$ respects ordinal order. Thus the class order is a tree, possibly with multiple roots, of height at most $\omega_1$. Give it a B-special coloring $b$. For countable height one can just use the heights, and otherwise one can adjoin a root if necessary.

Give $x$ the color $b(a(x))$ and one extra bit. Set the bit to one if $x$ lies below a point of some **different** class of the same $b$-color.

To check this coloring, suppose $x\lt y,z$ and all three new colors agree. Their classes are comparable in pairs by the B-special property on classes, allowing coincidences. If $y,z$ are in one class we are done. Otherwise write $i=a(y)\prec a(z)=j$ after interchanging them if needed. The bit of $x$ is one since $a(x)\ne j$. Thus the bit of $y$ is one as well. Take a class $k$ witnessing this at $y$. Both $k$ and $j$ are strictly above $i$ and have its $b$-color, so they are comparable. If $k=j$ or $k\prec j$, then $y$ is below all of $C_j$ by the witness property above and transitivity. If $j\prec k$, take a witness in $C_j$ below a point of $C_k$. It is comparable with $y$ below that point, so its larger index places it above $y$. Again $y$ is below all of $C_j$. This proves the lemma.

## Keeping just three finite conditions

By [Pournajafi and Trotignon, §3 and Theorem 4.9](https://arxiv.org/pdf/2104.07001v3) each finite Burling graph is an induced subgraph of a graph derived from a finite rooted tree. Each arc goes from a child to a member of one descending path starting at a different child of the same parent. Thus each finite subgraph of $G$ admits a pseudotree order and an orientation with the following properties.

1. The endpoints of an edge are incomparable.
2. Every strict predecessor of the tail of an arc is a strict predecessor of its head.
3. The outneighbors of each point form a chain.

Indeed, restrict the ancestor order and the arc directions to the subgraph. Deleting edges preserves all three properties. By compactness choose such an order and orientation simultaneously on $G$. Explicitly, use one binary coordinate per ordered pair for the strict order and one per edge for its direction. Irreflexivity, asymmetry, transitivity, the predecessor chain axiom and the three conditions are intersections of closed requirements on finitely many coordinates. Any finite list is satisfied on the finite set of points it mentions, so the compact binary product has a point satisfying them all.

Apply the lemma and fix one color class $X$. An arc within $X$ has its tail minimal in $X$. Otherwise a strict predecessor there would also precede the head, forcing the incomparable endpoints to be comparable. Hence the nonminimal points form an independent set. Among the minimal points the outdegree is at most one by the chain condition. This last graph is three-colorable. Each finite subgraph has at most as many edges as points, so has a vertex of degree at most two. Repeated deletion and greedy reinsertion give a three-coloring, and compactness gives one on the full set. Four colors therefore suffice on each $X$, proving the theorem.

The same proof works if in every finite representation the outneighbors have width bounded by any fixed integer $r$. Forbid $r+1$ pairwise incomparable outneighbors in the compactness step. The minimal points then have outdegree at most $r$, so $2r+2$ colors suffice per class.
