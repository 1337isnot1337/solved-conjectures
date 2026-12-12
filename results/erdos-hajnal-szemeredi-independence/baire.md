# The linear independence bound from a nonmeager set

[Issue 836](https://github.com/1337isnot1337/solved-conjectures/issues/836) concerns [Erdős, Hajnal and Szemerédi, Problem 2, p. 120](https://users.renyi.hu/~p_erdos/1982-11.pdf#page=4). The order and the chromatic number must **both** be the first uncountable cardinal. The proportion of an independent set in each finite subgraph must have an absolute positive lower bound.

**Theorem.** Suppose Baire space contains a nonmeager set of size $\aleph_1$, equivalently $\mathop{\mathrm{non}}(\mathcal M)=\aleph_1$. Then there is a graph $G$ with

```math
 |V(G)|=\chi(G)=\aleph_1,\qquad
 \alpha(G[S])\ge (|S|+1)/3
```

for every nonempty finite set $S$ of vertices. Every finite induced subgraph is a Burling graph.

The hypothesis holds under CH and also in models with larger continuum. The [companion obstruction](special.md) shows that under the Proper Forcing Axiom no graph with the stated finite Burling property works. The [forcing proof](coloring.md) removes the representation hypothesis, and the [iteration](iteration.md) gives the negative consistency direction over ZFC.

## Why a Baire tree suffices

Use a tree $T$ of size $\aleph_1$ consisting of sequences of ordinals below $\omega_1$ of countable ordinal length. Include the empty sequence, all initial segments and all one-step extensions of each node. Order nodes by extension, with longer sequences higher. A subset is open if it is upward closed and dense if each node has an extension in it. We require the Baire property that the intersection of every countable list of dense open sets is dense.

Use the sibling construction of [Worker 15's continuum proof](continuum-tree.md). Write $C(t)$ for the cone at $t$ including $t$, and $ti$ for the child with last entry $i$. For each $t$ inject $C(t0)$ into the nonzero indices of its children via a map $j_t$. For each $q$ in this cone draw arcs

```math
 t j_t(q)\ \longrightarrow\ x
 \qquad (t0\le x\le q).
```

Take the underlying simple graph. The [finite branching count](continuum-tree.md#the-finite-bound) applies without change. For clarity, if $S$ has $L$ maximal nodes, at most $L-1$ nodes of $S$ send an arc into $S$. Indeed a source is a nonzero child whose parent also has the zero child cone occupied. At each branching parent the number of such sources is at most the number of occupied child cones minus one. These excesses sum to $L-1$ by counting edges of the finite tree of maximal nodes and their pairwise longest common prefixes. Thus $|S|-L+1$ nodes form an independent set. On the maximal nodes, outdegrees are at most one because the targets of each source form a chain. This subgraph is a forest since a cycle would have to be directed and each arc decreases lexicographic order. The larger of $L/2$ and $|S|-L+1$ is at least $(|S|+1)/3$.

Suppose $f$ is a proper coloring by natural numbers. Write $P(t)=f[C(t)]$. For each color $i$ use the dense open set of nodes $s$ such that either $i$ is absent from $P(s)$ or $i$ belongs to $P(u)$ for **every** $u\ge s$. Indeed, if the second condition fails, take a witness to the failure. Applying the Baire property yields a node $t$ with $P(u)=P(t)$ throughout its cone.

Above $t0$, for each $i\in P(t)$ it is now dense open to have passed a vertex of color $i$ on the interval starting at $t0$. The Baire property holds in this cone too, by adjoining to each dense open set all nodes incompatible with $t0$. Hence there is a single $q\ge t0$ whose interval from $t0$ realizes every color of $P(t)$. But $t j_t(q)$ lies in the cone of $t$ and sees this entire interval. This contradiction proves the chromatic assertion. The two applications of category replace closure under arbitrary countable chains.

To see the finite representation, start with $S$ and the empty sequence. For each source of an arc inside $S$, add its parent $t$, the child $t0$ and the endpoint $q$ defining its outgoing interval. On this finite set use the tree order inherited from $T$, with each nonroot node joined to its closest retained strict predecessor. At each specified parent take $t0$ as the last-born child. Choose last-born children arbitrarily elsewhere. The sources in question are still immediate, non-last-born children. Assign them the retained path from $t0$ to $q$, and assign empty paths elsewhere. Restriction to $S$ gives exactly the original induced graph. This is the derived-tree description in [Pournajafi and Trotignon, §3 and Theorem 4.9](https://arxiv.org/pdf/2104.07001v3).

## Building the tree at the required size

Fix a nonmeager $A\subseteq\omega^\omega$ of size $\aleph_1$. Enlarge it by prepending every finite string of natural numbers to every member. This keeps its size and makes its intersection with every basic open cylinder nonmeager, since the prefix map is a homeomorphism onto the cylinder.

Build $T$ by levels, starting with the root and always taking all children. As each level is finished, fix an injection of that level into $\omega_1$. The code of a node is the pair consisting of its height and its index under that injection.

At a nonzero countable limit $\delta$, include all prolongations to height $\delta$ by zeros of all nodes at earlier levels. This is possible by induction and ensures that every node has extensions at every later level. Form the **countable** set $U_\delta$ of earlier nodes with both code entries below $\delta$. When $U_\delta$ is closed under initial segments, contains the root, and each of its nodes extends inside it to every higher level below $\delta$, do the following additional step.

Fix heights cofinal in $\delta$, starting with zero and strictly increasing. From each node of $U_\delta$ at a listed height, enumerate by the natural numbers its extensions at the next listed height, allowing repetitions. Following any input $a\in\omega^\omega$ from the root, use entry $a(n)$ to select the next extension at step $n$. Take the union of this chain. For each $a\in A$ put this union at level $\delta$. All its shorter restrictions are already in the tree. This completes the recursive instruction. Each level has at most $\aleph_1$ nodes, so the full tree has exactly $\aleph_1$.

Let $D_n$ be any countable sequence of dense open sets of the finished tree and fix a starting node $p$. Choose a countable nonzero limit $\delta$ such that $U_\delta$ contains $p$ and the root and is closed under the following choices.

* For each node, take its restrictions at all smaller heights.
* For each node and each larger height below $\delta$, take its prolongation by zeros to that height.
* For each node and each $n$, take a fixed extension in $D_n$.

Such a $\delta$ exists. Fix the choices in the finished tree. Start above the code entries of $p$ and of the root, then take a strictly larger countable ordinal above all output code entries for inputs below the current ordinal. The inputs include both node codes and any height parameters. Repeat countably often and take the supremum. Every finite input below this limit occurs at some stage, as required.

The extra step at $\delta$ therefore ran. Some finite string of choices reaches an extension of $p$. For each $n$ the set of inputs whose chain reaches $D_n$ is open dense in Baire space. After any prefix, take the chosen extension in $D_n$ inside $U_\delta$, prolong to a listed height, and follow its restrictions at intervening heights. The cylinder of the fixed string reaching above $p$ contains a nonmeager part of $A$, so some input there from $A$ meets all these open dense sets simultaneously. Its union is a node at height $\delta$ above $p$ and in every $D_n$. This proves the Baire property.

## Beyond CH

For example, force with finite partial functions from $\omega_2\times\omega$ to $\omega$. The finite delta-system argument gives the countable chain condition, hence cardinals are preserved. The coordinate reals are pairwise distinct. The first $\aleph_1$ of them form a nonmeager set. Indeed, any proposed meager cover lies inside a countable union of closed nowhere dense sets. A real coding these sets depends on countably many coordinates, by taking countable antichains deciding each entry. A coordinate among the first $\aleph_1$ outside this support is Cohen generic over the intermediate model of those coordinates. It avoids the coded union, since the complements give countably many dense open requirements. Thus the theorem can apply even when the [full sequence tree](continuum-tree.md) is too large.
