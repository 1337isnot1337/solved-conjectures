# A large orbit of a neighbor forces a Hamilton cycle

[Lovász’s problem](https://www.proofatlas.ai/open-problems/#problem-lovasz-conjecture-on-hamiltonian-paths-in-vertex-transitive-graphs) · ProofAtlas rank 320 · [Issue 2007](https://github.com/1337isnot1337/solved-conjectures/issues/2007)

[Sources, example and proof audit](SUBORBIT-AUDIT.md)

## Theorem

There is an absolute constant $M$ with the following property. Let $X$ be a finite connected simple graph and $G$ a vertex-transitive group of automorphisms. Let $N$ be an elementary abelian normal subgroup of $G$. If on **some** edge $xy$ the orbit of $y$ under the stabilizer $N_x$ has size at least $M$, then **the graph has a Hamilton cycle**.

The characteristic can be two. The degree of $X$, the order of the quotient and the dimension of $N$ are unrestricted. There is no minimal-counterexample assumption.

**Corollary.** For every prime $p\ge M$, if an abelian normal subgroup of $G$ contains an element of order $p$ fixing a vertex, then $X$ has a Hamilton cycle. Indeed take $N$ to be the subgroup killed by $p$. Some adjacent vertices have different stabilizers in $N$, since otherwise the common nontrivial stabilizer would fix the entire graph. The two stabilizers have equal order, so the orbit size is at least $p$.

The proof uses the strong thin tree theorem to make the number of visits to each quotient vertex both bounded and exactly equal. It then adapts the [two-graph lift](https://github.com/1337isnot1337/solved-conjectures/blob/3f94f61d9d95d0a3682abf3ef0e61c1ce4565b87/research/lovasz-hamiltonian-path/mixed-steps.md). Large interfaces provide complete bipartite pieces in which we can join cycles. At smaller interfaces we keep enough affine matchings to retain connectivity. The size of a stabilizer orbit only needs to be large at **one** edge because the large interfaces form a spanning regular graph of positive degree, possibly disconnected.

## 1. A closed walk with constant multiplicity

Let $C$ be the absolute constant in [OpenAI, *The strong thin tree conjecture*, Theorem 1.1, September 23, 2026](https://github.com/openai/math/tree/main/preprints/The-strong-thin-tree-conjecture-September-23-2026). We use exactly the assertion that a finite loopless $d$-edge-connected multigraph on at least two vertices has a spanning tree meeting every cut in at most $C/d$ times its size. Fix an integer $h\ge\max(2,C)$.

**Lemma.** Every finite connected simple vertex-transitive graph $Y$ of positive degree admits a closed walk visiting each vertex exactly $h$ times, with cyclic counting.

Write $d$ for the degree. Form the bipartite double cover, with a left and a right copy of every vertex and an edge $u_Lv_R$ for every ordered adjacency. This graph is vertex-transitive by the diagonal action and interchange of sides. Each component is vertex-transitive, $d$-regular and $d$-edge-connected.

For the last assertion, in a connected simple vertex-transitive $d$-regular graph take a minimum nontrivial edge cut and choose a shore $A$ of smallest possible size among all such cuts. Distinct translates of $A$ are disjoint. If two overlap without agreeing, their nonempty differences are smaller shores and the sum of their cut sizes is at most the sum for the original sets, by counting edges. This violates minimality. The setwise stabilizer therefore acts transitively on $A$. Its vertices all have the same positive external degree $b$, and internal degree at most $|A|-1$. Hence $|\delta(A)|=b|A|\ge b+|A|-1\ge d$.

Take a thin spanning tree in each component of the double cover and denote their union by $T$. It satisfies the same cut bound over the whole cover. We extend $T$ to an $h$-regular bipartite multigraph using only edges of the cover, with repetitions allowed. Every vertex $v$ needs $h-\deg_T(v)$ further edges, a nonnegative number by thinness on the singleton. The two sides have equal total demand.

For any set $A$ of left vertices let $B$ be its full right neighborhood. The cut of $A\cup B$ has size $d(|B|-|A|)$, all going from $B$ to the left complement. Consequently

```math
 \sum_{v\in B}\deg_T(v)-\sum_{u\in A}\deg_T(u)
 =|\delta_T(A\cup B)|\le h(|B|-|A|).
```

This says the demand of $A$ is at most that of $B$. Hall’s theorem on copies according to demand supplies the extra edges. Identifying the two copies of each vertex and directing edges from left to right gives indegree and outdegree $h$. Its underlying graph is connected, since each cover component projects onto all vertices by lifting walks and its tree connects that component. An Euler tour proves the lemma.

## 2. The two kinds of interface

Choose an integer $m\ge 2$ large enough that, writing $H=5mh$ and $P=2^m$, we have

```math
 P\ge (128H)^6 .
```

This is possible by exponential growth. We may take $M=P^{10}$. The following parameters depend on the characteristic $p$ of $N$.

* For $p\ge P$, put $t=k=s=1$.
* For $p\lt P$, let $t$ be the least positive integer with $p^t\ge P$, and put $k=2t$ and $s=5t$.

Thus $t\le m$, $hs\le H$, and $q=p^k\ge p^t\ge P$. When $p\lt P$ we have $p^s=(p^t)^5\lt P^{10}$.

Let $K$ be generated by the stabilizers $N_x$ of all vertices. This is a nontrivial elementary abelian normal subgroup of $G$ with $K_x=N_x$. In each $K$-orbit $B$ the stabilizer is constant, say $H_B$, since $K$ is abelian. The blocks have equal size and the $H_B$ have equal dimension. Identify each block with $V_B=K/H_B$ by choosing an origin.

Ignore loops in the quotient on the blocks. At each adjacent pair $A,B$ set

```math
 U_{B,A}=(H_B+H_A)/H_B,\qquad
 j(A,B)=\dim U_{B,A}=\dim U_{A,B}.
```

The orbit size in the hypothesis is $p^{j(A,B)}$ on this interface. The witnessing edge goes between different blocks, since a stabilizer fixes its own block. Let $R$ keep pairs with $j(A,B)\ge s$ and $S$ keep pairs with $j(A,B)\lt s$. By our parameters $R$ has an edge, including in the case $s=1$. Both graphs are invariant under the transitive action of $G$ on the blocks. Thus $R$ has positive degree everywhere and $S$ does too if nonempty.

In each component of $R$ and of nonempty $S$ use the lemma to obtain directed steps with $h$ incoming and $h$ outgoing at every vertex. Their combined underlying graph is connected, since their walks connect each component of each type. In the $R$ steps choose a directed cycle cover $F$ by Hall’s theorem on tails and heads.

For each ordered pair used take one $K$-orbit of directed edges. It consists of pairs agreeing modulo $H_A+H_B$ up to translation. Indeed the pairs are translates of the images of a single variable in $K$ under the two quotient maps. This gives disjoint complete bipartite pieces with sides cosets of $U_{A,B},U_{B,A}$ and common size $p^{j(A,B)}$. Use the same pieces for repeated steps of that ordered pair.

Keep the full pieces for $R$. For each $S$ step $B\to D$ take $s$ **affine perfect matchings**, with possible repetitions. To do so choose an affine isomorphism $T:V_B\to V_D$ inducing the prescribed translation between the quotients by $U_{B,D},U_{D,B}$. Such a map exists by choosing complements and any isomorphism between the two kernels. Use $T$ and its translates by a basis of $U_{D,B}$, padding with copies of $T$ to reach $s$. This works since $1+j(B,D)\le s$. Inside each piece their union is connected. A translated matching and the reverse of $T$ allow a move by a basis vector on the head side, and $T$ meets all tails. There are now $g=hs\le H$ incoming and outgoing matching occurrences at each block if $S$ is nonempty. Otherwise set $g=0$.

**Full connectivity.** Before the replacement by affine matchings, every component of the chosen edge orbits meets every block by lifting walks, forgetting orientation. It is invariant under each $H_B$, since this group fixes a point of the component and permutes the components. Together they generate $K$, transitive on each block, so there is one component. The replacement preserves this by the connectivity inside each piece just proved. This order of argument matters because an individual affine matching need not be $K$-invariant.

## 3. Choosing subspaces and allocating turns

For each block $B$ choose $k$-dimensional subspaces $I_B,O_B$ in the incoming and outgoing directions of $F$ at $B$. For a matching occurrence $e:B\to D$ write $T_e$ for its affine isomorphism and $A_e$ for its linear part. Require that in $V_B$ the two subspaces

```math
 U=O_B,\qquad V=A_e^{-1}I_D
```

meet only in zero or are equal. For $k=1$ this holds automatically. For $p\lt P$ we can always arrange zero intersection. Choose the subspaces one at a time. Each choice must avoid at most $H$ already chosen subspaces of dimension $k$, transported along incident matching occurrences. Inside its prescribed direction of dimension at least $s=5t$, extend a basis successively. With $i\lt k$ vectors chosen, avoid the sums of their span with each forbidden subspace, as well as the span itself. These cover at most $(H+1)p^{2k-1}\lt p^s$ vectors since $k=2t$ and $p^t\ge P$. This gives the required choices.

Mark $U,V$ at $B$ and $A_eU,A_eV$ at $D$ for every matching occurrence. Each block has at most $4g$ marked subspaces. Choose a linear map

```math
 L_B:V_B\longrightarrow W=\mathbb F_p^t
```

onto $W$ on each marked subspace and on every incoming and outgoing $R$ direction at $B$. There are at most $6H$ requirements. On a subspace of dimension at least $k$ a uniform random map fails with probability at most $(p^t-1)p^{-k}$, by taking a union bound over nonzero functionals on $W$ annihilating the image. This is at most $1/P$ for $k=2t$. For $k=t=1$ use the exact bound $1/p$ for vanishing on a chosen line instead. The sum of the failure probabilities is below one.

At each block pair each incoming $R$ occurrence with each outgoing $R$ occurrence, giving $h^2$ possible turns. Give every turn $t+1$ labels in $W$ forming an affine basis, with disjoint sets for different turns at the block. This is possible by greedily choosing translates of a fixed affine basis. Each previously used point forbids at most $t+1$ translations and $h^2(t+1)^2\lt P$. Reserve every vertex whose image under $L_B$ belongs to these labels and assign it the corresponding turn. Write $b=h^2(t+1)$ for the total number of labels. All remaining points use the incoming and outgoing steps of $F$ by default.

Consider one node for each $R$ piece of each distinct directed pair. With full freedom to turn at a point all its incident incoming and outgoing nodes would be connected there. We still have this connectivity from just the reserved turns. Indeed, for any turn with directions $J,J'$ and label set $Z$, work inside a coset $z+J+J'$. Join $u\in J$ to $v\in J'$ when

```math
 L_B(z+u+v)\in Z.
```

On two copies of $W$ the corresponding sum graph is connected since two-step moves add differences of labels, generating the additive group of $W$. Lifting along the two surjective restrictions preserves connectivity by replacing each edge by a complete bipartite graph. Sending $u$ to the node for $z+u+J'$ and $v$ to that for $z+v+J$ proves the assertion. Nodes of repeated occurrences were identified from the start.

## 4. Choosing disjoint parts of the matchings

For each $e$ use the tail coordinates and the two marked subspaces $U,V$ above. An affine coset of either has $q$ points. We select points in each coset of $U+V$ by the following rule.

* If $U=V$, select two points.
* Otherwise the $q$ cosets of $U$ and $q$ cosets of $V$ inside it form the two sides of a complete bipartite graph. Each pair has a unique intersection point, since the sum is direct. Select the points corresponding to a Hamilton cycle of this graph.

This selects two points per coset of either subspace and connects all the cosets in this incidence graph. We need the selected matching edges to have pairwise disjoint endpoints, all outside the reserved points.

Process the occurrences in any order. Put $r=\lfloor q/(32H)\rfloor$. Additionally require for each occurrence that **fewer than $r$** of its selections lie in any coset of any marked subspace at either endpoint, transporting the head constraints by $T_e^{-1}$.

At the current occurrence each coset of $U$ or $V$ has at most

```math
 d=2bq/p^t+4Hr \le q/6
```

forbidden points. Indeed both subspaces are marked at both ends under the identification, so each end has exactly $bq/p^t$ reserved points per coset. Each of fewer than $4H$ earlier incident occurrences excludes fewer than $r$ points there. The displayed inequality follows from $b=h^2(t+1)$, $t\le m$, $p^t\ge P\ge(128H)^6$ and $4Hr\le q/8$.

Independently per coset of $U+V$ choose uniformly among admissible pairs or cycles avoiding those forbidden points. Pairs exist immediately. For cycles the remaining bipartite graph has minimum degree greater than $q/2$. To see this suffices, start from a Hamilton cycle of the complete bipartite graph on the two sides and delete unwanted edges one at a time. If a deleted edge breaks the cycle into a path $a_1,b_1,\ldots,a_q,b_q$, the degrees of $a_1,b_q$ sum to more than $q$, so some $j$ has both $a_1b_j$ and $a_jb_q$ present. These edges reclose the cycle by reversing the suffix after $a_j$.

As in the [switching estimate](https://github.com/1337isnot1337/solved-conjectures/blob/3f94f61d9d95d0a3682abf3ef0e61c1ce4565b87/research/lovasz-hamiltonian-path/mixed-steps.md#a-switching-estimate), any $r$ specified points all appear with probability at most $(10/q)^r$. For clarity, condition on the earlier requirements among these $r$. In a pair the bound per point follows from uniform sampling. In a cycle orient the new required edge $ab$ left to right. Exchange it and a disjoint right-to-left edge $b'a'$ for $ab',a'b$. The reversal of the intervening segment keeps one cycle. There are at least $q-2-r-2d\ge 2q/5$ choices avoiding earlier required edges and forbidden insertions. There are at most four preimages of each resulting cycle since the two new neighbors of $a,b$ determine the inverse move.

For any coset in the additional requirement the probability of at least $r$ selections is thus at most

```math
 \binom qr(10/q)^r\le (10\mathrm e/r)^r\le 2^{-r}.
```

Each event uses at most $q$ independent choices, each on at most $q^2$ points. Each point lies in at most $8H$ of the tested cosets. The dependency neighborhood including the event has size at most $8Hq^3$. We have $r\ge 128H$ by the choice of $P$, and $q\lt32H(r+1)\le r^2$. Therefore

```math
 \mathrm e\,8Hq^3\,2^{-r}\le 8\mathrm e\, r^7\,2^{-r}\lt 1,
```

where the last bound holds at 128 and decreases thereafter. The [symmetric Lovász local lemma, Theorem 6.1.7](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec_full.pdf#page=87) gives a simultaneous choice. This completes the induction over matching occurrences.

## 5. Joining the cycles

At the tail of each selected matching edge replace its default outgoing step with that edge. At the head replace the default incoming step. Disjointness guarantees that the other step at each endpoint is still its cover step.

**Every $R$ piece balances.** The reserved turns assign the fraction $h(t+1)/p^t$ of its side to each occurrence, on both sides. This follows by surjectivity and the $h$ possible turns for the occurrence. Each occurrence in $F$ additionally receives the fraction

```math
 1-b/p^t-2g/q
```

on both sides. Indeed the outgoing side at $B$ is a union of cosets of $O_B$, each losing two points per outgoing matching occurrence. The incoming side uses $I_B$ and the same count. Pooling the assignments to each piece gives equally many tails and heads, both nonempty.

**All piece nodes remain connected.** Before restricting the turns and matchings this follows from full connectivity in Section 2. Each point connects its incident nodes, each $R$ edge has a common node at its ends and each matching edge connects the nodes at its ends. Section 3 preserves connectivity among all nodes at each point. For a matching occurrence, the points in a tail coset of $U$ share an outgoing cover node, and the heads corresponding to a coset of $V$ share an incoming cover node. Each selected edge connects the incoming cover node of its tail to the outgoing cover node of its head. The connected choice in each coset of $U+V$ therefore restores by paths all connections of this matching, including those of unselected edges.

Now match the assigned tails and heads arbitrarily within each piece. Together with the selected matching edges this gives a directed cycle cover. Every cycle meets some piece, since selected matching edges have disjoint endpoints. If no piece contains edges of different cycles then every node has a single cycle, constant along each reserved turn and across each selected edge. Connectivity forces a single cycle. Otherwise exchange the successors of two tails of different cycles in the same complete piece to join the cycles. This preserves all assignments, so iteration proves the theorem.

## Scope and checks

The bound is existential, depending on the constant in the strong thin tree theorem. No numerical estimate of that constant, finite search, or Hamiltonicity assumption on smaller graphs is needed. The [previous restriction](https://github.com/1337isnot1337/solved-conjectures/blob/3f94f61d9d95d0a3682abf3ef0e61c1ce4565b87/research/lovasz-hamiltonian-path/mixed-steps.md) retains a much smaller explicit prime threshold for minimum-order counterexamples. A regular group action gives trivial point stabilizers, so the present theorem does not settle even the full Cayley case of Lovász’s problem.

The proof uses only one large interface to ensure positive regular degree in $R$. It uses the translated matchings on $S$ before sparsification, the identifications of repeated pieces at turns, and the two-sided coset counts even when some steps are parallel. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2007) records the source screen and author checks. A [second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2496#issuecomment-7718640068) reviewed the argument on 15 December 2026. No external refereeing or Lean verification. No claim of priority.

Cinna Davis and OpenAI Codex, 14 December 2026. Partial result on the [open Lovász problem](README.md).
