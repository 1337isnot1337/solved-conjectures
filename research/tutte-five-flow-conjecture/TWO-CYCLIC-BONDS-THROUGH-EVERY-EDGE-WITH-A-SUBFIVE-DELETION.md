# Two cyclic bonds through an edge after deleting its endpoints

Let $`G`$ be a simple cubic graph of cyclic edge connectivity $`p\ge6`$ and girth at least seven. Fix any edge $`uv`$, delete its two endpoints to obtain $`H`$, and suppress the four resulting degree-two vertices to obtain $`Y`$. If $`G`$ has no nowhere-zero five-flow and $`H`$ has a circular $`r`$-flow with $`r<5`$, there are **two distinct cyclic bonds of $`G`$ through $`uv`$**. Each has width $`5a`$ for a positive integer satisfying

```math
             \lceil p/5\rceil\le a\le 1/(5-r).
```

Both bonds leave the two other neighbors of $`u`$ on its side and the two other neighbors of $`v`$ on its side. Their shores also exhibit at most two connected, terminal-free regions separating these two neighbor pairs in $`H`$. In particular, in a smallest bridgeless cubic counterexample, **every** adjacent-vertex deletion gives

```math
             5-\frac{1}{\lceil p/5\rceil}\le \phi_c(Y)\le 5.       \tag{AD1}
```

For $`p\ge6`$ the lower bound is at least $`9/2`$. The operation deletes the endpoints of a single edge. A different restoration theorem applies to [deleting two independent edges](NINE-HALVES-AFTER-TWO-INDEPENDENT-EDGE-DELETIONS.md).

## Repairing the two missing vertices

The four spoke owners are distinct. $`H`$ has minimum degree two. If it were disconnected, each component would contain a cycle and would be separated in $`G`$ by at most the four spokes. Either shore of a bridge in $`H`$ would likewise contain a cycle, since at most one vertex could have degree less than two in that shore. After restoring the two vertices there would be a cyclic cut of width at most five. Thus $`H`$ is connected and bridgeless. Suppressing its four degree-two vertices preserves circular flows. The resulting cubic graph $`Y`$ is simple, since a loop or a parallel pair would lift to a cycle of length at most six. It has six fewer vertices than $`G`$. Minimality therefore gives the upper bound in (AD1) under the [usual connectivity and girth reductions](README.md#tuttes-5-flow-conjecture).

Orient $`H`$ using the circular flow, with values in $`[1,r-1]`$. For a vertex set $`X`$, let $`a(X),b(X)`$ count its outgoing and incoming edges, and put $`C(X)=4a(X)-b(X)`$. Conservation gives $`b(X)\le(r-1)a(X)`$. Every nonempty proper shore has edges in both directions, so its integer capacity satisfies

```math
                   C(X)\ge(5-r)a(X)>0.                                \tag{AD2}
```

Write $`d`$ for the vector taking value $`+1`$ at the two spoke owners on the $`u`$ side, $`-1`$ at the two on the $`v`$ side, and zero elsewhere. The integral transshipment criterion gives currents in $`[1,4]`$ on the fixed orientation with net outward divergence $`d`$ exactly when $`d(X)\le C(X)`$ for every shore. This follows by first assigning one to each edge and then routing the remaining integral divergences with edge capacities three. A solution extends to $`G`$ by sending one unit from $`u`$ into each positive owner and one from each negative owner into $`v`$, then two units from $`v`$ to $`u`$. The opposite request $`-d`$ has the reversed restoration.

If both requests fail, (AD2) forces a violating shore $`A`$ for $`d`$ and a violating shore $`B`$ for $`-d`$, each of capacity exactly one and containing both its positive owners and neither negative owner. A capacity-one shore is connected because capacity is additive on components and each contributes at least one. Its complement is connected as well, by applying the same argument to incoming capacity there. Each shore has width $`5a-1`$, since $`b=4a-1`$. Add $`u`$ to the shore containing its neighbors and $`v`$ to the opposite shore. The restored $`uv`$ is the only additional crossing edge. The path between each pair of neighbors in its own connected shore gives a cycle through its restored vertex. The two resulting cyclic bonds have the widths claimed. They are distinct, since complementary shores of capacity one would give $`2=3|\delta A|`$ upon adding the two capacities. At $`r=5-1/a`$, any witness of width $`5a`$ saturates the conservation inequality. Every outgoing edge of its original shore in $`H`$ carries $`r-1`$ and every incoming edge carries one.

## The terminal-free regions between the two bonds

Set $`I=A\cap B`$, $`O=V(H)\setminus(A\cup B)`$, $`P=A\setminus B`$ and $`Q=B\setminus A`$. The marked pairs lie in $`P`$ and $`Q`$ respectively. Let $`C^-(S)=C(V(H)\setminus S)`$ be the analogous incoming capacity. Counting each edge in the four regions gives

```math
          2=C(I)+C^-(O)+3|E_H(P,Q)|.                                 \tag{AD3}
```

Indeed each edge between $`P`$ and $`Q`$ contributes $`4-1=3`$ to the submodularity difference, in either direction. All terms are nonnegative. Thus $`P,Q`$ have no edge between them in $`H`$, and $`uv`$ is the only edge between $`P\cup\{u\}`$ and $`Q\cup\{v\}`$ in $`G`$. Split $`I`$ and $`O`$ individually into their connected components. Their positive integral capacities, outgoing on $`I`$ and incoming on $`O`$, sum to two. There are exactly one or two components in these two lists combined. They contain no marked vertex; every path from one marked pair to the other in $`H`$ meets one of them. Edges between an $`I`$ component and an $`O`$ component are allowed.

Each listed component $`Z`$ is the shore of a physical bond of $`G`$. To see this for $`Z\subseteq I`$, the complement of $`I`$ in $`G`$ is the union of the two connected restored shores opposite $`A,B`$, connected by $`uv`$. Every other component of $`I`$ attaches there. The complement also contains one of the restored cycles. For $`Z\subseteq O`$ use the restored $`A,B`$ shores instead. If its respective capacity is $`c\in\{1,2\}`$, then $`Z`$ has width $`5h-c`$ with $`1\le h\le c/(5-r)`$, by (AD2) in the appropriate direction. Either $`Z`$ is cyclic and its bond has cycles on both sides, or it is a tree with exactly $`5h-c-2`$ vertices by cubic degree counting.

## A density consequence for small circular flow numbers

Fix $`r_0<5`$ and put $`w=5\lfloor1/(5-r_0)\rfloor`$. Assume $`G`$ is a smallest counterexample on $`n`$ vertices. Any edge whose smoothed adjacent-vertex deletion has circular flow number at most $`r_0`$ lies on at least two of the above cyclic bonds of width at most $`w`$. A circular optimum is attained, by compactness on finitely many orientations. If $`w<p`$ there are no such edges. Otherwise let $`B_w`$ be the [uniform bound on small bonds separating two given vertices](CONTRACTION-MINORS-FOR-ALL-SMALL-TERMINAL-BONDS.md). Each cyclic bond has smaller shore order at least the girth $`g`$, and the sum of smaller shore orders over all bonds of width at most $`w`$ is at most $`B_w(n-1)`$. Counting edge–bond incidences twice for every such edge bounds their number by $`wB_w(n-1)/(2g)`$.

More generally, if there are at least $`\alpha n`$ such edges for a fixed $`\alpha>0`$, the packing statement in the linked note gives at least $`c(r_0,\alpha)n`$ disjoint, mutually nonadjacent copies of one bounded-order cyclic shore. The crossing edge and its endpoint on the shore can be distinguished, by a further finite pigeonhole selection. This restricts a possible concentration of near-minimum circular flow values. The circular numbers of the deleted graphs can still all equal five.
