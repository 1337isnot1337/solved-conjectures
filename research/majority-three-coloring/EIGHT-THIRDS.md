# A sharp eight-slot cover when two vertices meet all odd directed cycles

We address the second fractional question in [Ben-Ameur and Maddaloni, §7](https://arxiv.org/pdf/2610.11997v1#page=19). All digraphs are finite and loopless with no repeated arcs. Opposite arcs are allowed.

**Theorem.** Suppose deleting at most two vertices from $D$ destroys every odd directed cycle. Then $D$ has eight majority-stable sets covering each vertex exactly three times **if and only if** no terminal strongly connected component is isomorphic to a directed triangle.

The conclusion still holds if deleting at most two vertices leaves every strong component either bipartite in its underlying graph or symmetric (each internal arc has its reverse).

Give the eight sets weight $1/3$ each to obtain a fractional majority coloring of cost $8/3$. This bound is sharp even when deleting one vertex makes the digraph acyclic. Without any deletion hypothesis, an exact terminal directed triangle forces fractional cost at least three, since a majority-stable set contains at most one of its vertices. It also rules out the eight-set conclusion. A triangle with additional internal arcs need not have this property.

## Proof

Let $d(z)$ be the original outdegree and put $k(z)=\lfloor d(z)/2\rfloor$. A set is **safe** if each member $z$ has at most $k(z)$ successors in it. Every subset of a safe set is safe. We give each vertex three distinct slots from a palette of eight and require that the vertices in each slot form a safe set. Different slots may contain identical sets. Digits written together, such as $145$, denote a set of slots.

### Extending two colors

We use the binary extension idea of [Anastos, Lamaison, Steiner and Szabó, Lemma 10 and Proposition 1 in v1](https://arxiv.org/pdf/1911.01954v1#page=5). If a digraph has no odd directed cycle, every strong component is bipartite. Indeed, inside the component two directed paths from a root to the same vertex have the same parity, by appending a common return path and decomposing closed walks into cycles. Parity gives the bipartition.

Suppose every strong component of $D[R]$ is bipartite or symmetric. Precolor all vertices outside $R$ with two colors. We can extend so that each vertex in $R$ has at most half of its successors of its own color. There is no requirement at the precolored vertices.

Process the components of $D[R]$ in reverse topological order. All external successors of the current component have fixed colors.

* In a bipartite component start with its two sides colored oppositely, then switch any violating vertex. Each vertex switches at most once. Before a first repeated switch, a previously switched vertex could only have seen its neighbors move from its new color to the other one. Since it was safe just after its own switch, it cannot require a second.
* In a symmetric component minimize the number of monochromatic internal edges, counting each opposite pair once, plus the number of monochromatic arcs from the component to fixed vertices. Switching a violating vertex would decrease this sum.

This property of the components passes to induced subgraphs. We can also give any neutral exterior vertex a dummy color when only upper bounds on the two actual color counts are needed.

### Choosing the exceptional vertices

Choose a smallest set $F$ whose deletion leaves components of the stated types, and among these choices maximize the number of its members of outdegree at least two. We have $|F|\le2$. Each $f\in F$ belongs to a directed cycle avoiding $`F\setminus\{f\}`$, since otherwise adding $f$ back creates only a singleton component.

Suppose $d(f)=1$. Follow such a cycle until reaching a vertex of outdegree at least two, if one exists. Replacing $f$ in $F$ by that vertex would leave $f$ on a forced path ending at the deleted vertex, so it lies on no remaining cycle. All other components lie inside the old ones. This contradicts our maximizing choice. Thus $f$ lies on a terminal cycle all of whose vertices have outdegree one. The cycle must be odd by minimality of $F$, and has length at least five by hypothesis. Different representatives of this kind lie on disjoint cycles. We handle these cycles at the end.

If $F$ is empty, repeat each safe binary class three times and leave two slots empty. For one exceptional vertex $u$ of degree at least two, precolor it and extend. Only $u$ can violate. Use the opposite class three times and its own class without $u$ twice. In each of the last three slots put $u$, and partition the other members of its class among those slots, distributing its successors evenly. This works since $d(u)\le3k(u)$. The same construction works with any binary coloring having only one violation of outdegree at least two.

### Two exceptional vertices of outdegree at least two

Let $`F=\{u,v\}`$ and write $k=k(u)$, $\ell=k(v)$. Let $\delta,\varepsilon$ indicate the arcs $u\to v,v\to u$ respectively. Put $M=d(u)-\delta$ and $N=d(v)-\varepsilon$.

First color $u,v$ **oppositely** and extend. We may assume both violate, by the preceding paragraph. Let $X,Y$ be the respective sets of same-color successors of $u,v$ in this coloring. They are disjoint and outside $F$, with $x=|X|\ge k+1$ and $y=|Y|\ge\ell+1$. The common successors outside $F$ number at most

```math
M+N-x-y,
```

because the union of the two outside neighborhoods contains $X\cup Y$.

Now color $u,v$ **alike** and extend again. Let $A$ be the other vertices of their color, and $B$ the opposite class. Write $m,n$ for the numbers of successors in $A$ of $u,v$ respectively and $h$ for the number in $A$ common to both. Thus $h\le M+N-x-y$.

Use $B$ three times. Within the five other slots give $u,v$ triples $U,V$ respectively. Any three slots for each member of $A$ are safe at that member, since each such slot is a subset of $A\cup F$ and the second extension was safe there outside $F$.

Only the loads at $u,v$ remain. A target in $A$ of $u$ alone can use the two slots outside $U$ and any one available slot in $U$. Thus, after assigning the common targets, only the total remaining capacity matters for these private targets. The analogous statement holds for $v$. A vertex targeted by neither takes any triple.

If $m\le3(k-\delta)$ and $n\le3(\ell-\varepsilon)$, take $U=V=123$. Give each target $4,5$ and one slot of $123$. First balance the $h$ common targets across $123$. Each load is at most $\lceil h/3\rceil\le\min(k-\delta,\ell-\varepsilon)$. Private targets fit in the remaining capacity.

For this choice to fail, a failing vertex must point to the other and have degree 2, 3 or 5. Indeed $d-1\le3(\lfloor d/2\rfloor-1)$ for $d=4$ or $d\ge6$. Degree two with such an arc could not have violated the opposing coloring. We handle degree three first. Two exceptional subcases will use the opposing coloring again.

#### A failure at degree three

Name the failing vertex $u$, choosing the one with larger target count if both fail at degree three. We have $\delta=k=1$, $M=x=2$ and

```math
h\le N-y\le\ell-\varepsilon.
```

* If $m=1$, take $U=123$, $V=124$ and give the sole target of $u$ the triple $345$. At $u$ this avoids the two slots shared with $v$. At $v$ this uses at most one place in slot 4. Its total capacity for the $n$ targets is $3\ell-2\varepsilon$, sufficient since $n\le2\ell+1-\varepsilon$ unless $\ell=\varepsilon=1$. In that case $v$ has degree three and $n\le1$ by our choice of $u$.
* If $m=2$, take $U=123$, $V=145$ and give the two targets of $u$ the triples $245$ and $345$. At $v$ each common target uses slots 4 and 5, each of capacity $\ell\ge h$. Counting all common and private targets, this works if $n+h\le3\ell-\varepsilon$.

In the second case, failure of the last inequality together with $n\le N\le2\ell+1-\varepsilon$ and $h\le\ell-\varepsilon$ forces $\varepsilon=0$, $h=\ell$ and $n=N=2\ell+1$. Since $h\le N-y$, we have $y=\ell+1$. Thus $X,Y$ are both contained in $A$, and both opposing violations have excess one.

Take three copies of each opposing color class. Remove one member of $X$ from each copy on the $u$ side, and one of $Y$ from each copy on the $v$ side. This makes all six slots safe. On each side use two distinct targets, one twice and the other once. Put all four targets in a seventh slot and the two twice-removed targets in an eighth. Both slots are subsets of $A$, so they are safe. All lost memberships are restored.

#### A failure at degree five

After renaming, the remaining failure requires $\delta=1$, $k=2$ and $M=m=4$. Here $x\ge3$ and $h\le1+\ell-\varepsilon$.

If $h\le\ell$, take $U=123$ and $V=124$. Give all four targets of $u$ the slots $4,5$ and one slot from the multiset $3,3,1,2$, giving the threes to common targets first. This respects the capacity at $u$. At $v$ the common targets use $h$ places in slot 4 and $\max(0,h-2)$ places across slots 1 and 2, at most one in each. If $\ell=\varepsilon=1$ then $n=0$, since we handled all degree-three failures first. Otherwise $\ell\ge1+\varepsilon$, so slots 1 and 2 each admit at least one target and

```math
n+\max(0,h-2)\le(2\ell+1-\varepsilon)+(\ell-1-\varepsilon)=3\ell-2\varepsilon.
```

The private targets therefore fit.

Finally, $h=\ell+1$ forces $\varepsilon=0$, $x=3$, $y=\ell+1$ and $N=2\ell+1$ by equality in the common-neighbor bound. Both opposing violations again have excess one. We have $X\subseteq A$, and $Y$ meets $A$ since $n\ge\ell+1$ leaves at most $\ell$ successors of $v$ outside $A$. Choose $w\in Y\cap A$ and a different $w'\in Y$. In three copies of each opposing class remove each member of $X$ once on the $u$ side and remove $w$ twice and $w'$ once on the $v$ side, one removal per copy. Restore these memberships in the two slots $`X\cup\{w\}`$ and $`\{w,w'\}`$. The first is a subset of $A$ and the second is a subset of the safe set $Y$.

### Terminal cycles

There may be one or two terminal odd cycles as above, and at most one remaining exceptional vertex $v$ of degree at least two. Deleting the cycles and $v$, if present, leaves components of the required types. In fact the following construction works for any number of these terminal cycles.

Use $P=123$ at $v$ if present. Put $I=45$, $J=67$ and keep slot 8 separate. On each cycle choose an anchor receiving $P$, avoiding successors of $v$ whenever possible. On the remaining path of even order at least four, alternate the pairs $I,J$. Give the two endpoints slot 8 and the interior vertices a single label from $P$, to be chosen later with consecutive interior labels distinct. This gives disjoint triples along every cycle arc.

On the remaining digraph apply the two-color extension twice.

1. Use the pair choices $I,J$ as colors. Count vertices with $P$ alone as having a dummy pair, say $I$, for this extension. This can only overcount the actual uses of that pair at successors. Both labels in each chosen pair are safe.
2. Use the choices “slot 8” and “without slot 8” with their prescribed exterior choices. In the second case add any single label in $P$. Every user of that label is among the vertices without slot 8, so it is safe.

Assign the outstanding single labels from $P$ by cycling through $1,2,3$ at all successors of $v$ needing one, taking each path's interior successors together in path order. Adjacent prescribed labels then differ. Fill any gaps on the paths by avoiding the labels of already assigned neighbors, at most two. Other single labels are unrestricted. With no $v$ just fill the paths and assign the other labels arbitrarily.

If $p$ anchors are successors of $v$, then $v$ points to the entirety of each of those $p$ cycles. Besides each such anchor there are two distinct successors using slot 8. Thus at most $d(v)-3p$ successors need a single label from $P$. Since $d(v)\le3k(v)$, balancing uses each label at most $k(v)-p$ times in addition to the anchors. This proves the theorem.

### Sharpness

In the [five-vertex example of Ben-Ameur and Maddaloni](https://arxiv.org/pdf/2610.11997v1#page=19), the arcs are $a\to b$, $b\to c_i$ and $c_i\to a$ for $1\le i\le3$. Give weights $1$ to $a$, $2/3$ to $b$ and $1/3$ to each $c_i$. A safe set containing $a$ contains no other vertex. One containing $b$ has at most one $c_i$. Every safe set therefore weighs at most one while the total weight is $8/3$. Deleting $a$ destroys all cycles. This proves equality by summing the vertex coverage inequalities against those weights.

Here is a second equality example, with **uniform** vertex weights and two disjoint odd directed cycles. The out-neighborhoods in vertex order from 0 to 7 are

```text
137   367   4   257   3   1   0   5
```

The digraph is strongly connected. The directed triangles on `016` and `243` are disjoint, and deleting 1 and 3 leaves an acyclic digraph. The following eight safe sets cover each vertex three times, including the repeated set.

```text
023   025   012   456   147   356   147   367
```

No four vertices form a safe set. After excluding pairs consisting of an outdegree-one vertex and its successor, the remaining four-sets are listed below with a violating vertex in each.

| Violating vertex | Four-sets |
| --- | --- |
| 0 | `0123`, `0127`, `0137`, `0147`, `0237` |
| 1 | `1236`, `1237`, `1267`, `1367`, `1467` |
| 3 | `0235`, `2356`, `2367` |

Weight $1/3$ at every vertex now gives the matching lower bound. [The fractional checker](check_fractional.py) verifies the example directly over all subsets.
