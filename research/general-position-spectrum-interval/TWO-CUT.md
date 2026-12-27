# Traceable graphs with a separating pair

**Theorem.** Let $`G`$ be a finite simple graph admitting a Hamilton path. If deleting two distinct vertices $`p,q`$ disconnects the graph, the general position numbers of its orientations are exactly the integers from $`2`$ through $`c(G)`$.

Here $`c(S)`$ denotes the largest order of a transitively orientable induced subgraph of $`G[S]`$, and $`c(G)=c(V(G))`$. The score of an orientation is the maximum size of a set meeting each shortest directed path in at most two vertices. The vertices of the separating pair can occur anywhere on the Hamilton path. They need not be adjacent, and the graph may have triangles.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Conjecture 4.30](https://arxiv.org/pdf/2604.15909v1#page=25). Their [Theorem 4.4 and Lemma 4.9](https://arxiv.org/html/2604.15909v1#S4) give the endpoints. We use the earlier arguments for [two specified path positions](CONSECUTIVE-PAIR.md), [vertices of degree two in #3051](https://github.com/1337isnot1337/solved-conjectures/pull/3051) and [two common exterior neighbours in #3056](https://github.com/1337isnot1337/solved-conjectures/pull/3056), together with the [full interval for a separated segment](HIGH.md).

## The remaining Hamilton order

Suppose a score $`t`$ is missing. By the [maximum and penultimate scores](BRIDGE.md) and the [scores through four](COMPARABILITY.md), $`5\le t\le c(G)-2`$. We can assume there is no [cut vertex](CUT-VERTEX.md) and no [clique component](CLIQUE-COMPONENT.md) after deleting $`p,q`$. The pair cannot occur at [consecutive positions](CONSECUTIVE-PAIR.md) or include [an endpoint](ENDPOINT-CUT.md) of any Hamilton path.

In a Hamilton order $`I,p,M,q,J`$ each of the three nonempty stretches $`I,M,J`$ belongs to a single component after the deletion. If $`M`$ is anticomplete to $`I\cup J`$, the [separated segment theorem](HIGH.md) applies with $`X=M`$. Otherwise $`M`$ meets exactly one of the outer stretches by an edge, since meeting both would make the deletion connected. After reversal and renaming the attachments if necessary, the two components are therefore

```math
A=I\cup M,\qquad B=J.
```

Both are connected, noncomplete, and meet both attachments, the last assertion by the cut-vertex reduction. In particular both contain induced three-vertex paths. We need no condition on $`pq`$.

Write $`w=c(B)`$. Restricting transitive orientations and using the two highest scores gives

```math
t\le c(A)+w.
```

We have $`w\ge4`$. Indeed $`|B|\ge4`$ by the [result for sets of at most three vertices](CLIQUE-COMPONENT.md#three-vertices). Four consecutive vertices of $`B`$ consist of an edge and two further vertices, a [comparability graph](GPPairClique.lean).

Score five can also be handled here without any general theorem beyond four. If the last three vertices form a clique, the final five form a clique plus two vertices. Apply the [comparability suffix theorem](COMPARABILITY.md). Otherwise those three induce a path. Together with the first vertex of $`I`$ they give a terminal set of order four with the middle of the triple adjacent to both ends and nonadjacent to the fourth vertex. Its complement is a nonempty path. The [adding-one-vertex lemma](DEGREE-TWO.md#orientation-lemmas-for-terminal-sets) gives five. Hence $`t\ge6`$.

## Two tools

A set $`H`$ is terminal if its complement admits a spanning path or is empty. Orient the exterior path forward with chords backward and orient its boundary into $`H`$. This preserves its geodesic property and permits score at least $`c(H)`$ by attaining that capacity within $`H`$. If $`t\le c(H)`$ is missing, the selected-sink [argument](BRIDGE.md#using-a-missing-score) forces any prescribed order on the selected edges in $`H`$, still with score above $`t`$. At most two selected vertices lie on the exterior path. The ordinary excluding order for a set containing an induced three-vertex path bounds its selected vertices by one less than its capacity.

**Two sides at one vertex.** If $`H=R\cup B\cup\{q\}`$ is terminal, $`R`$ and $`B`$ are anticomplete and both contain induced three-vertex paths, then $`c(H)`$ occurs. This is the [two-side ordering lemma](DUAL.md). Its order on $`H`$ excludes two vertices against $`c(H)`$, enough to cover the two possible selections on the complementary path.

**Transfer from a fixed orientation of $`A`$.** Let $`F`$ have score $`s`$ on $`A`$. Adjoin $`q`$ as a source to $`F`$ to define reachability. Suppose $`s+2\le t\le s+w`$. Either of the following suffices to attain $`t`$.

* At most $`s-3`$ vertices of $`A`$ are unreachable.
* We have $`s=t-w`$, and at most $`s-2`$ vertices of $`A`$ are unreachable.

For the first case use the [transfer lemma](CONSECUTIVE-PAIR.md#a-transfer-from-one-side) with the roles there of $`L,p,q,W`$ played by the reverse of $`B`$, then $`q,p,A`$. The path from the far end of $`B`$ to $`q`$ exists, $`A`$ misses $`B`$, and $`p`$ meets $`B`$. No Hamilton path in $`A`$ is needed. The numerical inequality of the transfer is strict, since every selection avoiding all reachable vertices has size at most $`s-3`$.

In the second case, if some maximum selection on $`A`$ extends by an adjoined sink $`p`$, the transfer indicator is one and the inequality is again strict, since $`(s-2)+2<s+1`$. Otherwise make $`q`$ a source and $`p`$ a sink, keeping $`F`$ and attaining $`w`$ within $`B`$. The two maximum selections on $`A,B`$ give $`s+w=t`$ together. If $`t`$ were missing, impose the ordinary excluding order on $`B`$, extended to $`B+p`$, using selected-sink moves in $`B+p`$. These preserve $`F`$, the source $`q`$ and all arcs from $`A`$ into $`p`$. The vertex $`p`$ can now send arcs into $`B`$, but no path leaving $`A`$ can return, and a path from $`A`$ to $`p`$ stays in $`A`$ until the last step. Thus every selection uses at most $`s`$ vertices of $`A+p`$, by the failure of extension by the sink. Allowing $`q`$ and at most $`w-1`$ vertices of $`B`$ gives at most $`s+w=t`$, impossible.

We will also use transfer when all of $`A`$ is reachable and $`s=2`$. Only the empty selection avoids the reachable vertices. Equality in the transfer hypothesis requires the sink-extension indicator to be zero. In that event any singleton of $`A`$ supplies the replacement selection of size one, since either attachment can be added separately to give a pair.

## Growing a suffix

Let $`Y`$ grow through suffixes of $`M`$, starting empty. Set

```math
R=I\cup Y,\qquad H=R\cup\{q\}\cup B.
```

The complement is the path consisting of $`p`$ followed by the unused prefix of $`M`$. Thus $`H`$ is terminal. The capacity $`c(H)`$ starts at most $`c(I)+w+1`$, grows by zero or one at each step, and ends at $`c(G-p)\ge c(G)-1`$.

If $`I`$ is noncomplete, the two anticomplete noncomplete ends $`I,B`$ give every score through $`c(I)+w`$ by the [separated ends lemma](LONG-ENDS.md). For any higher missing score the capacity reaches $`t`$. But then $`R`$ contains the induced three-vertex path from $`I`$, so the two-side result gives $`t`$.

We may therefore suppose that $`I`$ is a clique of size $`k\ge1`$.

## The clique at the start

First suppose $`t\le k+w`$. Choose $`r=\max(1,t-w)`$, so $`1\le r\le k`$ and $`r\le t-4`$. If $`k\ge2`$ increase $`r`$ to at least two, still respecting both upper bounds since $`t\ge6`$.

Read $`M`$ backward starting at the neighbour of $`q`$. Orient it as a geodesic, and orient all crossing edges from $`M`$ to $`I`$. Choose the endpoint in $`I`$ of some crossing edge. Orient $`I`$ with score $`r`$ so that every vertex can be reached from that endpoint. For $`k=1`$ this is immediate. For $`k\ge2`$ the explicit construction checked below orders the clique starting at that vertex, uses its first $`k-r+2`$ vertices as a geodesic with backward chords and directs its boundary into the remaining $`r-2`$ vertices in transitive order. The first part contributes at most two. The last $`r`$ vertices are in general position since the two of them in the first part see every vertex of the second part directly, with no return.

An alternative used in Lean for $`r\ge3`$ takes an orientation of score $`r-1`$ on the other vertices and makes the entry vertex a source over them. This adds exactly one to the score, since the source can always be selected and cannot occur internally on any path.

Every vertex of $`A`$ is reachable from the adjoined source $`q`$. The score $`s`$ on $`A`$ satisfies $`r\le s\le r+2`$, since paths cannot leave $`I`$ and return and at most two vertices of $`M`$ can be selected. Also $`s\ge2`$ since $`A`$ has at least two vertices. Now $`s+2\le t\le s+w`$, so transfer gives $`t`$.

**The next score.** Suppose $`t=k+w+1`$. Use the same geodesic on $`M`$ and the same direction into $`I`$. Let $`z`$ be its first vertex and $`f(x)`$ the minimum length of a path from $`z`$ first entering $`I`$ at $`x`$, with infinity allowed. Order $`I`$ transitively by nonincreasing $`f`$. The set $`I+z`$ is in general position. A path from $`z`$ to $`x`$ entering $`I`$ at a different vertex $`u`$ has length at least $`f(u)+1>f(x)`$ since $`u`$ precedes $`x`$, so it cannot be shortest. Thus $`k+1\le s\le k+2`$, and at most $`k-1`$ vertices of $`A`$ are unreachable because all of $`M`$ and a crossing neighbour in $`I`$ are reachable.

This gives $`s+2\le t\le s+w`$. If $`s=k+2`$ there are at most $`s-3`$ unreachable vertices. Otherwise $`s=t-w`$ and there are at most $`s-2`$. Transfer gives $`t`$ either way.

## The higher scores

It remains to handle $`t\ge k+w+2`$. In the suffix construction choose $`Y`$ with $`c(H)=t`$. Since $`c(H)`$ starts at most $`k+w+1`$, the suffix $`Y`$ is nonempty. Put $`j=|Y|`$ and let $`Z`$ be the remaining prefix of $`M`$.

By the two-side result $`R=I\cup Y`$ contains no induced three-vertex path. Thus it is a disjoint union of cliques, since a shortest path between nonadjacent vertices in a connected component would start with such a triple. In particular $`Y`$ lies in a single clique. By anticompleteness to $`B`$ and deletion of $`q`$,

```math
k+j+w\le t\le k+j+w+1.
```

Put $`\epsilon=t-(k+j+w)`$ and $`a=t-w=k+j+\epsilon`$. Thus $`a\ge k+2`$. We will construct an orientation of $`A`$ with

```math
a\le s\le a+2,\qquad
\text{at most } k\text{ vertices unreachable from }q.
```

This suffices since $`w\ge4`$ gives $`s+2\le t\le s+w`$. For $`s>a`$ the number unreachable is at most $`s-3`$. For $`s=a=t-w`$ it is at most $`s-2`$.

**If $`\epsilon=0`$**, orient each clique of $`R`$ transitively, beginning the clique containing $`Y`$ at the final vertex of $`M`$ adjacent to $`q`$. Direct the boundary in $`A`$ from $`R`$ into $`Z`$. Read $`Z`$ backward starting next to $`Y`$, orienting it as a geodesic. All of $`Y`$ and then all of $`Z`$ are reachable from $`q`$. The set $`R`$ is in general position because it is transitive with no return. At most two vertices of $`Z`$ may be selected, giving the required estimates.

**If $`\epsilon=1`$**, the graph on $`R+q`$ must also be a disjoint union of cliques. Otherwise force ordinary excluding orders on $`R+q`$ and $`B`$ in the terminal set $`H`$, starting from capacity $`t`$. The final selection has size at most

```math
2+(k+j)+(w-1)=t,
```

contrary to a missing score. Thus $`q`$ sees all of $`Y`$, since it sees its final vertex.

Since $`t\le c(A)+w\le k+|M|+w`$, we have $`j+1\le |M|`$. Take the last vertex $`v`$ of $`Z`$. Orient $`R+v`$ transitively by making $`v`$ a sink and ordering each clique of $`R`$ with the neighbours of $`v`$ first. This works since no non-neighbour can point to a neighbour of $`v`$ in a clique. Orient all edges from $`R+v`$ into $`Z-v`$ and orient that remaining path backward as a geodesic. The source $`q`$ reaches all of $`Y`$, then $`v`$ and the entire remaining path. The set $`R+v`$ is in general position and has size $`k+j+1=a`$. At most two further vertices can be selected, also if the remaining path is empty or a singleton. This proves both estimates, and transfer excludes the last possible missing score.

The proof covers both directions of the Hamilton order and all adjacencies between either attachment and both components. It uses no enumeration.

## Why a separate argument is necessary

One cannot always put a whole component between the attachments. Take a star with centre $`c`$ and three leaves $`x_1,x_2,x_3`$, and a disjoint complete bipartite graph with parts $`L=\{l_1,l_2,l_3\}`$ and $`S=\{s_1,s_2,s_3\}`$. Add $`p,q`$ joined to each other and to all three leaves. Join $`p`$ also to $`l_1,l_3`$ and $`q`$ to $`l_2,l_3`$. A Hamilton order is

```math
x_1,c,x_2,p,x_3,q,l_2,s_1,l_1,s_2,l_3,s_3.
```

The only separating pair is $`p,q`$. The star together with $`p,q`$ contains a spanning $`K_{3,3}`$ on its six vertices, so it stays connected upon any two deletions, as does the other $`K_{3,3}`$. Unless both attachments are deleted, at least one edge joining these pieces survives. Each attachment has two neighbours in $`L`$, and their union has size three.

A traversal from $`p`$ to $`q`$ through an entire component is impossible. The star has no spanning path, while the bipartite component would require both ends of such a path to lie in $`L`$. Hence there is no separated middle placement and neither attachment can be an endpoint of a Hamilton path. Consecutive attachments would require a spanning path in the star. The induced cycle $`p,l_1,s_1,l_2,q,p`$ also rules out a transitive orientation of the whole graph.

## Lean verification

[GPTwoCut.lean](GPTwoCut.lean) proves `two_cut_spectrum` and `two_cut_interval`. The [verification script](verify_interval.sh) also checks the spectrum with the definition of disconnection expanded into a partition with no crossing edge.

The [path reduction](GPScatteredPlacement.lean), [geometry](GPScatteredGeometry.lean) and [initial bounds](GPScatteredStart.lean) supply the hypotheses for [transfer](GPScatteredTransfer.lean) and [suffix growth](GPScatteredGrowth.lean). [GPEndSegments.lean](GPEndSegments.lean) treats noncomplete ends. The [lower](GPScatteredLow.lean), [next](GPScatteredNext.lean) and [higher](GPScatteredHigh.lean) constructions use reachability from the second attachment. Clear1nsight used OpenAI Codex for the proof, formalization and finite checks.

## Finite checks

Run the [standalone check](check_two_cut.py) with Python 3.10 or newer.

~~~sh
python3 -I -B check_two_cut.py
~~~

With $`2\le |A|\le6`$, the script varies the clique size, the chords in $`M`$ and the nonempty set of edges between $`I`$ and $`M`$. It computes shortest directed distances and tests all subsets for general position on 5,699 graphs with a fixed decomposition. It checks 7,424 lower constructions, 5,699 next-score constructions and 1,612 and 5,108 higher constructions for $`\epsilon=0`$ and $`\epsilon=1`$, respectively. Reachability uses only the required edges out of $`q`$. For the next-score orientation the tested upper bound is $`k+2`$. The separate obstruction check finds the unique separating pair and examines all 1,152 Hamilton orders, counting reversals separately. These checks concern the local orientation estimates and the placement obstruction, and do not enumerate the full spectra.
