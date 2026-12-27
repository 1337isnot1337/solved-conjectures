# Complete multipartite graphs with full orientation spectrum

For a graph of order $`n\ge 2`$ call its orientation spectrum **full** if every general position number from two through $`n`$ occurs.

**Theorem.** Consider a finite complete multipartite graph with at least two nonempty parts. Let $`X`$ be a largest part, $`Y`$ the remaining vertices, $`r=|X|`$ and $`s=|Y|`$. The spectrum is full exactly when
```math
r\le s+1\qquad\text{or}\qquad G=K_{4,2}.
```

The [interval theorem](INTERVAL.md) shows that the spectrum has no gaps. Its maximum is $`n`$, by orienting all edges forward in a linear order of the parts. If $`r\le s+1`$ the graph has a Hamilton path, which can be oriented as a spanning geodesic. It remains to decide when two occurs for $`r>s+1`$. The proof below works with arbitrary edges in $`Y`$.

This extends Cinna Davis’s [bipartite classification](BIPARTITE-TWO.md) and uses the twin and directed four-cycle ideas in [Chandran et al., Lemma 4.26 and Theorem 4.28](https://arxiv.org/pdf/2604.15909v1#page=24). The new difficulty is that geodesics need not alternate between the two sides. Distances in this note count individual arcs.

## When can the general position number be two?

We prove a restriction using only that $`X`$ is independent and all its vertices are adjacent to every vertex of $`Y`$. Edges inside $`Y`$ can be arbitrary. For $`x\in X`$ let $`P_x\subseteq Y`$ be its out-neighbourhood. Write $`d(x,y)`$ for the directed distance, taking it to be infinite if no directed path exists. Between distinct vertices in $`X`$ every finite distance is at least two, with equality precisely when $`P_x\not\subseteq P_y`$.

If two vertices in $`X`$ have the same profile, they are directed twins. On any geodesic containing both, they must be its two endpoints. A predecessor of the first or successor of the second would give a shortcut. A finite distance between twins is at most four. Indeed a path between them gives a directed cycle through the first by identifying its endpoints. A shortest cycle through the first has length at most four. Otherwise its third vertex, counting the first as vertex one, or its fourth vertex belongs to $`Y`$ as consecutive vertices cannot both be in $`X`$. An arc between that vertex and the first shortens the cycle through the first in either direction. The second twin cannot be on this cycle, since to include both would require length at least six, each direction between them needing at least three steps. Substitute the second twin at the end to get the asserted bound.

Suppose now that $`g(D)=2`$, so every triple is collinear. A twin class has at most two vertices. No distinct profile comparable to a doubled profile can occur. Indeed the comparable third vertex would have to be internal between the twins and the two distances would total at least five. Three pairwise incomparable profiles are also impossible because all their pair distances are two.

If every finite distance within $`X`$ is at most four, a strict chain of three profiles is impossible too. A tight sum of two distances would require two steps of length two, both down the chain, but then the direct distance is already two. The distinct profiles therefore lie in two antichains of size at most two each, by separating the minimal profiles from the rest. In case of a double all other profiles must be incomparable to it and hence must form a chain of size at most two. If there are two doubles, there is no third profile. In all cases $`r\le4`$.

### Longer distances

Take a longest finite distance $`d(u,v)=d\ge5`$ within $`X`$. The profiles of $`u,v`$ are distinct, so $`d(v,u)=2`$. Every other vertex of $`X`$ must lie on some shortest path from $`u`$ to $`v`$. In a collinear triple with these endpoints, extending the long path exceeds the maximum distance, and inserting a vertex on the return path is impossible. Nor can the return path be extended along a geodesic. Since $`P_u\subsetneq P_v`$, a next step from $`u`$ goes to an out-neighbour of $`v`$, and a preceding step into $`v`$ starts at an in-neighbour of $`u`$. Either gives a shortcut. Define the layer of $`x`$ to be $`i=d(u,x)`$, so $`d(x,v)=d-i`$. The endpoint layers contain only the endpoints.

For each interior $`x`$ we have $`d(x,u)=d(v,x)=2`$. Its successor on a shortest path through it belongs to $`Y`$ and cannot be an out-neighbour of $`u`$, by shortestness. Its predecessor in $`Y`$ cannot have an arc to $`v`$. These give the two length-two paths.

Take distinct $`x,x'`$ of one interior layer $`i`$. Collinearity with $`u`$ requires $`u`$ to be the middle vertex, since the two forward distances are equal and the two return distances are equal. Thus a distance between $`x,x'`$ equals $`i+2`$. Similarly one equals $`d-i+2`$ by using $`v`$. They cannot be twins, since one of these values is at least five. For different profiles one direction has distance two. Thus the longer distances agree, $`i=d/2`$, and the profiles are comparable. At most two vertices can occur in this layer. Three would form a strict chain, with constant upward distance $`i+2`$ and downward distance two, so two downward steps shortcut and a sum involving an upward step is too long.

For each occupied layer $`i`$ except the last, choose a successor in $`Y`$ on a shortest path through an $`X`$ vertex in that layer. Its distance from $`u`$ is $`i+1`$, so the choices are distinct. Thus there are at most $`s+1`$ occupied layers.

If there are exactly $`s+1`$, these successors exhaust $`Y`$. Each positive occupied layer $`i`$ has a predecessor in $`Y`$ at distance $`i-1`$, so $`i-2`$ is occupied. Layer one is impossible, hence all occupied layers have even index and all $`Y`$ distances are odd and distinct. For an interior $`x`$ of layer $`i`$, the unique vertices at distances $`i-1,i+1`$ are its predecessor and successor on a geodesic. Every $`Y`$ vertex at lesser distance than $`i-1`$ must receive an arc from $`x`$, and every one at greater distance than $`i+1`$ must send an arc to $`x`$, by shortestness. This forces the profile within the layer. No layer has two vertices in this case. If fewer layers are occupied, at most one layer contributes a second vertex, again giving $`r\le s+1`$.

### Small cases

For $`s=1`$ the vertices of $`X`$ are leaves, hence in general position. For $`s\ge2`$ the only remaining possibility beyond $`r=s+1`$ is $`r=4,s=2`$. Four distinct profiles on two points would contain a strict chain of three. A doubled profile has at most one incomparable profile, so both singleton profiles must occur twice. If there is an arc in $`Y`$, the twins pointing to its tail have distance three via that arc. Together with any vertex of the opposite profile they are in general position, a contradiction. For $`K_{4,2}`$ itself, double both large-side positions of a directed four-cycle. Any three vertices in distinct positions lie on a geodesic around the cycle, and two twins have a shortest return through any vertex of another position. This gives two and finishes the classification.

## Lean proof of the classification

The [Lean proof](INTERVAL.md#lean-verification) uses two short counts. When all finite distances inside $`X`$ are at most four, every collinear triple in $`X`$ contains exactly one comparable pair of profiles, counting equality as comparability. This forces $`r\le4`$. When $`r=4,s=2`$, any arc inside $`Y`$ would force exactly one vertex in each triple of $`X`$ to point to its tail. The four triples would contribute four incidences, but every vertex occurs in three triples. In the long-distance case, a two-step path separating two profiles on the same layer supplies the extra vertex of $`Y`$ needed for the count.

## A check on the upper interval

The following refinement is a written argument. For $`r>s+1`$, the alternating [clone construction](INTERVAL.md#more-vertices-in-the-independent-part) also gives a small refinement. Write $`r=q(s+1)+t`$ with $`0\le t\le s`$. At the balanced starting orientation the two largest classes have total size
$`2q+\mathbf1_{t\ge1}+\mathbf1_{t\ge2}`$. A general position set meets at most two classes. When $`t=2`$ we can improve this by one.

Write the alternating path as $`x_0,y_1,x_1,y_2,\ldots,y_s,x_s`$. Make the first two $`X`$ classes the two of size $`q+1`$. The first class sends arcs only to $`y_1`$, which sends no arc to another vertex of $`Y`$ because all such edges point backward. A shortest path between two copies of $`x_0`$ therefore has length four. One runs via $`y_1`$, any copy of $`x_1`$ and $`y_2`$. A set of size $`2q+2`$ meeting only two positions would have to take both large classes in full, contradicting general position. Thus the starting value is at most $`2q+1`$ in this case.

## Finite checks

Run `python3 -I -B check_multipartite.py` from this directory. The [script](check_multipartite.py) computes directed distances and tests vertex subsets. It checked 2,369 construction steps for all 259 complete multipartite graphs with at least two parts through order twelve and computed full spectra from 71,030 orientations through order six. Its path test uses a prefix of the odd-even arrangement in the interval proof. For the value-two obstruction it also checked 68,640 orientations of an independent part joined to arbitrary graphs on the other side up to permutation of the independent part, with $`r>s+1`$, $`s\le3`$ and $`r+s\le9`$. The refinement at $`t=2`$ is a written argument.
