# Orientations determined by an optimal proper colouring can miss every third hue

**Partial result for Erdős 761.** For each $s\ge3$ and girth target $g$ there is a uniquely $s$-colourable graph $G$ with an orientation of dichromatic number $s$, yet **every orientation whose directions depend only on the two optimal vertex colours has dichromatic number at most two**. Unique means up to permuting the hue names. The bound two is attained for every nontransitive tournament rule on the $s$ labels.

Even if every vertex is given one of $k$ additional states, chosen after inspecting the entire graph, any rule on the two (proper colour, state) labels uses at most $k+1$ acyclic hues. If such a rule is allowed to disagree with a proposed orientation on a graph of ordinary chromatic number at most $r$, the orientation needs at most $kr+1$ acyclic hues for $r\ge1$. In particular modifying a palette-only orientation into one of dichromatic number $s$ requires a reversal set of chromatic number at least $s-1$. These statements concern the complexity of the orientation rule on a positive instance of the conjecture.

## A labelled graph on which every label tournament is acyclic

Take any $s$-chromatic finite graph $F$ with proper labels $h:V(F)\to[s]$. List all tournaments on $[s]$ as $T_1,\ldots,T_m$. Give each role $u\in V(F)$ a copy of a finite integer box with $m$ coordinates. Join $(u,x)$ to $(v,y)$ only when $uv\in E(F)$ and, in each coordinate $j$, the comparison of $x_j,y_j$ agrees strictly with the direction of $h(u)h(v)$ in $T_j$. This condition is symmetric in the two vertices. The rule $T_j$ gives an acyclic orientation of the resulting graph $H$, since its $`j`$th coordinate strictly increases on every arc.

Take the box large enough that every colouring of its points with $(s-1)^{|V(F)|}$ colours contains a monochromatic subbox with two positions in each coordinate. Such finite side lengths follow by induction. After choosing the grid for the first $m-1$ coordinates, take more last-coordinate slices than possible colour patterns on that grid. Two slices are identical and the induction applies inside them; the one-coordinate case is pigeonhole.

Suppose $H$ were properly $(s-1)$-coloured. Colour each box point by the tuple of colours on all its roles and use a monochromatic subbox. For each $uv\in E(F)$ choose opposite corners assigning the required smaller and larger coordinates to $u,v$ according to each tournament. These vertices are adjacent, so the common tuple of colours on the box separates $u$ and $v$. This properly $(s-1)$-colours $F$, a contradiction. Thus $\chi(H)=s$, and the projection $H\to F$ is a homomorphism.

## Making the optimal colouring unique

Write $H_i$ for the vertices of proper label $i$. Add independent vertices $z_1,\ldots,z_s$ to form $B$, adjoining $z_i$ to every vertex of $H$ outside $H_i$. In any proper $s$-colouring all hues occur on $H$. The hue of $z_i$ must appear only inside $H_i$ there. These $s$ confined hues are necessarily distinct, so they fix the entire colouring of $H$ and then the colours of the added vertices. Conversely the indicated colouring works. Thus $B$ is uniquely $s$-colourable.

For every palette-only rule $B$ splits into the acyclic bulk $H$ and the independent set of new vertices. This description pulls back along any graph homomorphism $G\to B$ for the pulled-back proper labels. With $k$ extra states, take one bulk class for each state. On that state the rule reduces to a tournament on the original proper labels, extending arbitrarily on missing pairs. If there are disagreements on an $r$-colourable edge set, refine each bulk class by a proper $r$-colouring of those edges. The added-vertex fibres still form one independent class. This proves the bounds provided the optimal colouring upstairs is unique and a full-strength orientation exists there.

## A high-girth lift with both properties

The next construction applies to **any** fixed uniquely $s$-colourable base $B$ with $b$ vertices. Sparse lifts preserving unique proper colourings are classical. Here we require a simultaneous orientation whose dichromatic number is $s$. [Nešetřil and Zhu, *On sparse graphs with given colorings and homomorphisms*](https://doi.org/10.1016/j.jctb.2003.06.001)

Replace each base vertex by $N$ independent clones. For every base edge include each pair across its two fibres independently with probability $p=N^{-1+\gamma}$ and give it a fair independent direction, where $0<\gamma<1/(2g)$ and $g\ge3$. Write $d=pN$. Fix $0<\lambda<1/(100ebs)$. With probability tending to one all the following properties hold.

- Each clone has at least $d/2$ neighbours in every adjacent fibre. A binomial tail is exponentially small in $d$, and there are $O_B(N)$ tests.
- Every pair of subsets in two adjacent fibres of size at least $\lambda N$ has more than $bN$ arcs in **each** direction between them. The expectation per direction is at least $\lambda^2dN/2$; its lower tail beats the $O_B(4^N)$ choices.
- No set of size $1\le u\le bs\lambda N$ spans at least $ud/6$ edges. For each $u$, choose its vertices and the required edges. When the edge count is possible the union bound is at most
```math
\left[\frac{ebN}{u}\left(\frac{3eu}{N}\right)^{d/6}\right]^u .
```
  Rounding the required edge count upwards only improves this estimate because $3eu/N<1$. The bracket is uniformly $o(1)$ and the resulting geometric sum tends to zero.
- Cycles of length below $g$ are vertex-disjoint. The union of two intersecting distinct short cycles has $v$ vertices and $e\ge v+1$ edges with $e<2g$. Every one of the finitely many types has expected count $O_B(N^v p^e)=o(1)$.

Delete one edge from each short cycle. These edges form a matching, so the minimum degree into each prescribed adjacent fibre remains at least $d/3$ for large $N$ and the bidirectional subset property still supplies arcs both ways. Projection to $B$ still gives a proper $s$-colouring.

In any proper $s$-colouring of the lift call a hue heavy in a fibre if it occurs at least $\lambda N$ times. Every fibre has one, and adjacent fibres have no common heavy hue. Arbitrarily choosing one per fibre gives a proper $s$-colouring of $B$. No fibre can have two choices, since then two proper base colourings would differ at exactly one vertex, impossible under uniqueness and surjectivity. The heavy hues therefore agree with the base colouring up to a permutation. The set of wrongly coloured clones has size at most $bs\lambda N$.

Every base vertex has a neighbour of each other proper hue, since changing just that vertex to a missing hue would contradict uniqueness. A wrong clone of hue $a$ consequently sees at least $d/3$ neighbours in a fibre whose heavy hue is $a$. All those neighbours must be wrong. A nonempty error set would have minimum internal degree at least $d/3$, contrary to the small-set edge bound. This proves uniqueness upstairs.

For a putative $(s-1)$-dicolouring choose a most frequent hue at each fibre. Adjacent fibres cannot choose the same hue. Otherwise their two monochromatic sets have size at least $N/(s-1)$ each. In a topological order of their common hue, stop when one fibre first supplies $\lceil\lambda N\rceil$ elements. The other still has at least $\lceil\lambda N\rceil$ later elements. An arc from the later set to the earlier set gives a contradiction. The chosen hues would thus properly $(s-1)$-colour $B$. This proves that the displayed orientation requires $s$ acyclic hues.

Finally, for any cyclic tournament rule on the optimal labels choose a directed cycle of labels in that tournament. From any vertex of its first label follow neighbours with the next prescribed labels indefinitely. Unique colourability supplies a neighbour at every step. Finiteness gives a directed cycle, proving that the upper bound two is exact. The transitive rules give acyclic orientations.

This blocks a transfer from the [layered construction](layered-spokes.md) based just on optimizing one direction per pair of greedy colours, even when a full-strength orientation exists. Independent choices at individual vertices or edges can carry information absent from every optimal proper colouring.
