# Bounded bonds through an edge and simultaneous deletion cores

Let $`G`$ be a smallest bridgeless cubic counterexample to Tutte's five-flow conjecture, with $`n`$ vertices. Fix an integer $`m\ge2`$ and $`0<\varepsilon\le1/2`$. There is a constant $`D(m,\varepsilon)`$ independent of $`n`$ such that every edge has at most $`D(m,\varepsilon)`$ other edges to avoid. Every set of at most $`m`$ edges avoiding all these pairs is a matching. Deleting any nonempty such set and suppressing the resulting degree-two vertices gives a connected bridgeless cubic graph with circular flow number in $`[5-\varepsilon,5]`$.

In particular a matching of size at least $`3n/(2(D(m,\varepsilon)+1))`$ has this property for *all* its nonempty subsets of size at most $`m`$. For fixed $`m,\varepsilon`$ at most $`O_{m,\varepsilon}(n^{m-1})`$ of all $`m`$-edge sets contain an excluded pair. The argument uses the [isoperimetric profile bound IP1](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md) and does not require an expansion estimate. The constants below also give quantitative bounds as the allowed number of deletions grows.

## Counting physical bonds through one edge

For a finite connected graph $`G`$, let $`L`$ bound the number of distinct cardinalities of nonempty proper vertex sets with at most $`w`$ boundary edges, where $`w\ge1`$. For any fixed nonloop edge $`e=uv`$ there are at most
```math
     B(w,L)=\sum_{i=0}^{w-1}\binom{w(L+2)}{i}
```
bonds of width at most $`w`$ containing $`e`$. Here a bond is a cut with both shores connected. In particular each counted bond is an inclusion-minimal $`u`$–$`v`$ edge separator.

To count the bonds, initially delete $`e`$ and keep $`u,v`$ as terminals. At a search node let $`j`$ count all original edges deleted, including $`e`$. Other original edges may have been contracted. Prune if the terminals merge. In the current multigraph let $`\lambda`$ be the minimum size of a terminal cut. Prune if $`\lambda+j>w`$, and stop if $`\lambda=0`$. For positive $`\lambda`$ let $`X`$ be the unique largest source shore of a minimum cut. It exists because minimum source shores are closed under union, by cut submodularity. Measure the size of $`X`$ in *original* vertices, lifting through every contraction. Its original boundary has at most $`\lambda+j`$ edges.

Choose deterministically one edge of $`\delta X`$, retaining individual edge labels for parallel edges. Branch on deleting or contracting it. A target bond survives by deleting its edges and contracting edges outside it. Along that branch each contracted component is inside one of its shores. Its surviving cut has size at most $`w-j`$ and keeps the terminals distinct. At a successful terminal leaf the deleted set separates $`u,v`$ already in the original graph, as a partition after contraction lifts to a partition before contraction. Since all deleted edges belong to the target, minimality makes the deleted set exactly that bond. In particular different targets choose different leaves.

On deletion $`\lambda`$ drops by exactly one, and $`X`$ remains the largest minimum shore. Indeed the old $`X`$ still attains the new minimum. Every new minimizer had to cross the deleted edge and was already an old minimum shore. On contraction $`\lambda`$ cannot decrease. If it stays unchanged, every new minimizer was an old one, hence is contained in $`X`$. The endpoints identified were on opposite sides of $`X`$, so the lifted largest minimum shore shrinks strictly. Thus $`\lambda+j`$ never decreases. At any one value of $`\lambda+j\le w`$ there are at most $`L-1`$ strict equal-value contractions with positive minimum, because the successive original shore sizes strictly decrease and deletions leave the shore unchanged. There are at most $`w`$ increases and at most $`w-1`$ deletions after the first. Consequently the length of every successful binary decision word is at most $`w(L+2)`$. The successful words are prefix-free. Pad with contraction symbols to this common length. At most $`w-1`$ positions can be deletions, which proves the count.

In a smallest five-flow counterexample [IP1](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md) supplies the explicit choice
```math
 L(w)=\sum_{i=1}^{w}\binom{i+4}{4}\,2^{(4^i+4(-1)^i)/20}.
```
For each edge declare a conflict with any other edge on a common bond of size at most $`w`$, or with any edge sharing an endpoint. In a cubic graph each edge has at most
```math
                    D_w=4+(w-1)B(w,L(w))
```
conflicts. Greedily choosing isolated pairs of endpoints by taking one edge and discarding all its conflicts gives a matching of size at least $`|E(G)|/(D_w+1)`$ with no conflict among its edges.

One can locate an entire minimum-cut layer at once. The union of edges of all current minimum terminal cuts lies on at most $`\lambda L`$ edges if $`\lambda+j\le w`$. Fix $`\lambda`$ edge-disjoint terminal paths. Every minimum cut uses exactly one edge of each path. On a fixed path order the possible crossing edges from source to sink. Take the successive unions of witnessing source shores in that order. Each union remains a minimum shore and its crossing position on the path advances strictly. The lifted original sizes belong to the same set of at most $`L`$ cardinalities. Summing over paths gives the assertion.

## Restoring a bounded set of deleted edges

Use
```math
                w=5\left(\left\lceil (m-1)/\varepsilon\right\rceil-1\right)+1.
```
This is at least $`m+1`$. Let $`R`$ be any nonempty conflict-free set with $`|R|\le m`$ and put $`H=G-R`$. If $`H`$ were disconnected, a cut contained in $`R`$ would contain an original bond. If $`H`$ had a bridge $`h`$, a cut contained in $`R\cup\{h\}`$ would contain an original bond. In both cases the bond has at most $`m+1`$ edges and at least three, since a smallest counterexample is three-edge-connected. It would contain at least two edges of $`R`$. Their conflict proves that $`H`$ is connected and bridgeless.

Suppose $`H`$ has a circular $`r`$-flow for $`r<5-\varepsilon`$. Keep its orientation, choose arbitrary unit directions for the edges of $`R`$, and prescribe compensating demands on $`H`$. If an integer circulation with old edge values in $`[1,4]`$ met these demands, the restored edges would give a five-flow on $`G`$. By the [integral bond criterion](FREE-WIRE-DIRECTIONS-AT-TIGHT-CIRCULAR-CUTS.md#a-compatible-family-of-bond-splits-suffices), some directed bond shore $`S`$ of $`H`$ violates the demand inequality. This criterion first takes a violating connected component of a failed shore and then fills all but one complementary component. Let $`a,b`$ count ordinary edges leaving and entering $`S`$, and $`t`$ the number of restored edges crossing it. Since its absolute net demand is at most $`t`$ while the integer capacity $`F=4a-b`$ is strictly too small, the circular reference gives
```math
         \varepsilon a < (5-r)a\le F\le t-1,\qquad 1\le F,\quad 2\le t\le m.
```
Indeed $`b\le(r-1)a`$ by conservation, and both directions occur on every nontrivial cut. It follows that $`a\le\lceil F/\varepsilon\rceil-1`$. This same partition is a bond of $`G`$ because adding back wires keeps its two shores connected. Its total number of edges is
```math
       a+b+t=5a+t-F
          \le 5\big(\lceil F/\varepsilon\rceil-1\big)+m-F
          \le w.
```
The last expression is maximized at $`F=m-1`$ since $`1/\varepsilon\ge2`$. The bond contains $`t\ge2`$ edges of $`R`$, contradicting the choice of $`R`$. Therefore $`H`$ has circular flow number at least $`5-\varepsilon`$.

The connected graph $`H`$ has degree two at the endpoints of $`R`$ and degree three elsewhere. It cannot consist entirely of a cycle, since a cycle has circular flow number two. Thus maximal paths of degree-two vertices can all be suppressed, including paths that pass through several marks. Their currents continue unchanged in either direction, so the circular flow number is preserved. The resulting multigraph is connected, bridgeless, cubic and of strictly smaller order than $`G`$. Minimality gives the other bound five.

Taking $`D(m,\varepsilon)=D_w`$ proves the opening assertions. More explicitly the number of excluded $`m`$-edge sets is at most
```math
            \frac{|E(G)|D_w}{2}\binom{|E(G)|-2}{m-2}
```
by counting a contained conflict. For two deletions and $`\varepsilon=1/3`$, $`w=11`$. Thus the earlier [eleven-edge obstruction](NINE-HALVES-AFTER-TWO-INDEPENDENT-EDGE-DELETIONS.md#what-forces-the-next-possible-width) gives every edge only boundedly many possible partners below $`14/3`$ even when there are arbitrarily many such bonds in the graph.

## Dependence on the order

The displayed bounds give $`\log L(w)=O(4^w)`$ and $`\log(D_w+1)=O(w4^w)`$. For large $`n`$ take
```math
       w_*=\left\lfloor
       \frac{\log\log n-2\log\log\log n}{\log 4}\right\rfloor .
```
Then $`D_{w_*}=n^{o(1)}`$. For $`2\le m=o(\log\log n)`$ take $`\varepsilon=5(m-1)/w_*`$, which is eventually at most one half. The width required in the preceding argument is at most $`w_*`$, since $`5(\lceil w_*/5\rceil-1)+1\le w_*`$ for integer $`w_*`$. One matching of size $`n^{1-o(1)}`$ consequently has every nonempty deletion of up to $`m`$ members in the interval
```math
 \left[5-(5\log 4+o(1))\frac{m-1}{\log\log n},\,5\right].
```
For fixed $`m`$ only $`n^{m-1+o(1)}`$ of the $`m`$-edge sets need be excluded at this shrinking gap. These are conditional size estimates for a minimum counterexample. They permit the smaller cores to have circular flow number exactly five and do not give an upper bound on its order.
