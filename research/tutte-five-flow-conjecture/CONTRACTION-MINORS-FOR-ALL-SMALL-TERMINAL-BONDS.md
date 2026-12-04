# Contraction minors for all small terminal bonds

Let $`G`$ be a smallest bridgeless cubic graph without a five-flow. Fix a width $`w\ge3`$ and a set $`T`$ of at least two distinct vertices. There is an ordinary contraction minor with the terminals still distinct and at most
```math
              1+w(|T|-1)B_w
```
vertices that retains every bond of width at most $`w`$ separating two terminals, with exactly its original crossing edges. For every set of at most $`w`$ failed physical edges, the minor gives exactly the same partition of $`T`$ into connected components. One such minor works for all failure sets and all terminal demands. A second minor of order depending only on $`w,\beta`$ retains **every** bond of width at most $`w`$ with both shores of order at least $`\beta |V(G)|`$, for $`0<\beta\le1/2`$.

## Listing all bonds between two terminals

For now let $`G`$ be any finite connected undirected multigraph. All edges have unit capacity and retain their individual identities. Let $`K_q`$ bound the number of distinct original cardinalities of nonempty proper shores of width at most $`q`$. For distinct terminals $`s,t`$, put $`\lambda_0`$ equal to their minimum cut width. When $`\lambda_0>w`$ the list is empty. Otherwise a search using contractions produces the complete list.

At a node compute the smallest source shore $`X`$ among minimum $`s,t`$-cuts, for example by residual reachability after a maximum flow. Record its boundary if its width $`\lambda`$ is at most $`w`$. A minimum terminal cut in a connected graph with positive edge capacities is a bond. A component on one side missing that side's terminal could otherwise be moved across to decrease its width. Branch by contracting each single edge of $`\delta X`$ in turn. Stop a branch if the terminals merge or the minimum exceeds $`w`$. Each quotient vertex represents a connected bag, so an emitted cut lifts to a bond of the same width in $`G`$. Conversely, a distinct surviving target bond cannot contain $`\delta X`$, since the target is an inclusion-minimal terminal separator. Some branching edge is therefore internal to one target shore. Contracting it preserves the target and the connectivity of both shores. Duplicates in the output can be removed by their physical edge labels.

Contraction only restricts the available shores. If the minimum stays equal to $`\lambda`$, its new smallest source shore contains the old one, since the old one is the intersection of all old minimum source shores. The chosen edge forbids the old shore, so the containment of original vertex sets is strict. At any minimum value $`q`$ there are at most $`K_q`$ nodes of that value along one branch. The total number of nodes with minimum at most $`w`$ on a branch is at most $`\sum_{q=\lambda_0}^w K_q`$, with branching at most $`w`$. Max-flow and contraction suffice to construct the list without knowing the eligible shore sizes in advance.

There is a smaller bound for the *number* of distinct bonds. The binary deletion-contraction count for [bonds through a physical edge](BOUNDED-BONDS-THROUGH-AN-EDGE-AND-SIMULTANEOUS-DELETION-CORES.md#counting-physical-bonds-through-one-edge) applies with arbitrary terminals and no preliminary edge deletion. Set
```math
    D=w-1+\sum_{q=\lambda_0}^w K_q,\qquad
    B(w,\lambda_0)=\sum_{j=\lambda_0}^w\binom{D}{j}.
```
Choose deterministically one edge of the **largest** minimum source shore boundary. Delete or contract it. Follow each target by deleting its edges and contracting the others. With $`j`$ edges deleted and current minimum $`\lambda>0`$, put $`q=j+\lambda\le w`$ on this branch. Deletion drops $`\lambda`$ by one and keeps the largest minimum shore, since every new minimizer attained the old minimum and the former largest still attains the new one. Contraction never decreases $`q`$. At unchanged $`q`$ it strictly shrinks the lifted largest shore. That original shore has width at most $`q`$, including deleted edges. At each visited $`q`$ there are at most $`K_q-1`$ strict shrinks, and the number of jumps is one less than the number of visited values. There are at most $`w`$ deletions. This gives length at most $`D`$ to the first terminal disconnection. The deleted edges then form precisely the target by its minimality. The decision words are prefix-free. Pad them with contraction symbols to length $`D`$. A bond of width $`j`$ has exactly $`j`$ deletion positions. This proves the bound, including the count $`\binom Dj`$ at each width.

In a smallest five-flow counterexample the [shore-size bound IP1](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md) permits
```math
          K_q=\sum_{i=1}^q \binom{i+4}{4}2^{(4^i+4(-1)^i)/20}.
```
Such a graph is three-edge-connected and cubic, so $`\lambda_0=3`$ for every terminal pair. Take $`B_w=B(w,3)`$. For $`w<3`$ there are no qualifying bonds or terminal disconnections. At the endpoints of one specified physical edge the earlier binary bound saves one deletion position, since every qualifying bond contains that edge.

The contraction-only search has an additional saving in this graph. At value $`q`$ its lifted minimum shores have original width **exactly** $`q`$. The proof of IP1 bounds the number of shore orders at exact width $`q`$ by the single summand with $`i=q`$, since it counts six-flow histograms and projective five-flow supports at that arity. Thus this search has at most $`K_w`$ reporting levels on a branch. Deleted edges in the binary search need not cross a later lifted shore, which is why its bound uses the cumulative $`K_q`$.

## One minor for every terminal failure

Choose any abstract tree on $`T`$. Form $`U`$ from all listed cut edges for its $`|T|-1`$ terminal pairs. Every bond separating two terminals separates the endpoints of some tree edge, so $`U`$ contains all its crossing edges whenever its width is at most $`w`$. Contract every component of $`G-U`$ to one vertex, retaining all parallel edges and discarding loops. Each edge of $`U`$ joins distinct bags because one of the recorded bonds separates its ends. Thus the remaining edge set is exactly $`U`$, of size at most $`w(|T|-1)B_w`$. Removing $`|U|`$ edges from a connected graph gives at most $`1+|U|`$ bags. For the cubic minimum and $`w\ge3`$, the three edges at every terminal form a bond. Indeed removing a vertex cannot disconnect a three-edge-connected cubic graph. Hence distinct terminals stay distinct.

Every recorded shore is a union of bags, and both its sides stay connected. Conversely each bond in the minor lifts to a bond with identical crossing edges, since every bag is connected. These maps are inverse on the terminal-separating bonds of width at most $`w`$. If deleting a set $`F`$ of at most $`w`$ edges disconnects two terminals, some inclusion-minimal subset of $`F`$ separates them. This subset is a bond in $`U`$. In the other direction, any path of $`G-F`$ projects to a walk in the minor avoiding $`F\cap U`$. Thus deleting precisely $`F\cap U`$ in the minor gives the claimed terminal partition. In particular the minor preserves every inclusion-minimal multicut of width at most $`w`$ for every list of terminal pairs.

One optional bit on each bag records whether it contains a cycle. A connected lifted shore contains a cycle exactly when a bag on that side has its bit set or the induced minor shore contains a cycle. This follows by contracting spanning trees in its bags. Equivalently one may keep a single loop in each cyclic bag. This tests the cyclic condition on both sides of all listed bonds, including all bonds through a chosen physical edge, without retaining the interiors.

## All balanced bonds and the distribution of small shores

Write $`n=|V(G)|`$. Summing over unordered terminal pairs in the whole graph counts a bond $`C`$ with smaller shore order $`s_C`$ exactly $`s_C(n-s_C)`$ times. Hence all bonds of width at most $`w`$ satisfy
```math
     \sum_C s_C(n-s_C)\le B_w\binom n2,\qquad
     \sum_C s_C\le B_w(n-1).
```
In particular at most $`B_w/(2\beta(1-\beta))`$ such bonds have both shore orders at least $`\beta n`$. List them by running the two-terminal search over all vertex pairs, deduplicating the results and testing the original shore orders. Contract the components left after removing the union of their boundaries. This gives an ordinary minor on at most
```math
                 1+\frac{w B_w}{2\beta(1-\beta)}
```
vertices. Giving each bag its original order recovers exactly the balanced bonds of width at most $`w`$ from the minor, with the same physical edges and with cyclicity available from the bag bits. If the list is empty one bag suffices.

For any integer $`M\ge1`$, at most $`w B_w(n-1)/M`$ physical edges can belong to a bond of width at most $`w`$ whose smaller shore has at least $`M`$ vertices. Thus if at least $`\alpha n`$ distinct edges are known to lie on cyclic bonds of width at most $`w`$, then for $`0<\eta<1`$ and $`M>w B_w/(\alpha\eta)`$, more than a fraction $`1-\eta`$ of those edges lie on a cyclic bond with smaller shore of order below $`M`$. This conclusion also allows any one edge to lie on many bonds. The interiors of the contraction bags can still have unbounded order.

There is also a packing conclusion. Suppose at least $`\alpha n`$ distinct edges meet the cyclic-bond hypothesis and take $`M>2wB_w/\alpha`$. Choose one witnessing smaller shore of order below $`M`$ for each covered edge for which it is available. This gives at least $`\alpha n/(2w)`$ distinct shores, counting only one shore in a tie for a given bond. A vertex $`x`$ belongs to fewer than $`2B_w`$ of these shores: each separates $`x`$ from at least $`n/2`$ other vertices, while each pair involving $`x`$ occurs in at most $`B_w`$ bonds. The closed neighborhood of each chosen shore has at most $`M+w`$ vertices. Greedily selecting a shore and discarding all shores that meet its closed neighborhood gives at least $`\alpha n/[4wB_w(M+w)]`$ pairwise disjoint, nonadjacent cyclic shores. Their cubic fragments, even with all boundary half-edges individually numbered, have only finitely many isomorphism types at these orders and widths. Some one physical fragment therefore occurs in at least $`c(w,\alpha)n`$ disjoint nonadjacent copies, taking $`M`$ to be the smallest integer above the threshold. This conclusion assumes the stated density of bounded-width cyclic bonds.
