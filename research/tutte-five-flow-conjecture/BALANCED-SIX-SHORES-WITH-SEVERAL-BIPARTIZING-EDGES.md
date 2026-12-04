# Balanced six-shores with several bipartizing edges

Assign signs $`U,W`$ to the vertices of a cubic six-port fragment $`H`$, with equally many vertices of each sign. Cut all $`m`$ internal edges whose ends have the same sign to form a bipartite fragment $`F`$. The six original sockets stay labelled. Each cut edge creates two additional sockets. Write $`u`$ for the number of original sockets at $`U`$ and assume first that both signs own an original socket.

**Extension theorem.** If the socket matroid of $`F`$ is uniform, then at least $`1/6`$ of the flows of every exterior with nonzero boundary extend across $`H`$ with the same exterior currents, independently of $`m`$. The fraction is at least $`1/4`$ when $`u=3`$. Thus a closed network assembled entirely from these fragments has a nowhere-zero five-flow for every pairing of its ports. A failure of uniformity under socket separation forces a cyclic cut inside the original six-shore, with width bounded in terms of $`m`$ below.

## Transfer for any number of edges

The equality of the two vertex counts and the bipartite cubic degree sum imply that $`F`$ has $`R=m+3`$ sockets at each sign. Its socket matroid consequently has rank $`R`$. For a socket with native sign $`\sigma`$ and outward boundary value $`\beta`$, scale all currents by the same $`\lambda\in\mathbb F_5^\times`$ and require $`\lambda\sigma\beta`$ to be one of the odd representatives $`j\in\{3,1,-1\}`$. Put $`z=(3-j)/2`$ and record $`w=z`$ at $`U`$, $`w=2-z`$ at $`W`$. Under uniformity, every word in $`\{0,1,2\}^{2R}`$ of total recorded load $`2R`$ is the sum of two matching bases. Both bases use every doubled coordinate. Divide the singles equally between them. These two layers yield a five-flow with the prescribed socket currents. [The socket representation and two-layer extension](AN-EXACT-SOCKET-MATROID-FOR-CHOOSING-FIVE-FLOW-BANKS.md).

Give the two halves of every cut edge the physical loads $`z=1,2`$. Their native currents are $`1,-1`$, so the edge can be joined. If $`t`$ cut edges lie in $`U`$, their new recorded loads together with those of the other cut edges total $`3t+(m-t)`$. Also $`u=R-2t`$. The required total on the six old sockets is therefore
```math
        2R-3t-(m-t)=3+u.
```
Every scaled word meeting this single load condition extends. Interchanging the signs and negating the scaling keeps all native $`z`$ fixed, complements the recorded loads and sends $`u`$ to $`6-u`$.

For each $`u\le3`$ the table gives the minimum fraction of the mass on these guaranteed words among all nonzero nonnegative real six-port partition responses. This includes every physical exterior. Average by scalar multiplication and permutations within the two sign classes. The [exact verifier](verify_near_bipartite_six_shore.py) constructs the integer partition matrix and supplies a rational dual identity and an equality witness for each row, by the [six-port mass argument](A-POSITIVE-FRACTION-OF-EXTERIOR-FLOWS-EXTENDS-ACROSS-A-NEAR-BIPARTITE-SIX-SHORE.md#the-fraction-of-exterior-flows-that-extends).

| Original ports at the less represented sign | Guaranteed word orbits | All word orbits | Minimum fraction |
| ---: | ---: | ---: | ---: |
| 0 | 2 | 5 | 0 |
| 1 | 6 | 11 | $`1/6`$ |
| 2 | 11 | 19 | $`1/6`$ |
| 3 | 11 | 20 | $`1/4`$ |

The zero in the first row has a physical witness. Use two disjoint exterior tripods. No word whose sums vanish on both triples satisfies the scaled old-load condition with all old signs equal. This can also be seen directly when $`u=0`$. The total $`w=3`$ gives total $`z=9`$, hence $`\sum j=0`$ as integers. Each tripod has an odd sum of three $`j`$ values divisible by five in the interval from $`-3`$ to $`9`$, so both triple sums must be $`5`$. Their total would be $`10`$. Other sign assignments on $`H`$ can extend additional words.

There is also a physical obstruction to dropping the equality of the two vertex counts while keeping the signs fixed. Join the six old ports by three exterior wires, in any pairing. In a realization by the two matching layers, every nonzero residue has a unique odd representative in $`\{\pm1,\pm3\}`$ after the common scaling. The two representatives on each exterior wire must therefore cancel as integers. Summing the native integer divergences would give $`5(|U|-|W|)=0`$. Thus no such paired boundary belongs to the fixed-sign construction for an unbalanced signing.

For the network assertion, reinsert one fragment at a time into the graph of six-valent conservation vertices. Each step retains the stated positive fraction. An Euler tour in each component gives the initial nonzero flow, including in the presence of loops and parallel wires. [The product inequality](A-POSITIVE-FRACTION-OF-EXTERIOR-FLOWS-EXTENDS-ACROSS-A-NEAR-BIPARTITE-SIX-SHORE.md#contraction-of-arbitrarily-many-fragments).

## A cyclic bond forced by failure of uniformity

Assume $`F`$ is connected. Suppose its socket matroid fails uniformity. Choose a binary request $`D`$ of size $`R`$ which is not a basis. On a violating native set $`S`$, write $`a,b`$ for its counts of $`U,W`$ sockets, $`p,q`$ for the numbers of internal cut edges exiting at $`U,W`$, and $`k`$ for its number of requested labels. The [socket cut inequalities](A-POSITIVE-FRACTION-OF-EXTERIOR-FLOWS-EXTENDS-ACROSS-A-NEAR-BIPARTITE-SIX-SHORE.md#ranks-of-partial-matching-requests) give
```math
 3k>a+2b+p+2q,\qquad
 p+2q\le 3\min(R,a+b)-a-2b-3\le 2m+3-b.
```
The subtraction by three uses the integrality of $`(a+2b+p+2q)/3`$. The last bound uses $`3\min(R,a+b)-(a+b)\le 2R`$.

We may choose the violating set with both banks connected. The cut excess is additive on the connected components of a bank, so first take a connected violating component. Its complement violates the complementary request when the colors are interchanged. Indeed, writing $`c=(a+2b+p+2q)/3`$, its capacity in the swapped colors is $`R-a-b+c`$, and its number of requested labels is $`R-a-b+k`$. Take a violating component on that side. Its complement is connected since every other component there touches the first connected bank. This complement violates the original request.

If either bank is a tree, orient its violation with the appropriate colors and write $`y`$ for its number of vertices of the color now called $`W`$. Its capacity equals $`y+1`$ by the degree sum on the internal edges of the tree. It therefore carries at least $`y+2`$ requested socket labels. Since the whole request has size $`m+3`$, we have $`y\le m+1`$. If the tree has $`x`$ vertices of the other color, its $`x+y-1`$ edges give $`x+y-1\le 3y`$. Thus it has at most $`3m+4`$ vertices and diameter at most $`2m+2`$ by alternation along any path.

When all its socket owners are distinct, join two of them if their distance in the tree is at most two. Deleting one socket cannot destroy every such pair. Otherwise one could choose disjoint incident tree edges at the remaining socket owners, giving at least $`y+1`$ distinct $`W`$ vertices. The tree has at least two vertices since it has at least two socket owners. A graph in which deleting one vertex never destroys all edges has two disjoint edges or contains a triangle. Hence there are two disjoint pairs of nearby socket owners or three pairwise nearby socket owners inside this tree. In particular, if all socket owners in $`F`$ are mutually at distance at least three, neither bank is a tree.

If both banks contain cycles, suppose the six original sockets join $`H`$ to a connected opposite shore. Choose from this split the bank containing fewer original sockets, breaking ties arbitrarily. The other bank has at least three sockets, hence still joins the opposite shore. Each bank of the resulting physical partition is connected and cyclic. The cut has width at most $`p+q+m+3\le3m+6`$. If $`H`$ is an inclusion-minimal cyclic six-shore in a cyclically six-edge-connected graph, this new cyclic bond has width at least seven.

## Two cut edges

For $`m=2`$ the old socket profiles are $`1+5`$ and $`3+3`$. Both receive the positive transfer bound. In the $`1+5`$ profile name $`U`$ the sign containing both cut edges. Then precisely one old socket lies at $`U`$, and all $`b`$ sockets at $`W`$ in the violating bank are old. Its smaller old-socket count is at most $`b+1`$. Reinserting the two edges gives a physical width at most $`(7-b)+2+(b+1)=10`$.

In the $`3+3`$ profile one cut edge lies at each sign. If $`b\ge1`$, the width is at most $`(7-b)+2+3\le11`$. If $`b=0`$, both ends of the $`W`$ defect are outside the violating bank, so at most one reinserted edge crosses. The width is then at most $`7+1+3=11`$.

Consequently, in a smallest five-flow counterexample, an inclusion-minimal cyclic six-shore admitting such a balanced signing with exactly two monochromatic edges must contain the cyclic split just proved or the induced tree carrying at least $`y+2`$ sockets. The tree has at most ten vertices and diameter at most six. It contains at most one end of each of the two cut edges, since closing a path between its ends would give a cycle of length at most seven in the original graph. The maximum width is ten for the $`1+5`$ profile and eleven for $`3+3`$. For this conclusion the physical fragment needs two edges to bipartize, since a single deletion is already excluded. Thus $`F`$ is connected. Otherwise flipping a component of $`F`$ incident to a monochromatic crossing edge strictly reduces the number of monochromatic edges, as $`H`$ is connected. The opposite shore has a nonzero exterior response. It is connected and internally bridgeless, and pairing its six sockets gives a smaller bridgeless cubic graph whose flow supplies a conserved exterior word. Uniformity would therefore extend a flow over the whole graph. [One-deletion exclusion](ONE-DELETION-CANNOT-BIPARTIZE-A-CYCLIC-SIX-SHORE.md) and [connectivity of the opposite bank](NO-BIPARTITE-SHORE-AT-A-CYCLIC-SIX-EDGE-CUT.md#minimal-shores-and-boundary-matchings).
