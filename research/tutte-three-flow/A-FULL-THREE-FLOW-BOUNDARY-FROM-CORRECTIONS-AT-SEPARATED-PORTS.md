# Extending every ternary boundary across a signed quintic piece

For distinct contact owners in arbitrary positions, every balanced boundary extends when each internal cyclic cut has width greater than $`13q/2+3f-5`$, where $`q`$ counts contacts and $`f`$ counts monochromatic ordinary edges. The more local correction below gives the sharper threshold $`2q+3f-5`$ under contact separation. [Proof for arbitrary contact placement](#extension-with-arbitrarily-placed-contacts).

Let $`H`$ be a connected loopless quintic fragment with $`q\ge1`$ labelled ports, each at a distinct vertex. Give its vertices signs. Write $`b`$ for their sum, and $`f`$ for the number of monochromatic ordinary edges. Assume different port owners have ordinary distance at least three and both endpoints of every monochromatic ordinary edge lie outside all closed port neighborhoods (the owner and its ordinary neighbors). Suppose every ordinary cut of $`H`$ with a cycle on both sides has width at least $`2q+3f`$.

Then **every** assignment of nonzero ternary currents to the ports with sum zero modulo three extends to a nowhere-zero three-flow on the whole fragment. In particular a bipartite interior needs internal cyclic cut width only $`2q`$ and port separation three, independent of $`q`$. The two color classes may have different sizes. The proof chooses signs for the prescribed boundary and constructs the interior orientation by integral flow. [Earlier bound with separation growing with the port count](CYCLIC-EDGE-CONNECTIVITY-AND-EDGE-BIPARTIZATION-IN-QUINTIC-GRAPHS.md#full-support-at-separated-sockets).

## Choosing where to correct the signs

Prescribe outward port currents $`x_i\in\{-1,1\}`$ and put $`t=\sum_i x_i/3`$. Its parity agrees with the order of $`H`$ because $`5|V(H)|\equiv q\equiv3t\pmod2`$. Either initial phase of the given signing is available. In a fixed phase keep the notation $`b`$ for the signed order and write $`\ell`$ for the number of ports whose owner sign differs from $`x_i`$. One must change $`r=|t-b|/2`$ signs of type $`-\delta`$, with $`\delta=\mathrm{sign}(t-b)`$, to obtain signed order $`t`$. When $`r=0`$ make no changes.

For $`r>0`$ let $`u`$ count the owners of sign $`-\delta`$ with prescription $`x_i=\delta`$. First flip $`\min(r,u)`$ of them. Then use remaining ports with $`x_i=\delta`$ until no further change is necessary or those ports are exhausted. After the first step, any such owner used in the second step already has sign $`\delta`$; flip one of its opposite-sign ordinary neighbors. All used ports now agree with their prescribed signs. Their closed neighborhoods are pairwise disjoint.

There are $`w_\delta=(q+3\delta t)/2`$ ports with prescription $`\delta`$. If $`r>w_\delta`$, the remaining $`r-w_\delta`$ flips can all be made outside every closed port neighborhood. Indeed $`-\delta b>q+2\delta t\ge q/3`$, so $`-\delta`$ is the original majority sign. Let $`f_{\rm maj}`$ be its monochromatic ordinary edge count. Summing signed degrees gives $`2f_{\rm maj}\ge5|b|-q`$. All its endpoints are outside the protected neighborhoods, giving at least $`|b|-q/5`$ distinct majority vertices there. This exceeds $`r-w_\delta=(|b|-q-2\delta t)/2\le(|b|-q/3)/2`$. In particular every port whose final sign disagrees with its prescription retains its original owner sign and all its ordinary neighbors retain the opposite sign.

Let $`f',\ell'`$ denote the resulting counts. Each favorable flip changes an owner of ordinary degree four and removes one mismatch. At an unused owner a flip can increase $`f+\ell`$ by at most five, as also at an ordinary neighbor of degree five. Thus

```math
 f'+\ell'\le f+\ell+5r-2\min(r,u)
        \le f+\max\{\ell+3r,\ |t|+f\}.                              \tag{1}
```

For the second inequality let $`f_+,f_-`$ be the two original monochromatic edge counts. The sum of the original port-owner signs is $`5b-2(f_+-f_-)`$. Subtract this from $`3t`$ to get $`2\delta(2u-\ell)`$. Consequently $`\ell+5r-2u=\delta(t-f_++f_-)\le|t|+f`$. This establishes (1) and the no-flip case already satisfies it.

The mean of $`\ell+3r`$ over the two phases is $`q/2+(3/2)\max(|t|,|b|)`$. The signed degree sum gives $`5|b|\le q+2f`$ and $`|t|\le q/3`$. In the cheaper phase the first entry of the maximum in (1) is at most $`q+3f/5`$, and the second is at most $`q/3+f`$. In particular

```math
                              f'+\ell'\le q+2f .                      \tag{2}
```

## Why every cut permits the prescribed currents

Write $`\sigma_v`$ for the corrected signs. The required ordinary divergence is $`3\sigma_v`$ at unmarked vertices and $`3\sigma_v-x_i`$ at port owners. These demands sum to zero and have the parity of the corresponding ordinary degrees. The integral endpoint-assignment criterion therefore reduces existence of the orientation to bounding the absolute demand of each shore by its ordinary cut width.

For a cyclic cut, use a preliminary current of $`3/5`$ from positive to negative on each bichromatic ordinary edge and zero on monochromatic ordinary edges. The remaining signed demands $`a_v`$ have total zero. Every monochromatic edge contributes $`3/5`$ to their absolute-sum bound at each end; each port contributes $`|3\sigma_v/5-x_i|`$, equal to $`2/5`$ or $`8/5`$. By (2),

```math
       \sum_v |a_v|\le (6f'+2q+6\ell')/5 \le (8q+12f)/5 .
```

The absolute residual sum on either shore is at most half this bound. The preliminary current uses at most $`3d/5`$ across any cut of width $`d`$. Thus a cyclic cut with $`d\ge2q+3f`$ satisfies the required inequality.

On a forest shore take one tree component with $`v`$ vertices and $`k`$ ports. Its ordinary boundary is $`3v+2-k`$. Let $`k_\pm`$ count its prescriptions of each sign and $`n_\pm`$ its site signs. The two demand inequalities on this tree simplify exactly to $`k_\pm\le3n_\pm+1`$. A singleton satisfies both since it has at most one port. In a larger tree each port has a distinct site with the sign of its prescription: take the owner when it agrees, and otherwise any neighbor of that owner in the tree. The sign of such a neighbor was protected, and the closed port neighborhoods are disjoint. Hence $`k_\pm\le n_\pm`$. Sum over components and use the zero total demand if the opposite shore is the forest. This completes the proof for all cuts.

## A forced cut inside a smallest counterexample

Suppose $`H`$ is a proper connected induced region with at least two vertices in a vertex-minimum four-edge-connected counterexample to Tutte's three-flow conjecture, and the physical degrees in $`H`$ including contacts are five. Contract $`H`$ to one vertex and delete the loops created. The smaller graph remains four-edge-connected, since every cut lifts to a cut of the original graph. It has a three-flow by minimality. The outward currents induced on $`H`$ sum to zero modulo three. Whenever the local signing and port assumptions above hold, $`H`$ must consequently contain an internal cyclic cut of width **strictly below** $`2q+3f`$: otherwise the prescribed boundary extends and restores the original flow. This implication imposes no condition on the exterior.

The same conclusion holds for a vertex-minimum counterexample in the class of four-edge-connected quintic loopless multigraphs. Here $`q\ge4`$. Replace $`H`$ by a $`q`$-cycle with each cycle edge doubled and one original port at each new vertex. Each vertex has degree five. A cut splitting the new cycle costs at least four; other cuts lift back to the original graph. Each of the $`q`$ disjoint port neighborhoods in $`H`$ contains the owner and at least one ordinary neighbor, so the replacement is strictly smaller. Its three-flow again supplies the required exterior word.

## A finite minor for corrections near the contacts and the defects

The cut inequalities used in this proof have a single finite directed test even when the width assumption fails. Fix the original signs and let $`T`$ contain the closed port neighborhoods and both endpoints of the $`f`$ monochromatic ordinary edges. Write $`k=|T|\le5q+2f`$. There is a directed network on at most

```math
                       1+5k+10k\,2^k
```

vertices, obtained by contracting connected sets in the ordinary graph and combining parallel arcs. For every port word and every signing that agrees with either original phase off $`T`$, the same network decides **exactly** whether an orientation with those demands exists. This includes all choices of corrections in the extension proof: the remote corrections can use endpoints of original monochromatic edges. Arbitrary additional sign changes inside $`T`$ are permitted. The network need only store integer capacities at most $`4q+3f+15k`$ per direction. Its order and capacities are independent of the size of the fragment.

To construct it, fix one phase $`s`$, sending preliminary current $`3/5`$ from plus to minus on bichromatic ordinary edges as above. Multiply all currents by five. The residual capacity of an edge is two in the direction of its preliminary current and eight in reverse, or five in either direction on a monochromatic edge. Capacities are the additional amount that can be sent while the final signed current stays in $`[-5,5]`$. Given a prescription $`x`$ and signing $`\sigma`$ agreeing with $`s`$ outside $`T`$, form the residual supply by subtracting the divergence of the scaled preliminary current from five times the demanded divergence. Write $`a`$ for this supply. It vanishes outside $`T`$. Reject signings with nonzero total demand. Otherwise, if $`C(A)`$ is the least outgoing residual capacity among vertex sets meeting $`T`$ exactly in $`A`$, feasibility is equivalent to

```math
                        \sum_{v\in A} a_v \le C(A)
                         \qquad (A\subseteq T).
```

Necessity follows by summing the currents. Sufficiency follows from the source-sink cut criterion with the positive and negative residual demands as supplies and sinks. The resulting fractional orientation suffices: at each vertex the desired ordinary outdegree, half its ordinary degree plus half its prescribed ordinary divergence, is an integer. The integral edge-to-endpoint assignment with those outdegrees gives a physical orientation. For a signing agreeing with the opposite phase, negate both the signing and the port word before applying this same table.

For the original phase the sum of absolute residual demands is at most $`6f+8q`$. Changing a site sign changes its scaled demand by thirty. Therefore the sum of all positive residual demands at zero total is at most $`B=3f+4q+15k`$. Capacities can be clipped at $`B`$ without changing any feasibility answer.

For each $`A\subseteq T`$, select one minimizing shore for $`C(A)`$. A shore consisting of the terminals of $`A`$ alone has outgoing capacity at most $`40|A|`$. Taking the complement of the terminals outside $`A`$ instead gives at most $`40(k-|A|)`$. Each selected shore therefore crosses at most $`10k`$ ordinary edges, since every crossing edge costs at least two. Mark all edges crossing a selected shore, and also the at most $`5k`$ ordinary edges incident to $`T`$. Contract each component of the graph of unmarked edges. All terminals are singletons, each selected cut survives, and every cut of the contracted graph lifts. Thus all the minima are preserved. Deleting the marked edges from the connected fragment leaves at most one more component than the number of marked edges. This gives the asserted order bound. Add capacities in each direction between every pair of resulting vertices and then clip at $`B`$: a cut of value below $`B`$ is unchanged, and one of value at least $`B`$ keeps value at least $`B`$.

In a nonflowable minimum graph, the exterior supplies a balanced word on the piece for which every signing in this finite test fails. The theorem about separated ports guarantees that these signings suffice at the stated cyclic width. Below that width a signing that changes further vertices can realize a word missed by the test. A bound on $`q`$ and $`f`$ for a compulsory piece in an arbitrary minimum counterexample would be an additional structural theorem.

The [exact verifier](verify_full_boundary_corrections.py) checks the phase inequalities, reconstructs orientations on every balanced boundary word of a punctured projective plane of order four, and compares the directed cut profiles before and after contraction and clipping. In that example the incidence matrix has squared singular values 25 and 4. The original Laplacian gap of three gives cut width at least $`3v(1-v/42)`$ on a shore of order $`v`$. Both cyclic shores of the punctured graph have at least six sites, the smaller has at most twenty, and deleting one vertex costs at most five cut edges. The resulting width exceeds ten, as the five-contact theorem requires.

## Extension with arbitrarily placed contacts

Keep the distinct port owners, but allow them to be adjacent, to have common neighbors, and to lie on monochromatic edges. For any initial signing with $`f`$ monochromatic ordinary edges, **every balanced word extends** if every internal cyclic cut has width

```math
                            d>\frac{13q}{2}+3f-5.                      \tag{3}
```

There is no restriction on the order of the fragment, the contact distances, or the distribution of the defects. In particular any proper connected induced quintic region with distinct contacts in a globally vertex-minimum counterexample has an internal cyclic cut of width at most the right-hand side of (3). One may minimize $`f`$ over all signings, so it can be taken to be the edge bipartization number of the ordinary graph.

### Matching all contact owners

Write $`n=|V(H)|`$, and first suppose $`n-q\ge2q/3`$. In each phase of the original signing, give every port owner the sign of its prescription. This costs at most four new monochromatic ordinary edges per changed owner. The mean number of owners changed over the two phases is $`q/2`$. The desired signed order on the interior vertices is now $`-2t`$, since the owners sum to $`3t`$. It is attainable: $`2|t|\le2q/3`$, and the interior order is even because $`n\equiv q\pmod2`$.

Let $`I`$ be the original signed interior order, $`P`$ the sum of original owner signs, and $`D`$ the number of positive monochromatic edges minus the number of negative ones. Summing signed degrees gives $`5(I+P)=2D+P`$, hence $`|I|\le(4q+2f)/5`$. Reaching the target requires exactly $`|I+2t|/2`$ flips among interior vertices in this phase. The opposite phase uses $`|-I+2t|/2`$. Each costs at most five additional monochromatic ordinary edges. Thus in the cheaper phase their final total $`f'`$ satisfies

```math
 f'\le f+2q+\tfrac52\max(2|t|,|I|)\le 4q+2f .                      \tag{4}
```

All owners agree with their prescribed signs, so every forest component satisfies the tree inequalities from the first proof, even with adjacent contacts. The preliminary current again uses at most $`3d/5`$ on a cut of width $`d`$, and the absolute residual on the shore is at most $`(3f'+q)/5`$. The demanded ordinary divergence on each shore has the parity of its cut width. A violated cut therefore has absolute demand at least $`d+2`$, which forces

```math
                        d\le(3f'+q)/2-5\le13q/2+3f-5.
```

Such a cut must be cyclic. The same parity argument in the separated-port theorem sharpens its sufficient width to $`d>2q+3f-5`$.

All the interior corrections here also fit into the finite directed network constructed above. From each initial interior sign class reserve $`L=\lfloor11q/15+f/5\rfloor`$ sites, or the whole class if smaller. Each phase needs at most $`\lfloor |t|+|I|/2\rfloor\le L`$ flips. The sites that can differ from the fixed initial phase now lie among these reserves and the owners. For the network take those sites together with the endpoints of original monochromatic edges; thus $`k\le q+2f+2L`$. The same bounded network tests every such correction in both phases, even with arbitrary contact placement.

### When there are few interior vertices

Suppose $`n-q<2q/3`$. Here $`q\ge2`$, since $`H`$ is loopless with minimum ordinary degree four. In this small-order range the whole fragment already has fewer than $`5q/3`$ sites, so all signs can also be retained in the finite test. If there is any cyclic cut at all, its width is at most the total ordinary edge count $`(5n-q)/2<11q/3\le13q/2-5`$. It remains to show that a fragment with no cyclic cut always extends.

In fact every connected loopless graph of minimum degree four with no two vertex-disjoint cycles realizes **every** ternary vertex demand of total zero using nonzero currents. If there are parallel edges, merge the endpoints of a parallel pair. Any prescribed transfer in $`\mathbb F_3`$ is the sum of two nonzero currents, so an orientation on the contraction lifts with the specified demands. Extra parallel edges can be assigned first. The remaining vertices induce a forest because the original parallel pair forms a cycle. A leaf or isolated site of that forest has at least three edges into the merged vertex. Merge that site too and repeat. Reversing these steps realizes the prescribed demands.

For a simple graph the Corrádi–Hajnal theorem gives two disjoint cycles as soon as the order is at least six. Minimum degree four leaves only $`K_5`$ otherwise. It contains a spanning wheel on a four-cycle. Preassign arbitrary nonzero currents to the other edges. At a rim site, the two signed currents on coherently directed cycle edges must switch values if its adjusted demand is zero in order to keep the spoke nonzero. At a nonzero-demand site, equal values are allowed, as is one direction of switch. Switch at all zero-demand sites. If their number is odd there is a nonzero-demand site, so switch there as well, choosing the initial sign to give the allowed direction. An even number of switches closes the rim, and the hub demand follows from the total. This proves the claim and completes (3). [Corrádi–Hajnal theorem, as stated by Verstraëte](https://www.sciencedirect.com/science/article/pii/S0095895602000126).
