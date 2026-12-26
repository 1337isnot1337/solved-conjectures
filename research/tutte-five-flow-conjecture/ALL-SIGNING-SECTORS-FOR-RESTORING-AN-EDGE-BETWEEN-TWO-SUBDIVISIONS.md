# All signing sectors for restoring an edge between two subdivisions

Let $`K`$ be a connected loopless cubic graph. For distinct ordered edges $`f,g`$, subdivide them at $`x,y`$ and insert $`xy`$, obtaining $`G(f,g)`$. Use the odd representatives $`-3,-1,1,3`$ for the nonzero residues modulo five. A full flow on the augmented graph can always be scaled so its outward current on $`xy`$ at $`x`$ is $`+3`$. In that normalization the integer divergences at $`x,y`$ are necessarily $`+5,-5`$. At every old site the divergence is $`5\chi_v`$ for a sign $`\chi_v\in\{+1,-1\}`$. The old signing is therefore a bisection.

For each such bisection write $`N_\chi(f,g)`$ for the number of normalized augmented flows with those old signs, and put
```math
 p(S)=\frac{3|\delta_K(S)|-5\chi(S)}{2},\qquad
 F_{G(f,g)}(5)=4\sum_\chi N_\chi(f,g).
```
Here $`p`$ is an integer-valued submodular function on old vertex sets, with $`p(\varnothing)=p(V)=0`$. Its minimum classifies all possible contributions.

* **Minimum zero.** This is an ordinary flow signing of $`K`$. Every endpoint of $`g`$ must reach every endpoint of $`f`$ in its native directed copy network. This condition is sufficient and independent of the allocation used to test it.
* **Minimum minus one.** Let $`I`$ be the intersection of the minimizing shores, and $`R`$ the complement of their union. The entire positive support of $`N_\chi`$ is $`E(K[R])\times E(K[I])`$. Both banks are connected and contain edges. The count matrix on this rectangle has rank one over the rationals.
* **Minimum at most minus two.** No ordered pair contributes.

Thus even a graph with a full flow can have signings unavailable to its ordinary flows that restore whole sets of ordered edge pairs. There is also a directed four-path test for obtaining such a repair by a single exchange of two old signs.

## Exact inequalities for all old signings

Give every ordinary edge three copies, each assigned to one endpoint. If the outward current from $`u`$ to $`v`$ is $`t`$, send $`(3+t)/2`$ copies toward $`v`$ and the others toward $`u`$. A positive site must own two copies, a negative one seven. The slack of the owner capacities on a shore above the number of copies internal to it is exactly $`p(S)`$. With the total capacity equal to the total supply, Hall's theorem says allocation is possible precisely when all these slacks are nonnegative. In an allocation $`p(S)`$ counts copies entering $`S`$. Only the numbers assigned to each end encode a flow.

Remove the normalized $`xy`$ from the augmented graph. Both subdividing sites would require three copies to have zero divergence on their two old segments. Their actual requirements are two at $`x`$ and four at $`y`$, since all copies of $`xy`$ point to $`y`$. For a fixed old shore $`S`$, at the neutral requirement three the contribution from a subdivision leaves the old slack unchanged unless its two old ends lie on the same side and the middle lies on the other side. In that event the slack increases by three. Moving to the true requirements subtracts one when $`x`$ is inside and adds one when $`y`$ is inside. Minimize independently over the placements of the two new sites. Hall's inequalities reduce to
```math
 N_\chi(f,g)>0\quad\Longleftrightarrow\quad
 p(S)\ \ge\ \mathbf{1}_{f\cap S\ne\varnothing}-\mathbf{1}_{g\subseteq S}
 \quad\text{for every }S\subseteq V(K).
```
We identify an edge with its two endpoints in these indicators.

For an ordinary signing only the zero-slack shores can obstruct the inequality. They are exactly the sets closed under directed predecessors. Every such shore containing an endpoint of $`f`$ contains both endpoints of $`g`$ precisely when the four required reachabilities hold. This is the one-wire case of the [ordinary tight-cut direction test](FREE-WIRE-DIRECTIONS-AT-TIGHT-CIRCULAR-CUTS.md). At minimum at most minus two the inequality is impossible.

At minimum minus one the minimizing shores form a lattice under union and intersection, by submodularity. Thus $`I`$ and $`V\setminus R`$ themselves minimize. They force $`f\subseteq R`$ and $`g\subseteq I`$. Conversely, suppose a zero shore $`S`$ meets such an $`f`$ but misses at least one end of $`g`$. Then $`S\cap I`$ is a proper subset of $`I`$, and $`S\cup I`$ contains a site outside the union of all minimizers. Both have nonnegative slack, contrary to submodularity and $`p(S)+p(I)=-1`$. This proves sufficiency. The smallest minimizer $`I`$ is connected, since $`p`$ is additive on mutually nonadjacent components and some component would itself have value minus one. The same argument for $`-\chi`$ gives connectedness of $`R`$, using $`p_{-\chi}(S)=p_\chi(V\setminus S)`$. A singleton has slack at least two.

The geometry of the extreme banks also follows from their minimality. Removing a site of capacity $`k_v`$ from $`I`$ increases its slack by $`3d_I(v)-k_v`$, which must be at least one. Thus every negative site of $`I`$ has all three neighbors in $`I`$, and every boundary incidence of $`I`$ is at a positive site. All boundary incidences of $`R`$ are at negative sites. The equation $`5\chi(I)=3|\delta I|+2`$ gives $`|\delta I|\equiv1\pmod5`$, and similarly for $`R`$. In a bridgeless graph both widths are therefore at least six. Each bank has at least four sites and three internal edges, so every contributing minus-one signing repairs at least nine ordered pairs.

For every pair on this rectangle use the physical bank consisting of $`I`$ and the middle $`y`$ of $`g`$, with $`xy`$ removed and the requirements two and four in force. Its slack is $`p(I)+1=0`$, so all old crossing copies point **out** of the bank. All crossing currents are fixed, as is the new wire. A choice of the internal currents in the bank depends only on $`g`$. A choice on its complement depends only on $`f`$. Every pair of choices glues uniquely, proving the count factorization. This describes previously infeasible *old* signings, in addition to the [one-edge deletion test](ALL-PRIVATE-PUNCTURES-OF-A-FIVE-FLOW-BISECTION.md).

## A physical repair with four paths

Start with any full flow on $`K`$ in which disjoint marked edges $`f=a a'`$ and $`g=b' b`$ carry $`+3`$ from $`a`$ to $`a'`$ and from $`b'`$ to $`b`$. Then $`a,b'`$ are positive and $`a',b`$ negative. Delete one of the three directed copies on each marked edge. There is a normalized full flow on $`G(f,g)`$ with exactly the old signs at $`a,b`$ exchanged **if and only if four directed units can be routed from $`a`$ to $`b`$** in this depleted copy network.

Indeed the sign exchange subtracts five from $`p(S)`$ when $`b\in S`$ and $`a\notin S`$. On these shores the exact inequality becomes
```math
 p(S)\ge 4+\mathbf{1}_{a'\in S}+\mathbf{1}_{b'\notin S}.
```
The last two terms count precisely the deleted copies entering the shore. This is the directed four-unit cut condition. Shores containing $`a`$ but not $`b`$ gain five slack. A shore excluding both can need one only when $`f`$ enters it with its three original copies. A shore containing both can need one only when $`g`$ enters it with three. These cases exhaust all inequalities, and integral max-flow gives the routing test.

There is a second diagonal from $`b'`$ to $`a'`$ in the same network, by using the opposite order of the two marks. A genuine failure therefore needs directed cut capacities at most three on **both** diagonals in every native flow with the stated currents. Either diagonal's obstructing shore is crossed by at most one marked edge, since any marked crossing on that terminal cut points inward with two retained copies. In a smallest counterexample, delete any edge $`xy`$ and suppress its endpoints to obtain $`K,f,g`$. The four failed rooted tests force independence of the old marked currents, by the [ordinary star and marked-edge identity](A-ROOTED-DIPOLE-OBSTRUCTION-DESCENDS-THROUGH-TWO-AND-THREE-EDGE-CUTS.md). For each of the four choices of marked directions, exactly $`F_K(5)/16`$ actual full flows must exhibit both directed obstructions. A single pair of obstructions for a chosen native row does not establish failure for any other signing.

More generally start with any ordinary signing, a positive $`a`$ and a negative $`b`$, without prescribed marked currents. The $`a`$-to-$`b`$ maximum flow in its original copy network is the minimum old slack among shores containing $`b`$ and excluding $`a`$. If this value is four, exchanging their signs produces a minus-one signing. Its minimizing shores are exactly the sink shores of the old minimum cuts. In particular a single maximum flow identifies every positive ordered pair in the new signing: $`R`$ is the set reachable from $`a`$ in its residual network and $`I`$ is the set from which $`b`$ is reachable. If the maximum flow is at least five the exchanged signing is ordinary; if it is at most three the exchanged signing cannot restore any pair.

## Exact replay

The [verifier](verify_two_subdivision_signing_sectors.py) enumerates actual nonzero residues on a cycle basis, including all normalized augmented flows for every ordered pair. On $`K_4`$, the triangular prism, the cube and the Petersen graph it checks every bisection against the cut formula. The cube and Petersen graph have respectively 32 and 60 minus-one rectangles, with 288 and 540 nontrivial two-by-two minor checks. Across the four graphs there are 13,512 directed diagonal tests, including 3,504 successful tests for which the starting signing fails ordinary restoration in **both** orders. The four-path test reaches 5,496 normalized signing sectors unavailable on the native graph, counted with multiplicity over the starting rows and ordered pairs. No incompatibility between the two directed bottlenecks for all signings of an arbitrary minimum has been deduced.
