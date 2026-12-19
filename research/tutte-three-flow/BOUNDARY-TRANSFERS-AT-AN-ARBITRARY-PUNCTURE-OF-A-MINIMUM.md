# Boundary transfers at an arbitrary puncture of a minimum

Let $`G`$ be a simple quintic graph of minimum order $`n`$ among all loopless four-edge-connected multigraphs without a nowhere-zero three-flow. All comparisons allow parallel edges. Delete any edge $`e=uv`$ to form $`H`$. A transfer at distinct vertices $`x,y`$ means a nowhere-zero ternary flow on the edges of $`H`$ with divergence $`+1,-1`$ at $`x,y`$ and zero elsewhere. Reversing all signs interchanges the two prescribed values.

At all but at most eight choices of $`e`$, **every pair of distinct vertices except $`u,v`$ admits a transfer**. The same holds if the unique four-cut containing $`e`$ bisects $`G`$.

For **every** $`e`$ there is a set $`D_e`$ of at most **two** original vertices with the following property. Pick any positive even number $`2k`$ of distinct terminals outside $`D_e`$. Every perfect matching of their labels closes $`H`$ to a graph with a nowhere-zero three-flow. In particular the actual open network realizes at least

```math
                 \left\lceil 2^{-k}\binom{2k}{k}\right\rceil             \tag{BT1}
```

**projective boundary traces** having exactly $`k`$ signs of each kind. A projective trace identifies a sign assignment with its simultaneous reversal. The network glues positively to every exterior on these ports whose internal vertices have even degree.

If another pair besides $`u,v`$ fails, then $`e`$ belongs to a nonbisecting four-cut, **both** target vertices lie in its larger shore, and at least one owns a cut edge. On that shore one may exclude just the owner of the deleted port and any different owner of a surviving port. If the former owns no surviving port, it alone suffices.

These are assertions about new boundary values on the original edges after one deletion. In particular they apply to terminals far from its endpoints. The transfer at $`u,v`$ always fails, since adding $`e`$ would then complete a three-flow on $`G`$.

## Closing the selected pairs

The puncture $`H`$ has a three-flow with zero divergence everywhere. Contracting $`e`$ preserves four-edge connectivity and reduces the order. Any three-flow of the contraction has zero split current on $`e`$, as a nonzero split current would supply a flow on $`G`$.

Add the edges of a prescribed matching $`M`$ of distinct physical terminals to $`H`$, allowing a new edge parallel to an ordinary edge. If the result is four-edge-connected, it has a three-flow unless $`M=\{uv\}`$. Indeed its even-degree vertices are exactly the symmetric difference of $`\{u,v\}`$ with the set of matched terminals. Unless this is empty, completely split off one such vertex, pair by pair, preserving four-edge connectivity among the other vertices. A three-flow from the smaller graph lifts by following each paired through-path. Loops may be discarded and then lifted with an arbitrary nonzero current. The splitting theorem applies to even required connectivity four. [Szigeti, Theorem 1.1](https://egres.elte.hu/tr/egres-04-08.pdf#page=2). [Application to a minimum and lifting conventions](CYCLE-REVERSALS-AND-FOUR-EDGE-CONNECTED-REWIRINGS.md#removing-adjacent-quintic-vertices).

Every cut of $`H`$ has width at least three, and its three-cuts are exactly the original four-cuts containing $`e`$ with that edge removed. The [four-cut structure theorem](TWO-COPIES-OF-A-MISSING-FOUR-PORT-TYPE.md#every-original-four-cut-is-within-one-vertex-of-a-bisection) gives at most two four-cuts in the whole graph. If there are two, their smaller shores are disjoint, with no edge between them. Hence their crossing edge sets are disjoint. Singleton shores have width five. Thus $`H`$ has at most one three-cut. If it has none, every nonexceptional matching closes by the preceding argument and one can take $`D_e=\{u\}`$. If the three-cut exists, any matching with a crossing edge repairs it. We next treat matchings that lie entirely within the two shores.

## Three remaining wires and a missing four-port type

Suppose $`P`$ is one shore of the original four-cut and $`s\in P`$ the endpoint of $`e`$. Every owner has at most two original cut ports, because removing a quintic owner of three or more would leave a nonempty remainder with cut width at most $`4+5-6=3`$. In particular at least two distinct physical vertices still own ports after deleting $`e`$. Write $`M_P`$ for the added matching inside $`P`$ and $`T_P`$ for its endpoints. The two augmented shores are joined by three wires. All three outward signs on a shore must be equal, by ternary conservation. Each shore accepting these signs accepts their reversal, so the joined graph has a three-flow exactly when both shores accept the all-equal trace. A shore with $`M_P=\varnothing`$ accepts it by the zero-boundary flow on $`H`$.

Assume one augmented shore fails. Double any one of its three remaining ports at its original owner $`z`$ and cap the four ports at a new vertex. This cap is four-edge-connected. Its root has degree four. For each nonempty proper subset of $`P`$ the cut before doubling agrees with its cut in $`H+M`$, and hence has width at least four because the only three-cut there is the entire shore. Doubling can only increase this width. The four-port trace in which the two new copies have equal signs is absent because combining those two equal signs gives a nonzero current on the original port, which would give a three-port trace.

In this cap the even ordinary vertices form the set
```math
            T_P\mathbin{\triangle}\{s\}\mathbin{\triangle}\{z\}.
```
Let its size be $`t_z`$. Completely split off every such vertex while preserving four-edge connectivity of the survivors, leaving the four root incidences labeled. A split pairing two root edges would reduce the root cut below four as long as another ordinary vertex remains. In particular each root label survives to the new endpoint of its paired edge. Every new trace lifts with those same labels. If all ordinary vertices were even, stop with one ordinary vertex. Its four parallel root edges would realize every balanced trace. Thus at least one ordinary vertex remains after the eliminations. Joining two copies of the reduced four-pole by the known two-vertex construction gives a four-edge-connected obstruction on $`2(|P|-t_z)+2`$ vertices. Minimum order gives, for **each** remaining port owner $`z`$,

```math
        t_z=|T_P\mathbin{\triangle}\{s\}\mathbin{\triangle}\{z\}|
            \le |P|-(n-2)/2\le 2 .                                 \tag{BT2}
```
[Missing-type construction and its mixed-cut proof](TWO-COPIES-OF-A-MISSING-FOUR-PORT-TYPE.md#a-smaller-closed-obstruction).

For any nonempty matching in $`P`$, the set $`T_P\mathbin{\triangle}\{s\}`$ has positive odd size. If it consists of one vertex, double a port at a different vertex. Otherwise toggling any port owner leaves size at least two. Thus some $`t_z\ge2`$, so a shore of order at most $`n/2`$ always accepts the three-port trace. For a larger shore choose one surviving port owner $`z_0\ne s`$ and take $`D_e=\{s,z_0\}`$. Whenever its nonempty set of matched terminals avoids these two vertices, doubling at $`z_0`$ gives $`t_{z_0}=|T_P|+2\ge4`$, which contradicts (BT2). For a bisection one may again take $`D_e=\{u\}`$, since all matchings other than the missing single edge already close. More generally (BT2) implies that a failed shore contains at most four matched terminals. If it contains four, they must include $`s`$ and all three surviving port incidences must have owners among the other three. This restriction concerns all matching sizes on the original graph.

If $`s`$ owns none of the three surviving ports, even $`D_e=\{s\}`$ suffices. A failing shore with $`s\notin T_P`$ would then have precisely two matched terminals and every surviving port at one of them, by (BT2). The two terminals own the ports with multiplicities one and two. Start with the shore's zero-boundary puncture orientation, keep its internal edges and reverse the three equally directed ports. The changes in their two owners' divergences are nonzero and opposite modulo three. The added matching edge between those two owners cancels both, giving the required three-port response after all.

## Actual open traces and arbitrary even exteriors

For selected terminals, give each one a labeled port. A closing matching can carry a nonzero current precisely when a supported trace has opposite signs on the two terminals of each matched pair. There are $`(2k-1)!!`$ matchings, and each balanced projective trace fits exactly $`k!`$ of them. Counting incidences with the supported traces proves (BT1). The single-pair assertion follows directly from the matching result and sign reversal.

In an exterior with even internal degrees, pair its incidences into trails running between terminals and closed circuits. Each port occurs exactly once and the terminal trails define a perfect matching. Choose a trace of $`H`$ that fits this matching. Direct each open trail to carry its required signs and each closed circuit cyclically. This gives an actual three-flow after gluing, for arbitrary exterior size. The same conclusion holds for a network obtained by wiring together four-port pieces that each support at least two projective types: the standard [replacement by wires and even vertices](TWO-COPIES-OF-A-MISSING-FOUR-PORT-TYPE.md#complete-boundary-support-of-a-network-of-positive-four-port-pieces) realizes each needed exterior trace in its original pieces.

## Gluing an exterior with odd vertices

More generally, attach any finite exterior by one incidence to each vertex of a set $`T`$ of distinct terminals of $`H`$. Direct wires between terminals are allowed. Let $`o`$ count its **new vertices of odd degree** and assume that every nonempty set consisting entirely of new vertices has at least four boundary edges. Whenever the joined graph is four-edge-connected, the inequality

```math
                         o<|T\mathbin{\triangle}\{u,v\}|                  \tag{BT3}
```

guarantees a three-flow on the joined graph. For all but the at most eight punctures in original four-cuts, four-edge connectivity follows already from the assumption on new vertex sets. For a remaining puncture it also holds whenever a path using exterior edges joins terminals on opposite shores of its three-cut. Indeed, a cut which divides old vertices starts with at least four old crossings unless it is that particular split, in which case the exterior path supplies a fourth. For cuts which do not divide old vertices, place all the old vertices on one side and use the assumption on the other side.

To prove (BT3), the even vertices among the old ones are exactly $`T\mathbin{\triangle}\{u,v\}`$. Thus fewer than $`n`$ vertices of the joined graph have odd degree. Any four-edge-connected graph with fewer than $`n`$ odd vertices has a three-flow under the minimum-order hypothesis. An Euler tour supplies the flow when all degrees are even. Otherwise the positive number of odd vertices is even. Completely split off every even vertex, retaining four-edge connectivity between the two or more surviving odd vertices. Degrees there keep their parity, and every flow on the smaller graph lifts to the original. The number of even exterior vertices is unrestricted. For example a single exterior quintic vertex joined to five distinct old sites is covered whenever the joined graph is four-edge-connected, even if both puncture endpoints are among those sites.

The signs in a single matching may depend on that matching. The missing transfer at the puncture endpoints shows why the result leaves a genuine two-terminal obstruction.

The [standalone verifier](verify_puncture_boundary_transfers.py) checks the port-doubling implication on an obstructed triangle and enumerates physical orientations on both six-vertex shores of an explicit simple quintic control. It verifies the unique three-cut after deletion, 36,894 realized projective traces on 2,047 nonempty even terminal sets, all 140,151 matching closures, and all 792 attachments of a single exterior quintic vertex. The control itself has three-flows.
