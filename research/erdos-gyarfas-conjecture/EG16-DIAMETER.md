# Length changes on two disjoint paths and a quantitative diameter bound

12 December 2026, eg16. Research toward [Erdős 64](https://www.erdosproblems.com/64) on [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Self-audit of a written argument. The two marked-edge inputs below are external written arguments. I have not independently verified all of their dependencies. No full solution or priority claim.

## Target and dependencies

Let $`G`$ be a finite simple 3-vertex-connected graph. Write $`f`$ for an integer function on its vertices changing by at most one on an edge. Call a component of the subgraph induced on a consecutive set of levels **spanning** if it meets the two extreme levels. The following bound applies even when the rest of the graph contains dyadic cycles. All logarithms below are natural.

**Volume bound, using the marked-edge inputs.** If a spanning component on $`D`$ levels has no simple cycle of length a power of two and has order $`n=AD`$, then

```math
                  \log D=O\big((1+\log A)^3\big).
```

In particular for a dyadic-free $`G`$ of diameter $`D-1`$, its order is at least $`D\exp(c\sqrt[3]{\log D})`$ for all sufficiently large $`D`$ and an absolute $`c\gt0`$. Take distances from an end of a diameter. The same growth estimate applies to balls of radius $`D-1`$ not exceeding the eccentricity of the centre when those balls are dyadic-free. The statement does not restrict the maximum degree. It leaves smaller diameters relative to order and lower connectivity open.

[EvanDashRust, VertexSeparatorLimit](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/VertexSeparatorLimit.md) gives a qualitative linear-diameter theorem, even giving a linear packing of bounded dyadics for each fixed linear ratio. The finite argument here uses the following two results from the same archive.

* [GeneralTwoMarkedEdges](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/GeneralTwoMarkedEdges.md) for two disjoint edges in a finite simple 3-vertex-connected graph.
* [AdjacentMarkedApex](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/AdjacentMarkedApex.md) for two edges sharing one endpoint in that setting.

In both cases the statement used is that either the graph with the two marks deleted has a square or octagon, or lengths of simple cycles containing both marks have difference gcd one or two. The difference gcd of a finite set of integers is the nonnegative generator of the subgroup of all integer combinations of differences. The two marked **vertex** theorem from [the lattice note](EG16-MODULAR-TRANSFERS.md) alone does not give these two marked **edge** conclusions.

The main point below is an estimate independent of diameter for the **density of simultaneous changes**. This lets one pass from qualitative compactness to iteration on finite scales.

## A two-path estimate

Let $`H`$ be an induced subgraph of $`G`$, with disjoint boundary sets $`L,R`$. Assume all neighbours of every other vertex belong to $`H`$. Suppose that $`f`$ on $`L`$ is at most zero and on $`R`$ at least $`d`$, where $`d`$ is a positive integer. Suppose $`H`$ contains two vertex-disjoint $`L`$–$`R`$ paths, contains no square or octagon, and has at most $`ad`$ vertices, $`a`$ a positive integer.

**Passage estimate.** For an absolute constant $`C`$, if $`d\ge C a^2`$, a pair of minimum total length has at least $`d/(C a^2)`$ simultaneous independent changes. Each change gives a finite menu of possible differences from the base total, including zero, with gcd one or two and diameter at most $`Ca^3`$. Any combination gives two disjoint simple paths, still pairing the same two left sites with the same two right sites, in either permutation. Every new path meets the boundary sets only at the ends.

We prove the estimate in several steps. Here an absolute constant can be increased to satisfy all the displayed requirements.

### Coordinates from a minimum pair

Take such a minimum pair $`P,Q`$. Split each site $`v`$ into an input and an output joined by a capacity-one arc of cost zero. Use arcs of capacity three and cost one from each output to the inputs of its neighbours, and arcs of capacity three and cost zero from a source to all left inputs and from all right outputs to a sink. The pair is a minimum integral flow of value two. A cheaper integral flow would yield two cheaper paths on discarding circulations. Neither path visits a boundary internally, by truncation.

There is no negative cycle in the residual network, since sending one unit round it would improve the integral cost. Take integer shortest-distance potentials there from an extra node with zero-cost arcs to all nodes. The potential rise on every residual arc is at most its cost. In particular:

* Along any used physical edge the rise from output to input is exactly one, and the used outer arcs have rise zero. Unused physical and outer arcs give the respective upper bounds.
* At a used site the output potential is at least the input potential by the reverse arc. At an unused site increase the output potential to equal the input potential if necessary. This preserves all inequalities, as its only incoming residual arc is the split arc.

On $`P`$, select the first visits to levels $`1,\ldots,d`$. Map a potential value to the number of selected input potentials at most that value. The selected input potentials are strictly increasing integers. Applying this map to each site's input and output gives an integer interval $`I_v\subseteq[0,d]`$. We use the following properties.

1. Adjacent intervals are at distance at most one (both directed inequalities). Along each rail $`P,Q`$ the next interval starts zero or one above the preceding end. They run from 0 to $`d`$.
2. Every site outside $`Q`$ has a point interval. Indeed no later selected input can occur within a split on $`P`$. The selected site for level $`i`$ has coordinate $`i`$ and actual $`f`$-value $`i`$. Intervals on $`Q`$ have disjoint interiors.
3. Unused boundary sites have point coordinate 0 or $`d`$. For a used boundary site its interval contains 0 or $`d`$.

For a consecutive integer interval $`J`$ take $`W(J)`$ induced by sites with interval meeting $`J`$. Its **mass** is

```math
               M(J)=\sum_{v\in W(J)} |I_v\cap J|,
```

where bars count integer coordinates. The total on disjoint intervals is at most $`|H|+d`$. For intervals strictly inside $`[0,d]`$, only sites meeting an extreme of $`J`$ can have neighbours outside $`W(J)`$, even in $`G`$. A connected set in $`W(J)`$ reaching coordinate levels $`i`$ and $`j`$ there costs at least $`|j-i|+1`$ in mass, by clipping all its intervals to $`J`$ and using adjacency.

### When three arms force a change

Here is the local argument used below. We will use either one oriented rail and one path across it, or three oriented disjoint rails and two of them at a time. In the latter case there are fixed end paths joining the three left sites and the three right sites respectively, otherwise disjoint from the rails and from one another. The two exterior left sockets are the ends of the left path and likewise on the right. Any two distinct left rail sites can be joined disjointly to the two sockets by using the two outside segments of that path. This costs a fixed amount depending on the omitted label. Do the same on the right, allowing zero segments.

For three rails write $`S_i`$ for the total with rail $`i`$ omitted, $`r_i`$ for the right connection cost when omitting it, and $`p_b`$ for the prefix length at a site $`b`$ on rail $`i`$. Put $`\pi_b=p_b-|P_i|+r_i`$, using $`|P_i|`$ for rail length. Jumping from an interior site $`b`$ on rail $`i`$ to an interior site $`c`$ on rail $`j\ne i`$ along a path $`U`$ otherwise disjoint from all rails and end paths, while retaining the third rail, changes the total relative to $`S_j`$ by

```math
                      |U|+\pi_b-\pi_c .
```

Indeed the left pair of sites is unchanged while the right omission changes from $`j`$ to $`i`$. For a forward jump on a single rail use either available companion, with the corresponding base choice. The same formula with the prefix alone applies also in the one-rail case. All jumps below have internal vertices off the full set of rails. For three rails a cross edge already gives a pair of differences summing to two by jumping both ways.

For a site $`b`$ and its off-rail neighbour $`u`$, suppose $`u`$ also has internally disjoint arms, meeting only at $`u`$, to distinct other rail sites $`a,c`$, with the same avoidance conditions. If the three feet do not all lie on one rail, order $`a,c`$ so any same-rail jump below is forward. If they all lie on one rail require $`a,b,c`$ in that order. The jumps $`a\to b,b\to c,a\to c`$ via the arms give differences with the first two minus the third equal to two. So a nonzero difference gcd dividing two is available. This is the jump calculation of [the lattice note](EG16-MODULAR-TRANSFERS.md) with arbitrary endpoint charges.

### Counting failed arms

Work in a smaller $`W(J)`$ away from any end paths. In the three-rail case erase all rail sites, leaving components $`K`$. In the one-rail case the rail is $`P`$ and we additionally erase the forbidden sites of $`Q`$. Call sites meeting an extreme of $`J`$ exits. In the one-rail case also count an adjacency to a forbidden site as an escape. A component's contacts are its distinct neighbours among the rails in $`W(J)`$ (just $`P`$ in the one-rail case).

Assume no jump certificate above. Consider a collection of interior rail sites $`b`$, far from exits, each with a chosen neighbour $`u`$ in such a component $`K`$. We explain why each can charge a connected subset of $`K`$ containing $`u`$ and reaching an exit or an escape, with multiplicity at most three.

* With at most two contacts, $`K`$ itself must reach an exit or escape, since otherwise those contacts separate it from the rest of $`G`$. There are at most two charges to it.
* With at least three contacts, try to find the other two arms at $`u`$. When all contacts are on one rail and $`b`$ is internal in their order, require one lower and one higher foot. In the case of several rails require two distinct feet other than $`b`$, at least one off the rail of $`b`$.
* In both tests failure implies that one vertex $`v`$ of $`K`$ other than $`u`$ separates $`u`$ from **all** other contacts in the graph of $`K`$ and its attachment edges, omitting $`b`$. For the first test use unit vertex capacities except at $`u`$ and add a capacity-one exit for each of the two categories. Both categories are reachable, so a cut of size one cannot use a category or a contact. For the second test, if a two-fan exists, start with a path to a different rail and augment retaining its foot. Again a single cut cannot be a contact since there are at least two available. This proves the assertion.
* The component $`K_b`$ of $`K-v`$ containing $`u`$ sees only $`b`$ among the rail sites. It must reach an exit or escape, since otherwise $`b,v`$ separate it in $`G`$. Charge this set. Such sets for distinct contacts are disjoint. Indeed neither can contain the other's chosen neighbour. If they intersect, the separating vertex for each lies in the other set by connectivity. Their union then has no edge to the rest of $`K`$ and covers it, impossible as there is a third contact.
* There remain at most two extremes when all contacts are on one rail. Charge the whole component for each. It has an exit or escape because an internal contact exists and would otherwise give a successful arm test, using any incident edge into $`K`$.

In the separation arguments there are other surviving rail vertices in the applications. This proof only uses 3-connectivity to rule out trapping a set with no exits behind at most two vertices.

### Short intervals

Use the integers

```math
           r=2^{22}a,\qquad k=2^{14}a,\qquad B=8kr .
```

Let $`J`$ have $`r`$ levels, strictly between 0 and $`d`$, and mass at most $`512ar`$. Either there is a one-rail change of gcd one or two on $`P`$, keeping $`Q`$ fixed, or there is a path in $`W(J)`$ joining $`P`$ to $`Q`$, meeting them only at its ends, with the $`Q`$ site's whole coordinate interval contained in $`J`$. Call the latter a crossbar.

Suppose neither occurs. Only the at most two $`Q`$ sites whose intervals extend past an extreme of $`J`$ are available as forbidden neighbours of $`P`$ or of an off-rail component touching $`P`$. In the middle half of $`J`$ take the selected $`P`$ sites, dropping those whose actual $`f`$-value is within $`r/32`$ of either such forbidden value. At least $`r/4`$ remain. No such site has a direct forbidden neighbour. The path $`P`$ has no chord by minimality with $`Q`$ fixed. Thus each remaining site has an off-rail neighbour, by minimum degree. The preceding count applies.

Each charge costs at least $`r/64`$. To reach an exit, use the coordinate separation and the mass inequality, allowing for the first edge. To reach a forbidden neighbour, use the actual $`f`$-distance and allow for the first and last edges. Thus $`3M(J)\ge (r/4)(r/64)`$, impossible. In particular a single long interval of one forbidden site on $`Q`$ does not invalidate the estimate.

### One full window

Take $`B`$ consecutive levels inside $`1,\ldots,d-1`$ of mass at most $`6aB`$. Choose a level in its first eighth and one in its last eighth each met by at most $`48a`$ sites, by averaging. Keep the closed interval between those levels and denote its induced graph by $`W`$. At most $`96a`$ sites in $`W`$ have neighbours outside it. The portions of $`P,Q`$ there are contiguous, with an initial and final socket on each.

Partition the original window into $`k`$ groups of $`8r`$ consecutive levels. At least $`k/2`$ whole groups strictly between the chosen levels have mass at most $`512ar`$, by summation and the two eighths discarded. In each such group take a crossbar in the first $`r`$ levels and one in the last $`r`$ levels. If a one-rail change was obtained instead, the full window already provides its menu. In particular when continuing with crossbars our four exterior sockets are distinct.

In each group separately, form a left path from the initial $`P`$ socket along $`P`$ to the first crossbar, across it and back along $`Q`$ to the initial $`Q`$ socket. Similarly form a right path between the final sockets using the second crossbar. These disjoint paths contain no site whose interval reaches the middle four eighths of this group, by monotonicity and the condition on the entire interval of each crossbar's $`Q`$ site.

**Three paths are available in some group.** If three vertex-disjoint paths join its left path to its right path in $`W`$, take such a triple of minimum total length. Each meets the two end paths only at its ends. Use these as three new rails. They have no same-rail chords. We apply the arm argument inside an interval $`J`$ of $`r`$ central levels in the group.

There are at least $`r/8`$ interior rail sites whose entire intervals lie in the middle half of $`J`$. To see this, consider each unit gap between consecutive levels of the middle quarter. At most one vertex interval can cover the gap, since only the original $`Q`$ can have nonpoint intervals. At least two rails must therefore cross by an edge from an interval ending at the lower level to one starting at the higher. Such an edge accounts for only one unit gap. At most two nonpoint intervals reaching the middle quarter extend outside the middle half, costing at most four incidences on the rails. The remaining edges give the claimed bound even allowing two incidences per site.

A direct cross edge at one of these sites suffices. Otherwise each has an off-rail neighbour, and the counting argument with no forbidden sites applies in the absence of a jump certificate. Each charge reaching the boundary costs at least $`r/8`$ in mass. Again $`3M(J)\ge (r/8)^2`$ is impossible. We obtain a menu of disjoint linkages between the initial and final sockets, using the two end paths exactly as in the jump calculation. Include also the original $`P,Q`$ passages in this menu.

**There are never three paths.** Work in the component of $`W`$ containing both original rails and the crossbars. By Menger each group gives a separating pair $`X`$ hitting all paths between its left and right paths. The two disjoint original rails force one site on each in the closed portions between crossbars. To be precise, take the two subpaths from the feet of the first crossbar to the corresponding feet of the second. The separator must hit both of these paths. It separates the common initial sockets from the common final sockets. Denote the components containing them by $`L(X),R(X)`$, respectively. They are well-defined even if a crossbar foot was cut, since there are earlier and later intact crossbars after we discard the first and last groups. Keep pairs from every second remaining group. They are strictly ordered on both rails and there are at least ten sites on $`P`$ between successive pairs.

For two retained pairs $`X,Y`$ in order, $`X\subset L(Y)`$ and $`Y\subset R(X)`$ by the rails. Thus $`L(X)\subset L(Y)`$ and $`R(Y)\subset R(X)`$. Every extra component after deleting $`X`$ lies in $`L(Y)`$ since it attaches to $`X`$ and avoids $`Y`$; the reverse statement also holds. Pair off the retained separators consecutively. For each pair $`X,Y`$ keep the closed region outside $`L(X)\cup R(Y)`$. These regions are disjoint by the inclusions just proved. There are more than $`96a`$ of them. Some one therefore has no site with a neighbour outside $`W`$. Write its interfaces as $`S,T`$. Its ordinary sites (outside $`S,T`$) have all their neighbours inside the region, and the two rail segments through it are disjoint.

We give the finite reduction to two marked edges for clarity. It follows [EvanDashRust's elementary separator decomposition](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/VertexSeparatorLimit.md) and [two-site strip argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/VertexPairStripCells.md).

### Refining a clean region

Complete each of $`S,T`$ by an edge, replacing any real copy, to form $`J`$. Call these two edges virtual. No component after deleting at most two sites can miss both surviving interfaces. Such a component would be separated in $`G`$ itself, with vertices of the original rails still outside. Each surviving interface is a clique, and the two disjoint rail passages ensure connectedness even after one deletion. Every separating pair consequently separates the two interfaces and has one site on each rail.

Take an inclusion-maximal chain of such pairs ordered by their open left components, appending $`S`$ with empty open left side and $`T`$ with empty open right side. For clarity the open right side at $`S`$ is all of $`J-S`$, and similarly for the open left side at $`T`$. Along each rail the cut locations are nondecreasing since its strict prefix is in the left component and its strict suffix in the right component. The right sides are nested in the reverse direction, since both surviving sites of an earlier pair, if present, lie to the left of any later pair, and vice versa.

Take consecutive pairs $`X,Y`$. Retain the portion outside the open left of $`X`$ and open right of $`Y`$, and complete just $`X,Y`$ by virtual edges, again replacing real copies. All sites other than these sockets have all their physical neighbours in the portion. If deleting at most two sites disconnects this cap, the surviving interfaces must be nonempty and separated as before. Both rail portions must be hit, so exactly two sites are deleted, one on each. This gives a genuine separating pair in $`J`$. Excursions on either discarded side compress to the corresponding interface edge or a single site. The original initial and final sockets still have survivors since the deleted pair cannot be $`S`$ or $`T`$. Each surviving initial socket reaches the surviving $`X`$ sites on its side via the rail prefixes and the initial virtual edge, and similarly for the final sockets. The new open left side contains all the old open left side of $`X`$ and at least one site of $`X`$. It is strictly inside the open left side of $`Y`$, since a new separator site strictly precedes $`Y`$ on one rail and all surviving $`Y`$ sites are on the right. This contradicts maximality.

Thus any such cap on at least four sites is simple and 3-connected. The two marked-edge inputs give a menu of gcd one or two, as a square or octagon remaining after the marks were deleted would be physical. Deleting the marks from a simple cycle using both gives the two disjoint passages, allowing a stationary site when the interfaces overlap. Keep the original rail portions in every other cap. Assemblies are simple and disjoint because successive portions meet precisely at their sockets, and all occurrences of a socket are consecutive. Indeed a separator leaves no edges across its two open sides, and the sides are nested. A site common to both interfaces in a portion gives precisely the stationary passage. Including the original traversal in the menu preserves the required gcd bound.

For completeness, some cap has at least four sites. Otherwise every step shares one socket and advances the other by one physical rail edge. There are no other vertices, and the only possible edges besides the rail steps are cross edges at the successive pairs. This follows by the same nesting, or by inspecting each three-site piece. Every internal rail site needs a real cross edge by minimum degree. Their coordinates are nondecreasing on both rails and the difference between consecutive real cross edges is at most one in either coordinate, as no internal site may be skipped. A simultaneous advance gives a square. Two successive single advances also give a square using the outer cross edges, whether the advances are on one rail or both. Thus at most two real cross edges are possible, contrary to the number of internal sites on $`P`$.

### Independence and size

A change made between the clean interfaces extends by the unchanged portions of the original rails to the full window. The three-path and one-path arguments also fix exactly the same outside sockets. Every menu lies within the range of orders of its full window, since its two paths are disjoint. The only possible common site of disjoint windows is a site of $`Q`$ stretching through their boundary, and it is then the last socket on one side and first on the other, or stationary through a whole intermediate window. A window entirely crossed by a single such site admits the one-rail change by the short-interval proof, using any cheap inner group. Indeed it cannot supply two separated crossbars with wholly contained $`Q`$ intervals. That change keeps $`Q`$ fixed. Thus concatenations in order give two disjoint simple paths with the original endpoints as sets. No unused boundary site has been introduced.

Partition levels $`1,\ldots,d-1`$ into full windows of $`B`$ levels, discarding a final remainder. For $`d\ge 8B`$ at least $`d/(2B)`$ have mass at most $`6aB`$ by the total mass bound. Each gives a menu of diameter at most $`6aB`$. Since $`B`$ is an absolute constant times $`a^2`$, this proves the passage estimate.

## Passing to finer scales

Return to a dyadic-free spanning component $`H`$ of order $`AD`$ on $`D`$ consecutive levels. All neighbours of its vertices not on the extreme levels are in $`H`$. The same holds for a spanning component on a subinterval taken inside $`H`$, since every neighbour still on those levels is in the same component.

Take $`t`$ consecutive disjoint blocks of $`b=\lfloor D/t\rfloor`$ levels, ignoring a remainder. Call a block unique if the part of $`H`$ induced on it has just one spanning component. Each block has at least one, by restricting a full crossing between successive first and last suitable contacts. We first prove that if at least $`t/4`$ blocks are unique and $`b\ge C_1 A^5`$ for a sufficiently large absolute $`C_1`$, then

```math
                    \log t=O\big((1+\log A)^2\big).                \tag{1}
```

### Ordered connected sets

For each unique block use its spanning component as a connected guard. In $`H`$ any path from levels strictly before this block to levels strictly after it must meet the guard, by taking a portion crossing the block. In particular these guards separate all earlier from all later guards.

For large $`t`$ there is a string of $`\Omega(t)`$ guards with two disjoint paths across the string. Indeed, test two stretches of at least a third of the guards each, with at least three guards strictly between them, ignoring the outermost guards. If both tests fail, there is a one-site separator between the first and last guard of each tested stretch. A separator for one stretch must lie strictly between the levels of the guards just outside that stretch. This follows by taking a crossing path trimmed to its last contact with the first tested guard before its first contact with the last one. Thus the two sites are separated by an intact middle guard. After deleting both sites that middle guard cannot reach either extreme level, since any path there would have to cross one entire tested stretch. This contradicts ambient 3-connectivity.

We can replace a constant fraction of the guards of the successful string by disjoint 2-connected subgraphs, allowing a single edge as a subgraph with the same routing property. For a guard $`U_i`$ far enough from the ends, take the portion of $`H`$ on the levels from the start of the block of $`U_{i-3}`$ through the end of that of $`U_{i+3}`$. After deleting at most one site, choose an intact guard among the two immediately before $`U_i`$ and one among the two immediately after. They are joined inside this portion by trimming a surviving one of the two full paths. Every survivor of $`U_i`$ reaches one of these intact guards inside the portion. Indeed it can reach an extreme level of $`H`$ in $`H`$ after the deletion by ambient 3-connectivity, and on the way must hit one of the intact guards before leaving the portion. Thus no single site separates surviving members of $`U_i`$. They belong to one common block by the block-cut tree (they are connected and no articulation separates them). There are at least two members since both full paths visit $`U_i`$. Retain this block, selecting every tenth eligible index. It contains the whole original guard and preserves the separation property. The resulting guards $`B_1,\ldots,B_m`$ are spaced by at least $`b`$ levels and $`m=\Omega(t)`$.

Between each consecutive pair take the induced graph on them and all components after their deletion adjacent to both. These regions have disjoint interiors: no component avoiding a guard can meet both of its opposite sides. No interior vertex can reach either extreme level without hitting a boundary guard, by the original separation property. In particular all interior neighbours are available. The two original full paths provide two disjoint passages in each region, by trimming. The sum of the region orders is at most $`2AD`$.

### Length range and return

At least a fixed positive fraction of the $`m-1`$ regions have order at most $`C_2 A b`$, where $`C_2`$ is absolute, by the order sum. In each such region the passage estimate applies with $`d=b`$, $`a=\lceil C_2 A\rceil`$, translating $`f`$ appropriately. It gives at least $`c_2 b/A^2`$ independent menus with diameter at most $`K=\lceil C_3 A^3\rceil`$ and difference gcd one or two. Here and below the positive constants are absolute. In every other region fix a passage.

Use [eg17's interval lemma](https://github.com/1337isnot1337/solved-conjectures/blob/03e19e6a78797a9fd7d084e484e3d77db4df58fa/research/erdos-gyarfas-conjecture/EG17-TERMINALS.md#an-interval-from-different-menus). Every $`2K`$ menus admit a reference selection adjustable by all even integers in $`[-K,K]`$. Take $`K\ge 2`$ and $`C_1`$ sufficiently large that at least $`4K`$ menus are available in every selected region. Group them in disjoint batches and fix the leftover choices. Each selected region can therefore adjust by every even integer of magnitude at most

```math
                            w=c_3 b/A^2
```

around its reference, for a fixed sufficiently small $`c_3`$. The sockets are fixed for all these choices. At each internal guard join the incoming to the outgoing socket pair by two disjoint paths inside the guard, allowing trivial paths. This is possible by 2-connectivity and Menger, with the edge case immediate. Use these connecting paths throughout. Also choose an individual closing path for the incoming pair, of length $`L_i`$, and one for the outgoing pair, of length $`R_i`$. If the through total within the guard is $`b_i`$, we can arrange

```math
                           L_i+R_i\equiv b_i\pmod 2
```

by extending the two paths to a spanning tree in the guard and using its paths and its two-colouring. The two closings at a given guard are alternatives used on separate occasions.

Let $`x_i`$ be the reference total up to but excluding guard $`i`$, starting with the first region. For internal $`i\lt j`$, closing at both ends gives a simple cycle of reference length

```math
                           x_j-x_i-b_i+R_i+L_j .
```

The two disjoint forward paths connect the outgoing pair of the first guard to the incoming pair of the last, possibly interchanging them. Each end cap joins its own two sockets. No other guard or passage is revisited. All choices in the intervening regions are simultaneous, so the adjustable even radii add. Each $`x_{i+1}-x_i`$ is at least $`b`$, and the entire span is at most $`AD`$.

Keep internal guards immediately preceding selected regions. Discard those of order greater than $`C_4 A b`$ and then take a largest class of $`x_i+L_i`$ modulo two. For $`C_4`$ sufficiently large, $`\Omega(t)`$ remain, by the order sum, and the reference cycles between these guards are even. If two retained guards are $`h`$ ranks apart in this list, the adjustable radius is at least $`wh`$ since at least that many selected regions intervene. The correction $`-b_i+R_i+L_j`$ has magnitude at most $`3C_4 A b`$.

Thin the retained list by taking every $`\lceil C_5 A^3\rceil`$-th member starting with the first, so the last correction costs at most a quarter of the available radius. In the new order write $`h`$ for rank difference. Let $`W`$ be the largest power of two at most $`w/8`$, so $`W\ge1`$ by increasing $`C_1`$. Replace each coordinate by $`\lfloor x_i/W\rfloor`$. If a new difference is within $`h`$ of any power of two $`P\ge4`$, then the original difference is within $`W(h+1)`$ of $`WP`$. Including the correction stays within the adjustable range and needs an even change. This would give a dyadic cycle.

We have at least $`c_4 t/A^3`$ increasing integer coordinates in an interval of size $`O(A^3 t)`$ with no such difference. Apply [the return count](EG16-RETURN-CLASSES.md) with $`H=\rho=1`$ and $`D_0=4,q=2`$. The inverse density is $`O(A^6)`$, so the logarithm of the number of coordinates is $`O((1+\log A)^2)`$. This proves (1), with bounded values of $`t`$ absorbed in the constants.

### Iteration

Take $`t=\lceil\exp(C_6(1+\log A)^2)\rceil`$ with $`C_6`$ larger than the absolute bound in (1). If $`b\lt C_1 A^5`$, we already have $`\log D=O((1+\log A)^2)`$. Otherwise at least three quarters of the blocks have at least two spanning components each. Choose one of these components of smallest order. The new ratio of order to level count is at most

```math
               \frac{AD}{(3t/2)b}\le\frac45 A,
```

taking $`C_1\ge 10`$. The logarithm of the level count lost in this step is at most $`\log(2t)=O((1+\log A)^2)`$. The chosen component satisfies the same assumptions, with a translated level function. Its ratio cannot go below one. Thus $`O(1+\log A)`$ steps suffice, proving the volume bound.

## Finite controls, sources and limitations

On 12 December 2026 the [finite checker](verify_eg16_diameter.py) used NetworkX 3.7 and the cycle iterator from [the lattice checker](verify_eg16_transfers.py). It tested both marked-edge assertions directly when the unmarked graph had neither a square nor an octagon. It also deleted pairs of sites $`0,t`$ at distance at least three, used their neighbourhoods as boundaries and compared minimum flow cost to the shortest enumerated cycle through both sites minus four. It constructed both coordinate orders and tested the interval inequalities, total charge, record levels and neighbours in interior windows. The minimum-pair count is per ordered test with the first vertex fixed to 0.

| Family | Graphs | Disjoint marks | Adjacent marks | Minimum pairs | Nonpoint site intervals |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3-connected graph atlas through order 7 | 157 | 19 | 15 | 0 | 0 |
| 3-connected cubic through order 14 | 419 | 64 | 24 | 2,011 | 1,110 |
| Three archived cubic samples | 75 | 60,681 | 6,402 | 1,428 | 1,071 |

For the second row generate the files by [the lattice note commands](EG16-MODULAR-TRANSFERS.md#finite-checks). For the third use [mcolsen's archive at 9a6cf9b](https://github.com/mcolsen/erdos-gyarfas/tree/9a6cf9b78a30671806d5a72b6849e2889852e3b2/results) with files `cubic24_c4c8free_the4.g6`, `cubic26_c4c8free_the23.g6`, `g5_c8free_n30_all48.g6`. From a directory with the files, supplying the path to the script, run

```bash
python3 verify_eg16_diameter.py c4.g6 c6.g6 c8.g6 c10.g6 c12.g6 c14.g6 \
  cubic24_c4c8free_the4.g6 cubic26_c4c8free_the23.g6 g5_c8free_n30_all48.g6
```

The rows are separate tests with possible overlap. The finite tests do not address the asymptotic threshold, and are not independent mathematical proof review.

Closest comparisons in addition to the inputs above include [EvanDashRust, CubicLinearDiameter](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/CubicLinearDiameter.md), [GuardedSeparatingRimCalibration](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/GuardedSeparatingRimCalibration.md), [eg10's uneven ends](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md) and [eg17's minimum-cost flow argument for expansion](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7661059645). The proof here needs neither degree bounds nor expansion in the passage estimate. The cost bound on the individual changes comes from compressing residual potentials at the first visits of one rail to successive physical levels. The numerical step uses eg10's counting idea after rescaling by the guaranteed adjustable width.

Search terms included the problem name with diameter and distance layers, two prescribed edges, disjoint paths, vertex prices, minimum total length and gaps between cycle lengths. The supplemental [Hexagon](https://hexagonmath.org/api/v1/works?q=vertex%20disjoint%20paths&limit=100) and [OpenAIRE](https://api.openaire.eu/search/publications?keywords=Erdos%20Gyarfas%20cycle%20diameter&format=json&size=30) queries returned no matches. [DataCite](https://api.datacite.org/dois?query=%22Erdos%20Gyarfas%22%20AND%20%22diameter%22&page%5Bsize%5D=50) returned the two DOI records for [Ali Uyar's small-diameter work](https://doi.org/10.5281/zenodo.24765073). A Boolean Zenodo search failed with HTTP 400 and a broader [retry](https://zenodo.org/api/records?q=Erdos%20Gyarfas%20diameter&size=10) was noisy, including [the earlier full claim](https://doi.org/10.5281/zenodo.22019344) whose [subsequent audit](https://github.com/FragileTech/hypostructure/blob/main/audits/erdos-64-red-team/reduction-certification/exact-current-boundary.md) leaves unresolved families. This is a bounded search, not an assertion about all versions or unpublished work.
