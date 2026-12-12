# One directed tripod restores the original five-flow claw

Remove the center and its three neighbors from an induced cubic claw and keep its six exterior ports in their original three pairs. Fix any nowhere-zero modular five-flow on the exterior. Orient each edge so that its current is in one selected pair of residues containing one representative from each magnitude. Up to simultaneous reversal there are two such orientations.

**If a port can reach ports in both of the other original pairs, the original cubic graph has a five-flow.** The same holds with all paths reversed. Reachability is tested in the entire exterior including the terminal half-edges. The repair changes currents on just one subdivided tripod. In particular, the exterior beyond that tripod can have arbitrarily rigid currents.

This strengthens the [two-tripod restoration theorem](PRESCRIBED-MERGERS-FROM-THREE-CURRENT-LISTS-AT-EACH-INCIDENCE.md). The argument gives the exact exceptions for any one tripod using at most two directed currents per branch.

## The fixed opposite word

Select one port from each original pair and join the selected three by a tripod in the exterior, including their half-edges. Orient its branches from the branching site to the ports and call their original port values $`x_i`$. Put $`t=\sum_i x_i`$. Let $`y_i`$ be the negative of the original paired port value. Conservation on the entire exterior gives $`\sum_i y_i=t`$. Each unselected port will retain its old value.

If the set of currents on branch $`i`$ is $`D_i`$, its attainable port list is $`L_i=\mathbb F_5\setminus(x_i-D_i)`$. Adding the same increment on every edge of a branch leaves each intermediate site's divergence unchanged. One may therefore use any triple $`z_i\in L_i`$ of sum $`t`$. The original claw extends exactly when such a triple also has $`z_i\ne y_i`$ for all three indices. This remains valid when the tree passes through an unselected port owner, since the change leaves its half-edge fixed.

Suppose now that every branch uses at most two directed currents. Thus $`|L_i|\ge3`$. A blocking word $`y`$ must belong to the product of these lists, and all lists must have size three. Indeed otherwise the three lists after excluding $`y_i`$ have sizes at least three, two and two in some order. Their sumset is the whole field by [Cauchy–Davenport](https://web.math.princeton.edu/~nalon/PDFS/anrf3.pdf).

Write the three remaining two-element lists as $`m_i'+\{\pm a_i\}`$. If their step magnitudes differ, two of these lists have a four-element sumset and adding the third gives the whole field. If all three step magnitudes coincide, the resulting sums are precisely
```math
                   \sum_i m_i'+\{a,-a,3a,-3a\}.
```
Exactly the sum of their midpoints is absent. Since $`2m_i'=\sum_{z\in L_i}z-y_i`$, blockage requires and, with the preceding list and step conditions, suffices that
```math
                     3t=\sum_{i=1}^3\sum_{z\in L_i}z.
```

For a two-current branch with directed values $`p_i,q_i`$, its terminal value $`x_i`$ is one of them. The two excluded port values are zero and the difference of $`x_i`$ from the other one. Hence $`\sum_{z\in L_i}z=p_i+q_i-2x_i`$. Using $`5t=0`$, the displayed condition simplifies to
```math
                            \sum_{i=1}^3(p_i+q_i)=0.
```
Violation of this equality alone restores the claw, however inflexible the remaining three ports are.

There are at most two blocking opposite words even when the equality holds. To see this, write each $`L_i=n_i+\{0,\pm h_i\}`$. Its sum is $`3n_i`$, so blockage requires $`t=\sum n_i`$. Removing the center leaves a pair of difference $`\pm2h_i`$, while removing either extreme leaves difference $`\pm h_i`$. If all $`h_i`$ have the same magnitude, the choices must all be central or all be extreme. Three signed copies of $`h_i`$ cannot sum to zero in the field, so the centers give the unique blocking word. Otherwise the two equal step magnitudes and the remaining step magnitude differ by a factor of two up to sign. Common remaining differences and zero total deviation now require the two equal-step coordinates to take opposite deviations and the third its center. These are exactly two words. Each description automatically preserves the required sum.

## Directed reachability excludes the equality

From a port reaching two others, take a directed tree rooted at the entering port and containing the two leaving ports. Its shared initial path and its two branches after their last common site give a tripod. The two preferred directed residues can be written uniquely as $`\{a,2a\}`$, and two outgoing and one incoming arc force the values $`a,a,2a`$ in their respective forward directions. Along every directed path, successive values are different because the unused third incidence at each intermediate cubic site is nonzero. Thus on each of the two outgoing arms the signed values are among $`a,2a`$, while on the arm traversed back to the entering port they are among $`-2a,-a`$.

A constant arm leaves four choices and already gives the extension. Otherwise the sum of the three two-current pairs is
```math
                       (a+2a)+(a+2a)+(-2a-a)=3a\ne0.
```
The fixed opposite word therefore extends. Each of the three original spokes gets the nonzero sum on its original pair. Their total is zero, as required at the original center.

## A separation inside every exterior row of a counterexample

For an exterior site $`v`$ let $`I(v)`$ denote the original pairs containing a terminal port from which $`v`$ is reachable, and let $`O(v)`$ denote the pairs containing a port reachable from $`v`$. If both are nonempty, failure of the original claw implies
```math
                             |I(v)\cup O(v)|\le2.
```
Indeed when their union contains all three pairs, one can take either one entering port and two leaving ports of the other pairs, or two entering ports and one leaving port of the third. The paths through $`v`$ give the required reachability even if they share edges.

Consequently all directed paths carrying terminal current from one pair to a different pair occupy three pairwise vertex-disjoint sets, indexed by the unordered two pairs at their ends. Two paths associated to different such sets meeting even once would restore the original graph. This conclusion holds for both magnitude orientations and every exterior row. Take each set to consist of all sites reachable from one of its groups and reaching the other, in either order. These sets are invariant within any signed vertex-magnitude class, since reversing a directed alternating cycle preserves reachability. Moreover each site in a set has both an incoming and an outgoing arc. At that same site the other magnitude convention makes all three incidences point together, since it reverses exactly the incidences of one magnitude, up to reversing everything. Thus the three sets for the first orientation are also disjoint from the three sets for the second. [Directed cut invariance for matching changes](PRESCRIBED-MERGERS-FROM-THREE-CURRENT-LISTS-AT-EACH-INCIDENCE.md#the-reachability-tests-survive-every-internal-matching-switch).

## One isolated sibling pair in the entire exterior

Call a terminal path admissible here if in one traversal its edge currents use at most two distinct residues. This includes directed paths in both magnitude conventions, and paths using just the two signs of a single magnitude. For any exterior row of a graph with no five-flow, form a simple graph on the three original sibling groups, joining two groups when any such path links them. **This graph has at most one edge.** Thus one of the three groups is isolated simultaneously for all these paths throughout the exterior.

The three original pair sums have total zero. If just one is zero, any admissible path joining it to another group restores the claw. Adding a common increment along the path preserves all interior divergences. Among the four nonzero increments at most two are forbidden by its old edge values and one more by the originally nonzero pair at the other end. The third pair is unchanged. This proves the claim in this case.

The remaining failed rows have all three pair sums zero. Suppose two admissible paths belong to different unordered group pairs. If they have disjoint edges, change the first by any permissible nonzero increment, and the second by a permissible nonzero increment avoiding cancellation at the shared group. At least two nonzero options are available on each path. The groups incident to only one change now have nonzero sum as well.

For intersecting paths there are three possibilities intrinsic to the current. A two-magnitude path is directed in one of the two conventions, up to reversing its traversal. If both use two magnitudes, the sites on each path are transit sites in its convention. Different conventions have disjoint transit sites. In the same convention a site common to paths belonging to distinct pairs of groups violates the reachability bound just proved. If both paths each use a single magnitude, the subgraph on a single magnitude has maximum degree two, and an internal site of a terminal-to-terminal path on it has that repeated magnitude. Thus distinct such paths that meet must be in the same component with the same terminal ends, contrary to their different group pairs.

Finally suppose a mixed path meets a single-magnitude path. Follow the mixed path from its terminal whose group is absent from the second path and stop at the first common site. This initial segment together with both arms of the single-magnitude path forms a tripod on a transversal. At its center the two single-magnitude incidences have the same outward current $`a`$ and the incoming arm has outward current $`-2a`$. If any arm is constant the original closure extends immediately. Otherwise the two single-magnitude arms each have current set $`\{a,-a\}`$. The mixed arm has $`\{-2a,-a\}`$: the positive orientation at a transit site has preferred values $`a,2a`$ up to reversal. The sum of the three pairs of arm values is $`-3a\ne0`$. The one-tripod test restores the prescribed claw. This completes the proof of isolation.

In particular all mixed paths together realize at most one group pair throughout an entire fixed signed vertex-magnitude class, by reachability invariance. If such a mixed path exists, a single-magnitude path for any different group pair, even in another matching of that class, would restore the claw by combining it with a mixed path in its own row. If every mixed route is absent, the identity of the isolated group for single-magnitude paths may depend on the matching.

## A common directed cut for paths admitting the same side input

A joining path may also use three distinct directed currents. Suppose the third sibling pair has sum zero, so the other pair sums are $`b,-b`$ in that order. Take any path $`P`$ from a port of the first pair to a port of the second, measured in this traversal. Define
```math
               A(P)=\mathbb F_5\setminus\bigl(\{-f_e:e\in P\}\cup\{b\}\bigr).
```
Every shift in $`A(P)`$ preserves all of $`P`$ and makes both endpoint pair sums nonzero. This set can include zero when those two pairs already have nonzero sums.

For fixed $`c\ne0`$ let $`D_c`$ contain each traversal on which adding $`c`$ preserves the edge's nonzero current. If $`c=k-h`$ for $`h,k\in A(P)`$, a directed path in $`D_c`$ from either third-group port to $`P`$ restores the original claw. Stop at the first site of $`P`$ reached, add $`c`$ along the joining path, and use $`h`$ before this site and $`k`$ after it on $`P`$. The added incoming current is $`h+c=k`$, the first two pair sums become $`b-h,k-b`$, and the third is $`-c`$. These are all nonzero, with total zero. The proof is an open-path application of [transfer along two arcs of a circuit](ROUTING-FIVE-FLOW-REPAIRS-THROUGH-CYCLES.md#exact-transfer-through-one-cycle).

Consequently if the original graph has no five-flow, the **whole union** of the paths $`P`$ for which $`c\in A(P)-A(P)`$ avoids the vertex set reachable from the third pair in $`D_c`$. The difference set is symmetric and $`D_{-c}`$ reverses $`D_c`$, so the union also avoids the sites that can reach the third pair. The same two reachability sets work for arbitrarily many intersecting paths at once. Across an outgoing edge of the forward reachable set the directed current must be exactly $`-c`$, since every other value allows traversal. The reverse set has the opposite signed boundary. Here ports are terminal leaves, so their incident half-edges participate in the cut test.

In a row with all three pair sums zero, consider a path between the first two groups that uses exactly two signed values. Its two permissible nonzero shifts differ by the repeated magnitude of its interior sites, up to sign. Indeed $`\{a,-a\}`$ leaves the shifts $`\{2a,-2a\}`$, with difference $`\pm a`$ in the field. A mixed pair can be written as $`\{a,2a\}`$, with the two nonzero shifts again $`a,2a`$ and interior repeated magnitude $`\{a,-a\}`$. Thus once such a path exists, any path from the third group to it omitting just one of the appropriately signed repeated-magnitude values gives a repair. This suffices even when the joining path uses the other three residues.

An exterior row exists at every claw of a smallest counterexample by deletion of a claw edge and minimality. The argument does not force the reachability condition to hold for one of those rows. The [finite-field verifier](verify_incidence_lists_at_prescribed_mergers.py) checks the blocking words against direct enumeration of attainable terminal triples and tests the original prescribed merger with arbitrary fixed opposite values.

## How many repeated magnitudes must change

Isolation need not reveal a small physical cut, even if it holds for every matching of many nearby vertex-magnitude partitions. Here the distance between two assignments of the repeated magnitudes counts the sites where they differ. One may minimize the distance over globally exchanging the two magnitude labels.

For any starting partition and any candidate pair of port owners, give sites of one magnitude cost zero and the other sites cost one. Take the minimum vertex cost of a path between the owners, and repeat with the costs exchanged. The smaller distance is the exact number of type changes needed to create a **topologically homogeneous** path, with no current conditions. It is a lower bound for producing an admissible physical path, because every interior site on such a path between free ports must have the same repeated magnitude. In this count the two owners are both interior sites of the port-to-port path. In particular if every original homogeneous component has at most $`D`$ sites, a new homogeneous path after $`t`$ changes has at most $`D(t+1)+t`$ sites: the changed sites split its unchanged portion into at most $`t+1`$ runs.

Apply this bound to the [existing bipartite cover construction](TWO-CHARGE-QUOTIENTS-CAN-BLOCK-EVERY-MARKED-PAIR.md#the-finite-bipartite-base). In its original full row the components of one magnitude type are isolated sites, central edges, or paths on four sites. The other type has only isolated sites and single edges. These size bounds lift to every cover since each component in the base is a tree. The cited construction provides arbitrarily large cubic covers with prescribed girth and cyclic edge connectivity.

First, on an intact cover $`Y`$ of girth $`g\ge8`$, **every single claw** has an exterior with no admissible path between two of its six ports in this row. Distinct owners are at distance at least $`g-4`$ after the claw is removed. Their path would contain at least $`g-3>4`$ sites of one type. If a different physical row has an admissible terminal linkage at some claw, there must be a type change among the first five sites from an owner. This puts a changed site within distance six of the original claw center. A ball of radius six in a cubic graph has at most 190 sites, so linkages at $`k`$ centers require at least $`k/190`$ type changes.

Such linkages really can be obtained at all centers. Choose a perfect matching of the cubic bipartite graph, orient reference edges from black to white, and assign $`-2`$ on the matching and $`1`$ elsewhere. Orient by the resulting positive currents of one or two. At each claw the punctured exterior is an ordinary integral flow with sources and sinks at its ports. Decompose it into directed terminal paths of unit weight and cycles. Each original sibling pair has nonzero signed total, the value of its original spoke. It must have a path to or from a different group, so the three-group terminal linkage graph is connected. The two full rows therefore exhibit a linear cost for changing from the first partition to one with linkage certificates at every claw.

There is a stronger separation for a **private row with a fixed six-port boundary**. Use the same cover construction with just one zero edge. Choose two distant lifts of the same central base edge, subdivide them at $`u,v`$, and join these sites by the new edge with current zero. Take the claw centered at $`u`$. Its third sibling group consists of the two ports formerly incident to $`v`$; the other four are at the patch of $`u`$. Both new subdivision sites were removed, so the size-four bound still holds on all exterior sites. If the two central edges were at distance $`d`$ in $`Y`$ (minimum distance between their ends), each owner in the third group is at distance at least $`d-1`$ from each near-group owner in the claw exterior. Any admissible path from the third group to another therefore needs at least $`(d-4)/5`$ type changes. Since a fixed base edge has $`|V(Y)|/120`$ disjoint lifts, the cubic ball bound allows $`d\ge\log_2|V(Y)|-O(1)`$. The marking preserves any prescribed girth and cyclic connectivity for sufficiently large initial girth and separation, as shown in the [cover construction](TWO-CHARGE-QUOTIENTS-CAN-BLOCK-EVERY-MARKED-PAIR.md#girth-cyclic-connectivity-and-arbitrary-actual-restoration).

For an actual second private row on the same graph, choose a perfect matching of the base containing the selected central edge, possible by the one-factorization of a regular bipartite graph. Lift its signed integral one-and-two flow and choose the overall sign to agree with the original row at one end of that base edge. At each of its ends both rows now have the same two unit slots and the same heavy slot, including signs. This agreement holds on all corresponding lifts. Subdivide and again give $`uv`$ value zero. The four unit port currents at the near patch and the two heavy port currents at the far patch are identical to those of the first private row. Away from $`uv`$ this is a positive integral circulation on a connected graph and hence its orientation is strongly connected. A directed path from $`v`$ to $`u`$ goes through the exterior from the third group to a different group, upon stopping at its first near-patch neighbor of $`u`$. This two-current path repairs the private row. Thus neither the six prescribed currents nor high cyclic connectivity bound the type distance needed to see the repair. These flowable graphs leave open whether some different partition always works on a genuine minimum counterexample.
