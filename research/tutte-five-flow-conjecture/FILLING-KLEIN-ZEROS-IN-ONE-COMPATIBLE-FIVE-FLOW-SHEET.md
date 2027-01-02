# Filling Klein zeros in one compatible five-flow sheet

Let $`F`$ be a cyclically oriented spanning 2-factor of a finite cubic graph, $`M`$ its complementary matching, and $`K=(\mathbf 1_Z,\mathbf 1_W)`$ a Klein-group flow nonzero on $`M`$. Thus $`Z,W`$ are spanning even subgraphs, with isolated vertices allowed. Write $`B`$ for the physical zero edges of $`K`$. These lie in $`F`$ and form a matching. We construct the marks, phases and auxiliary circulation of the [four-sheet construction](FOUR-COMPATIBLE-SECTIONS-AND-THEIR-MATCHING-SAFE-SUMS.md) so that a single distinguished five-flow sheet has at most $`\lfloor 3|B|/4\rfloor`$ zeros, all in $`B`$. With arbitrary nonnegative edge costs it retains at most three quarters of the original zero cost. If $`B`$ consists of one edge, the construction always gives a nowhere-zero five-flow.

## A partition of the original zeros

Orient the circuits of $`Z`$ arbitrarily, giving the unit circulation $`g`$. Use the marks and factor centers

```math
 U=M\setminus W,\qquad c_e=2+\mathbf 1_W(e)\quad(e\in F).
```

Every mark lies in $`Z`$. The set of high-center factor edges together with the marks is $`M\mathbin\triangle W`$, of odd degree at every vertex. This is exactly the required rule that adjacent centers differ at unmarked vertices and agree at marked ones. Thus the network decomposition gives four compatible physical integer flows $`f_i`$ with the totals for $`g`$, taking factor values $`c_e\pm1`$. Put $`[F]`$ equal to the cyclic unit current on $`F`$ and zero on $`M`$. Reduce the four conserved quantities

```math
                       k_i=f_i+2g+2[F]
```

modulo five. The matching is covered on every sheet. Each occupied factor edge has $`f_i+2g`$ in $`\{0,1,4\}`$, hence stays nonzero after adding two. On an unused edge of $`F\cap W`$ the original factor values are two or four, also safe. The remaining factor edges are exactly $`B`$. Here $`c_e=2`$, and the total ten forces one original value one and three original values three. Thus at each $`e\in B`$ precisely one $`k_i(e)`$ equals three and the other three are zero. This partitions $`B`$ according to its successful sheet. Averaging proves both bounds above and gives an actual sheet restoring any one prescribed member of $`B`$, regardless of $`|B|`$.

In particular, if a bridgeless cubic graph admits a Klein flow with just one zero $`e`$, one may choose $`F`$ containing $`e`$. Indeed another edge incident to an endpoint of $`e`$ belongs to a perfect matching by Petersen's theorem, and that matching avoids $`e`$. For larger zero sets the initial hypothesis requires a factor containing the whole zero set. The [mixed-test correspondence](THE-THREE-SHEET-OBSTRUCTION-ON-ONE-FACTOR-CIRCUIT.md) allows testing or choosing defect supports on the original graph.

The weighted factor three quarters is sharp for fixed auxiliary data and the specified shifts, even with the choice of decomposition free. Use the [54-vertex two-bank construction](EVERY-FOUR-SHEET-DECOMPOSITION-CAN-MISS-AT-FIXED-DATA.md). Its given marks and centers have the present form: with $`J`$ consisting of the marks and the high-center factor edges, take $`W=M\mathbin\triangle J`$, an even subgraph. Give weight one to the factor edge leaving position three on each of the four right-bank pentagons, and zero elsewhere. These four edges have $`g_e=0`$ and center two. The preceding fixed factor edge has value three, and the outgoing mark takes $`2z_j`$ with $`z_j`$ the activation bit. Each weighted factor edge therefore takes $`3-2z_j`$. Conservation in the two banks forces each sheet to activate exactly one of the four marks. Every sheet of every decomposition retains exactly three of the four units of zero cost.

## Exact capacity witnesses at fixed auxiliary data

The same construction has an exact test for one named sheet restoring all the zeros in $`B`$. Use the binary physical-flow coordinates $`x_e`$ of (FS1), and write $`X_e`$ for their total over the four sheets. One sheet has the integral network bounds $`\max(0,X_e-3)\le x_e\le\min(1,X_e)`$. Every integral point extends to a compatible four-tuple by decomposing the residual integral threefold total. Delete the coordinates fixed by their totals. Their edges are exactly those on the factor for which $`(2c_e-5)g_e=-1`$. They form a matching: at a site having both factor edges occupied, the matching edge is absent from $`Z`$, the signs of the two centers are opposite, and $`g`$ has the same direction on the two cyclic edges.

On the remaining graph each variable ranges from zero to one. Reverse the coordinate on each pinned edge $`e\in B`$, replacing $`x_e`$ by $`1-x_e`$ and reversing its arc, so the required rare value is one. Adjust the integral demands accordingly. The point $`\bar x=X/4`$ in the new coordinates has value $`1/4`$ on the pins and lies between $`1/4`$ and $`3/4`$ on every other remaining edge. Pin the chosen edges to one and test circulation feasibility on the others. A minimum-cost flow maximizing the total weight of pins taking value one also finds the best compatible sheet for these particular additions around the factor.

If fixing the pins fails, there is a bond in one connected component of the remaining graph with $`k\ge2`$ crossing pins and total width at most $`4k-4`$. To see this, use a failed directed cut inequality for the prescribed integral demands and bounds. A connected violated shore can be chosen by additivity over its connected components. If its complement has several components, the complementary cut excess is their sum, so one violated component on the other side suffices. Its complement stays connected through the first shore. On this bond each outgoing pin raises the net outflow of $`\bar x`$ by $`3/4`$ and each incoming pin lowers it by $`3/4`$. Pick the sign of the violated inequality so its positive contribution is an increase in net outflow. Every unpinned crossing edge can compensate by at least $`1/4`$ in the required direction. The shortage is an integer because it is the difference between an integral demand and an extremal integral cut value. Consequently there are at most $`3k-4`$ unpinned crossing edges. Each individual pin is attained in some sheet, so at least two must cross the failed cut. This bound measures width **after deleting the fixed edges**.

For two incompatible pins pick a reference sheet taking neither rare value. Reorient each flexible edge toward its opposite endpoint choice, so changes from the reference are zero-one circulations. A violated bond must have both prescribed arcs directed out and just one returning arc, because each pin alone lies on a directed cycle. The difference from the reference toward the four-sheet mean, multiplied by four, is a circulation taking values one, two or three on every arc. Both pin arcs have weight one. Thus the whole crossing profile is either two outgoing units against a single arc of weight two, or three outgoing units against a single arc of weight three. In particular every two-pin failure is exposed on three or four flexible physical edges.

This yields a physical restriction when the auxiliary orientation can change. Suppose $`G`$ is connected and both the data for $`g`$ and for $`-g`$ fail at the same two zeros. Their sets of deleted fixed edges partition $`F\cap Z`$. For each choice take the three- or four-edge flexible bond above, with its positive shore containing the two heads of the pinned factor arcs and excluding their tails: the rare change decreases the factor current. Extend it to a bond of $`G`$ by adding each other flexible component whole to one of the two shores. Such an extension exists by contracting the two connected banks and all other components and growing a spanning forest rooted at those two banks.

Call the two resulting shores $`S,T`$. The edges between opposite cells of the partition generated by $`S,T`$ are precisely $`D_*=\delta_G(S)\cap\delta_G(T)`$. Each is flexible in at least one test and each outside $`F\cap Z`$ in both. Therefore

```math
              |D_*|+|D_*\setminus(F\cap Z)|\le 8 .
```

The two given zeros lie between $`S\cap T`$ and the complement of $`S\cup T`$ and count twice each. In particular there are at most six physical edges between opposite cells in total. If the two bonds coincide this gives a physical cut of width at most six. The proof also applies if the orientation of $`Z`$ is fixed and one replaces $`W`$ by $`W\mathbin\triangle Z`$, which gives the same Klein zeros and complements the fixed edges on $`F\cap Z`$.

One can also combine sheet choices on different cycle-matroid blocks of the flexible graph, meaning the edge classes generated by pairs lying on a common circuit. The difference of two full sheets is an integral circulation supported on the flexible edges. Its restriction to each block still conserves, by decomposition into directed cycles. Thus independently permuting the four labels on each block gives another compatible decomposition, with all edge totals preserved. If every block contains at most one pin, a common sheet restores all of them. More generally the best restored weight is at least the sum, over the blocks, of the largest of the four local successful weights.

## Choosing both orientations by 2-SAT

There is a direct positive test which varies $`g`$ as well as the selected sheet. Set $`Y=F\mathbin\triangle W`$ and orient its circuits to obtain a unit circulation $`v`$. Take the integer sheet $`f=2[F]+v`$. It has magnitude one on lights, vanishes on marks, takes values one or three off $`W`$ along the factor and is two on $`F\cap W`$. For joint compatibility with the aggregate it suffices and is necessary to forbid

```math
       (v_e,g_e)=(-1,1)\qquad(e\in F\cap Z\setminus W)
```

with directions read in the factor orientation. These are exactly the occupied low-center edges where the total forces three on all sheets but $`f`$ would take one. At occupied high-center edges the choice two is always allowed. The matching bounds hold for either direction of $`g`$ even at marks, since $`f=0`$ there. Ordinary integer conservation of $`f`$ and the integral extension of the other three sheets now give full compatibility. On a true zero edge the desired value of $`f`$ is one, so require $`v_e=-1`$ there.

Introduce a Boolean direction for each circuit of $`Y`$ and each circuit of $`Z`$. The true zeros impose unary clauses and each forbidden physical pair imposes a binary clause. Hence a single linear-size 2-SAT instance decides whether this particular integer-sheet construction gives a nowhere-zero named flow $`f+2g+2[F]`$ for the given Klein coordinates. It also returns both actual orientations and the extendible integer section. An inconsistent choice of coordinates or this specified form of $`f`$ does not exclude other compatible sheets.

For example, form the bipartite multigraph on these circuit variables with one edge per forbidden physical pair. A tree component with at most one pinned variable, all of whose pins prescribe the same direction, can always be solved by rooting it at that variable and choosing each child's direction after its parent's. A component with no pins and at most one cycle can also be solved: orient the cycle cyclically, make the forbidden value at the head of each edge false, and extend on the attached trees. This applies to parallel edges forming a two-cycle. These sufficient conditions allow arbitrarily many physically separated defects.

The [exact checker](verify_filling_klein_zeros.py) compares the binary-flow bound and the orientation test with direct integer sheets on the Petersen graph. It includes successes with several original zeros and a single-zero example where the general construction works even though the prescribed form $`2[F]+v`$ fails. The construction concerns actual five-flows on the original cubic graph. Establishing a successful selection on every bridgeless cubic graph remains open.
