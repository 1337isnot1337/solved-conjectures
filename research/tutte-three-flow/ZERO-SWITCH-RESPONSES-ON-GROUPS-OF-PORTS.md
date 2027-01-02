# Zero-switch responses on groups of ports

Let $`H`$ be bipartite and quintic counting its labelled ports. Partition the ports into $`k`$ nonempty groups, attach each group's ports to a single auxiliary vertex, and call these vertices hubs. Permit disconnected interiors and repeated physical owners. Let $`\ell`$ be the smallest physical edge cut of this augmented graph separating two hubs. At any hub prescribe the sum modulo three of its incident unit currents, with total sum zero modulo three. Directions of the individual incidences at a hub are free.

**Every such prescription is realized with zero switches** if there are two hubs and $`\ell\ge3`$, three hubs and $`\ell\ge6`$, or four hubs and $`\ell\ge8`$. Thus a chain or a junction subject to these hypotheses transmits every prescribed aggregate current without consuming a neutral pair, independently of its order or of how its small cuts cross. The individual signs of a fixed fine prescription require additional tests.

## The integral range of net selected currents

Select degree exactly one at every ordinary vertex, directing selected incidences from class $`A`$ towards class $`B`$ and the rest in reverse. Write $`n_i=p_{Ai}-p_{Bi}`$ for the excess of $`A`$ ports at hub $`i`$, and $`t_i`$ for the number of selected $`A`$ ports there minus the number of selected $`B`$ ports. The net physical current into hub $`i`$ is $`2t_i-n_i`$. Its prescribed residue therefore specifies $`t_i\bmod 3`$. Their required integer total is $`t(V)=|A|-|B|=\sum_i n_i/5`$, compatible with the specified residues since $`\sum_i n_i=5(|A|-|B|)`$.

Orient ordinary links from $`A`$ to $`B`$, port links from $`A`$ to a hub or from a hub to $`B`$. A variable between zero and one on each directed link has divergence one at $`A`$ and minus one at $`B`$. At each hub the divergence is $`-t_i`$. The constant fractional choice $`1/5`$ gives $`t_i^0=n_i/5`$. For a subset $`D`$ of hubs define
```math
 f(D)=\min_{X:\ X\cap V=D}
     \bigl(|A\cap X|-|B\cap X|+c^-(X)\bigr),                       \tag{HG1}
```
where $`V`$ is the entire hub set and $`c^-`$ counts links entering the shore. Summing divergences shows $`t(D)\le f(D)`$. Conversely these inequalities, including the stipulated total, give all the necessary and sufficient directed cut inequalities for a feasible transshipment. With integral $`t`$ the unit capacities and integer demands give an integral selection. The function $`f`$ is integral and submodular: apply directed cut submodularity and modularity of the ordinary vertex term to minimizing shores, then minimize on the intersection and union. At the fractional choice the slack on a shore is $`(4c^-(X)+c^+(X))/5`$. Thus for every nonempty proper $`D`$,
```math
 f(D)\ \ge\ t^0(D)+\ell/5.                                         \tag{HG2}
```

With two hubs the attainable integers at one form an interval with integral endpoints, whose length is at least $`2\ell/5`$. At $`\ell\ge3`$ this interval has integer length at least two and contains every residue. With three hubs only individual lower and upper bounds are needed apart from the total. Each interval has length at least $`2\ell/5>2`$ at width six. Rounding each endpoint inward to the prescribed residue loses at most two. The three new upper bounds sum to at least $`t(V)+3(\ell/5-2)>t(V)-3`$. Their total is congruent to $`t(V)`$, hence at least $`t(V)`$. Symmetrically the rounded lower bounds sum to at most $`t(V)`$. The required fixed total is realized in steps of three.

## Why width eight suffices at four hubs

Let $`l_i`$ be the largest integer in the prescribed residue at most $`t_i^0`$. Put $`z_i=5(t_i^0-l_i)\in\{0,\ldots,14\}`$. Compatibility gives $`\sum z_i=15d`$, with $`0\le d<4`$. Seek $`t_i=l_i+3\,1_{i\in D}`$ for a set $`D`$ of size $`d`$. The integral submodular function $`F(X)=f(X)-l(X)`$ satisfies
```math
 F(X)\ge\left\lceil\frac{\sum_{i\in X}z_i+8}{5}\right\rceil
       \qquad(\varnothing\ne X\ne V).                               \tag{HG3}
```
If $`d=0`$ the base choice suffices. If $`d=1`$ choose the largest entry, which is at least four. Every proper subset containing it has $`F\ge3`$. If $`d=3`$ all entries are positive; reverse the signs of the net totals, using the submodular upper function $`f(V\setminus X)-t(V)`$ for $`-t(X)`$. Its four residual entries are $`15-z_i`$ with sum fifteen, so the preceding case applies.

If $`d=2`$ sort the four entries increasingly. The second largest is at least six since their sum is thirty and the largest is at most fourteen. When the largest two sum to at least eighteen choose them. The lower bound (HG3) gives at least three for a set meeting them and at least six for a set containing both. Otherwise the second largest is at most eight, the smallest is at least five, and the largest is at most ten: the sum of the smaller two is at least thirteen, forcing the second largest to be at least seven. Every two-element choice then meets all inequalities except possibly that of the chosen pair itself, since each triple of entries has sum at least twenty. If all six pairs failed, $`F`$ would be at most five on each. Two pairs with a largest entry in common and union omitting a smallest entry instead have sum at least eleven by submodularity: (HG3) gives at least four on the common entry (at least eight) and at least seven on the triple (its omitted entry is at most seven). Some pair succeeds.

## Seven groups in the strictly linked leaves

For a leaf satisfying [the physical linkage bound (WL1)](BOUNDED-INTERFACES-AND-STRICTLY-LINKED-BIPARTITE-PIECES.md), write $`p(D)`$ for the total number of ports in a group subset. Any cut separating hubs $`D`$ from the others has width at least $`\min(p(D),q-p(D))`$. If the ordinary shore carries $`t`$ ports, at least $`|p(D)-t|`$ port links cross, in addition to the internal cut. The assertion follows from (WL1) since $`x\mapsto\min(x,q-x)`$ is 1-Lipschitz. A cut with all ordinary vertices on one side directly gives the same bound.

For arbitrary $`k`$ round up at the $`d`$ largest fractional remainders and down on the others in the preceding construction. The rounding errors have sum zero and range at most three. For a set of size $`j`$ their sum has magnitude at most $`3j(k-j)/k`$ by comparing its mean with the complementary mean. Consequently every prescribed group residue is realized if, for each proper nonempty $`D`$,
```math
  \frac{3j(k-j)}k < 1+\frac{\min(p(D),q-p(D))}{5},
   \qquad j=|D|.                                                     \tag{HG4}
```
Indeed (HG2) with the group-specific bound gives $`t(D)<f(D)+1`$, hence $`t(D)\le f(D)`$ by integrality. In particular (HG4) holds for $`k\le7`$ with at least nine ports in every group, or $`k\le6`$ with at least eight in every group. By symmetry only $`j\le k/2`$ need be tested, and for fixed $`j`$ the left side increases with $`k`$. At $`k=7`$ the three left sides are $`18/7,30/7,36/7`$, below $`1+9j/5`$. At $`k=6`$ they are $`5/2,4,9/2`$, below $`1+8j/5`$. Both conclusions apply to the 66–68-port leaves in the [finite-interface reduction](FINITE-INTERFACES-IN-ALL-THREE-TRIANGLE-PATTERNS.md). They give full aggregate response on these partitions. They leave the unsummed fine signs of such a leaf open.
