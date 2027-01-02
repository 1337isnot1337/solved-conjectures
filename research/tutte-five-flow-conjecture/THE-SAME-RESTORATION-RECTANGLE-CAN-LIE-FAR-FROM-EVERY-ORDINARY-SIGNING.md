# The same restoration rectangle can lie far from every ordinary signing

Fix integers $`g,w\ge3`$. There are arbitrarily large simple cubic graphs $`K`$ with two edges $`f,g_0`$ at distance growing linearly in $`n=|V(K)|`$ such that both $`K`$ and its double-subdivision augmentation $`G(f,g_0)`$ have girth at least $`g`$, cyclic edge connectivity greater than $`w`$, and a nowhere-zero five-flow. There is a constant $`c>0`$ depending only on the two prescribed bounds with these properties.

* At least $`2^{cn}`$ bisections occur on the old sites of actual normalized five-flows of $`G(f,g_0)`$. Each differs on at least $`cn`$ sites from **every** bisection of an ordinary five-flow of $`K`$.
* All these bisections have the **same** two canonical minimizing banks $`I,R`$, both of bounded order depending only on the prescribed bounds. Their complete normalized restoration-count matrices on all ordered pairs of old edges are positive multiples of one rank-one matrix.

Consequently a bounded number of exchanges from the entire set of ordinary signings can miss exponentially many actual contributions to one and the same restoration rectangle. The conclusion concerns the signings contributing to the count. It does not require every possible proof of positivity for that pair to use one of those signings. [All signing sectors for an edge restoration](ALL-SIGNING-SECTORS-FOR-RESTORING-AN-EDGE-BETWEEN-TWO-SUBDIVISIONS.md).

## A cell with forced total current

Take the triangular prism with oriented edges in the order
```math
 01,\ 12,\ 20,\ 34,\ 45,\ 53,\ 03,\ 14,\ 25.
```
Remove $`01`$. Currents enter the cell through a wire ending at $`1`$ and leave it through a wire starting at $`0`$. Odd representatives of unit residues are $`-3,-1,1,3`$, and the vertex sign is the ordinary integer divergence divided by five. In the displayed edge order, including the missing through-current as the first entry, two full rows with through-current one are
```math
 (1,-3,3,3,-3,1,-3,-1,-1),\qquad
 (1,3,-3,3,1,-3,1,3,1).
```
Their sets of positive sites are respectively $`\{2,3,5\}`$ and $`\{0,1,3\}`$. Every statement about these rows still holds after pulling them back to a cell covering with $`M`$ sheets. The port matchings on the left and right may be arbitrary.

In any ordinary flow keeping the first signing throughout the cell, each right-facing current is at most one since $`0`$ is negative. On the fibers of $`S=\{0,2,3,5\}`$ the required total divergence is $`10M`$. Three internal edge fibers cross there and can carry at most $`9M`$ outward, forcing at least $`M`$ through the right ports. The total is exactly $`M`$. The second row is obtained by reflecting the two ends and negating signs. Thus the same argument bounds the total at the left ports; the cell is balanced so the two totals agree as integers. For later use, the analogous lower-bound shore containing $`0`$ for the second row is $`S=\{0,3\}`$. In either displayed row each of the three internal edge fibers leaving its specified $`S`$ carries exactly $`+3`$. Negating a row and its signing forces total $`-M`$.

## A ring with two transitions

Take $`2m`$ such cells, each with $`M\equiv1\pmod5`$ sheets. Match the right ports of each to the left ports of its successor, cyclically. Plant a positive through-current row throughout the first $`m`$ cells (region $`A`$) and a negative one throughout the other $`m`$ (region $`B`$). Each cell independently uses either template with the appropriate sign.

In each of the two transitions leave one wire designated. Subdivide every other wire there, partition its $`M-1`$ subdivision sites into groups of five, and join each group as five spokes to a cubic tree with three internal sites. This gives the native cubic graph $`K`$. Its number of vertices is $`12mM+16(M-1)/5`$. Call the designated wire at the $`B`$-to-$`A`$ transition $`f`$, and the other $`g_0`$.

On each half of a subdivided wire use the through-current belonging to its adjacent cell. On the $`A`$-to-$`B`$ transition, the two outward currents of a subdivision site are both minus one. Its third current must be $`+2`$. The opposite transition has third current $`-2`$. Five equal nonzero currents extend across the small tree: its two internal edges carry twice a spoke current up to sign. In the augmentation the two outstanding currents are supplied by the wire joining the newly designated middle sites. It carries $`+3`$ from the middle of $`f`$ to that of $`g_0`$. Thus every one of the $`2^{2m}`$ choices is an actual normalized row, with a distinct bisection of the old sites.

In every ordinary flow on $`K`$ the total current through every interface has the same residue modulo five. This follows by summing conservation in a cell, or across a transition including all its five-spoke trees. An intact planted signing in an $`A`$ cell forces the residue $`M`$, and an intact one in a $`B`$ cell forces $`-M`$. These differ modulo five. At least one site changes in each of the $`m`$ cells of one entire region, even when the ordinary signing is chosen freely.

To witness an ordinary flow itself, use a positive through-current row in $`A`$. In $`B`$ replace the planted templates by the flexible row
```math
 (-1,1,-3,1,-1,3,3,3,-1).
```
Follow one sheet trace across $`B`$, entering each cell at $`1`$, taking $`12,20`$ and leaving at $`0`$. Select its two transition wires as the designated pair above. Add two along this directed trace, including its wires between successive $`B`$ cells. The two internal residues change from $`1,2`$ to $`3,4`$, and the through-current from minus one to one. The designated seams now carry one throughout without subdivision, while all five-spoke trees retain their nonzero currents. This gives the promised ordinary native row.

## The shared matrix

At the $`A`$-to-$`B`$ transition take the indicated $`S`$ in the last $`A`$ cell and the complement of the indicated $`S`$ in the first $`B`$ cell. Include all native subdivision and tree sites of this transition. Call the resulting old shore $`L`$. The entire native boundary consists of six edge fibers with outward current $`+3`$. In the augmented graph include also the new middle of $`g_0`$, of sign minus one. Its additional boundary wire carries minus three outward. Consequently $`5\chi(L)=18M+2`$, giving $`p_\chi(L)=-1`$ for the native slack $`p_\chi(X)=(3|\delta X|-5\chi(X))/2`$. The opposite transition gives a local shore $`L'`$ with $`p_{-\chi}(L')=-1`$. The normalized augmented row guarantees that old slack never goes below minus one.

Fix the four templates beside the two transitions and vary the other $`2m-4`$ independently. All signs on the two displayed shores are now fixed. The canonical smallest minimizer $`I`$ is the intersection of the minimizers contained in $`L`$: intersecting any global minimizer with $`L`$ preserves the minimum by submodularity. Hence $`I`$ is identical for every choice. Likewise $`R`$, the smallest minimizer for $`-\chi`$, is determined inside $`L'`$. Each displayed shore has at most $`12M+8(M-1)/5`$ native sites.

For every pair in $`E(K[R])\times E(K[I])`$, the currents on all edges leaving $`I`$ and all edges entering $`R`$ are fixed at three. The new wire is normalized. The internal counts on $`I`$ and $`R`$ depend only on the respective mark and the signs there. All other native edges contribute a third scalar factor independent of both marks, positive by existence of the planted flow. Outside the rectangle all counts vanish by the all-signing theorem. This proves the assertion about proportional **counts**, as well as the common support.

## Fixed channel count at prescribed girth and cyclic connectivity

Here is a choice of $`M`$ independent of the ring length. We give details since increasing $`M`$ with $`m`$ would lose the asserted linear distance. Set $`D=7w`$, $`b=3D+2`$ and $`C=6(b+w)`$. In a random $`M`$-cover of the open prism, identify sheets along a spanning tree. The three remaining edges give independent uniform permutations on the sheet set. In the graph obtained by contracting the tree fibers, a fixed $`t`$-set with boundary at most $`D`$ must satisfy $`|\pi(T)\setminus T|\le D`$ for each permutation. For one permutation its probability is at most $`(D+1)M^{2D}/\binom Mt`$, by counting the possible images. A union bound over the three independent permutations and all sets of sizes $`b\le t\le M/2`$ bounds the failure probability by
```math
       \frac{M(D+1)^3 M^{6D}}{\binom Mb^2}=o(1).
```
Connectivity also holds with probability tending to one: an invariant set of size $`1\le t\le M/2`$ has total union bound $`\sum_t\binom Mt^{-2}=o(1)`$. For any fixed target girth $`H`$, the event that the covering cell has girth at least $`H`$ has probability bounded away from zero. It is enough to avoid short cycles in the random cover of the closed prism before removing the marked fiber. The random-cover short cycle theorem applies along $`M\equiv1\pmod5`$ as well. [Greenhill, Janson and Ruciński, Lemma 5.1](https://arxiv.org/pdf/0907.0958#page=18).

Choose such a cell. For a cut of width at most $`w`$ within it, at most $`w`$ spanning-tree fibers are divided. Round each to one side. The quotient boundary is at most $`w+6w=D`$, as a tree fiber has six incidences outside its tree. A minority side of the original cut therefore contains at most $`C`$ sites.

Use $`2m`$ copies of this cell. The matchings between adjacent cells and those attaching the five-spoke trees can all be chosen to preserve girth at least $`H`$. The following elementary completion suffices in each pool, whose size is $`M`$ or $`M-1`$. Join free stubs at distance at least $`H`$ until no such pair is available. If free stubs remain, select a free pair $`p,q`$. There are only boundedly many free stubs on the opposite side, all within distance $`H`$ of $`p`$, by maximum degree three. Choose an existing paired edge $`ab`$ of the same pool far from both $`p,q`$, possible for $`M`$ sufficiently large depending only on $`H`$. Replace $`ab`$ by $`pb,aq`$. A short new cycle using just one new edge contradicts the distance condition. One using both needs either an old path between the two far regions, or an old $`a,b`$ path of length at least $`H-1`$ after removal. Repeat until the pool is filled. At a transition, select the designated trace after the intercell matchings are installed, then subdivide the other wires and apply this completion to the tree spokes.

For a cut of width at most $`w`$ in $`K`$, neighboring cells must have the same majority side: otherwise at least $`M-2C>w`$ of the distinct connecting paths cross it. At most $`w`$ cells split, since each cell is connected. The global minority contains at most $`wC`$ old cell sites. Every additional native site is within three edges of a cell site. A minority site is therefore within three edges of a minority cell site or of an endpoint of the physical cut. A radius-three ball in a cubic graph contains at most 22 sites. The minority has order at most $`22(wC+2w)`$. Choose $`H>\max\{g,w+4,22(wC+2w)\}`$. This makes the minority acyclic.

The two transition edges grow apart with $`m`$ since a path between them must traverse one of the two regions of $`m`$ cells. Thus $`G(f,g_0)`$ also has girth at least $`\max\{g,w+4\}`$ for all sufficiently large $`m`$. A cut of width at most $`w`$ there restricts on old vertices to a cut of $`K`$ of width at most $`w`$. One old shore is a forest, hence empty or of order at most $`w-2`$ by cubicity. Adding at most the two new sites leaves that shore acyclic by girth. This finishes the construction.

The [exact replay](verify_distant_signing_sectors.py) checks every prism flow, the distance to the entire native set by composition for 256 eight-cell single-channel sectors, and explicit normalized and native flows at one, six and eleven channels. In the single-channel test the minimum Hamming distance over all ordinary signings is exactly $`2m`$ for every template word. The high-girth choice of the fixed cell and matchings is the existence argument above.
