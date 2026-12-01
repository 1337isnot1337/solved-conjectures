# Edge rules on labels from ordered branching programs

Consider a vertex label computed by an ordered read-once program of width $w$. The program reads the cube bits in one fixed order. At coordinate $i$, the bit chooses one of two maps $T_i^0,T_i^1$ on a set of $w$ states. The maps can depend arbitrarily on $i$ and can merge states. There is one initial state and an arbitrary label map on the final states. For an edge in direction $i$, a model $M$ can use $i$ and the two endpoint labels, read from the zero endpoint to the one endpoint, to decide retention.

Let $H$ be any square-free subgraph of $Q_n$, and put $\delta=|M\setminus E(H)|/(n2^{n-1})$. Set $a_w=2\cdot4^{-w}$. There are constants $C_w$ with

```math
\frac{|M|}{n2^{n-1}}\le \frac12 + C_w n^{-a_w}+4\delta.
```

In particular, square-free rules of any fixed width have limiting upper density at most one half. The same applies to a fixed number of programs with the same input order, by using their product state space. The constants in the bound can be chosen with $C_w=O(w!+w)$. Thus the estimate also gives a half-density bound for widths at most $(1-\tau)\log_4\log n$ for any fixed $\tau>0$.

The proof extends the [ordered group-product bound](ordered-group-products.md) to noninvertible transitions. It treats long runs of permutation layers directly. In the remaining positions, random restrictions freeze enough collisions to reduce the width. Related width-reduction arguments for branching programs use the same observation about a frozen nonpermutation transition. [Steinke, Vadhan and Wan, Lemma 3.4 and Section 6](https://theoryofcomputing.org/articles/v013a012/v013a012.pdf)

## Runs of permutations

A layer is a permutation layer if both of its maps are permutations of the state set. Suppose a consecutive run of $r$ such layers is free and everything else is fixed. The label on this face is a function of an ordered permutation product, evaluated at the state given by the fixed prefix and followed by the fixed suffix and label map. Any two permutation choices per position can be put in the form used by the group-product bound. For example, write products in word order. Put $P_i=T_1^0\cdots T_i^0$ along the run and $P_0=1$. The product of the first $i$ chosen permutations equals the product of the first $i$ normalized choices, followed by $P_i$. The normalized choice at position $i$ is $1$ for bit zero and $P_{i-1}T_i^1P_i^{-1}$ for bit one.

The final constant factor and the label map can be absorbed into the endpoint rule. The group-product bound for the symmetric group on the states gives density at most $1/2+w!/(2r)+4\delta_F$ on such a face, where $\delta_F$ is the deletion fraction there. Indeed, the prior bound for $H$ has error $3|M\setminus E(H)|+|E(H)\setminus M|$ in edge counts. Passing from $|E(H)|$ to $|M|$ changes it to $4|M\setminus E(H)|$. The same bound applies after averaging the fixed choices outside the run.

For the inductive proof, take $L=\lceil n^{a_w}\rceil$. Set aside the union of all maximal permutation runs of length at least $L$. The weighted contribution per direction from these runs is bounded by $1/2+w!/(2L)$ plus four times their deletion fraction. Each deletion belongs to exactly one direction class.

## Width reduction on the other directions

Fix all bits in the runs set aside, and consider the remaining $m$ directions. A fixed removed run is a permutation product. Absorb it into an adjacent map, or into the initial or final map if at an endpoint. Composing with a permutation preserves whether a map is a permutation. In the remaining ordered program there is no run of $L$ consecutive permutation layers. Removing a maximal permutation run does not connect two smaller permutation runs, since any neighboring layer of the removed run has a nonpermutation choice.

Choose a uniform coordinate $k$-face of the remaining cube, with $k=\lceil n^{1/4}\rceil$, when $m\ge k$. Equivalently choose $k$ free positions uniformly and set the rest to independent fair bits. Use $R=\lceil 4L\log_2(n+1)\rceil$. The probability that two free positions are within $R$ of each other, or a free position is within $R$ of the end, is $O(k^2R/m)$. This follows by a union bound on the pairs of positions and on the final interval of length $R$.

When none of these events occurs, each frozen gap between successive free positions and the frozen suffix after the last free position contains at least $\lfloor(R-1)/L\rfloor$ layers with a nonpermutation choice. Each such layer has probability at least $1/2$ of using a nonpermutation map. One such map is enough for the whole gap's composed map to have image size at most $w-1$. The probability that any of the $k$ gaps or suffixes fails this rank test is at most $k\cdot2^{-\lfloor(R-1)/L\rfloor}$. No rank reduction is required in the prefix before the first free bit, which is completely fixed and gives one initial state.

On a restriction passing every rank test, use the image of each frozen gap as the next layer's state set. Each free bit chooses its own transition followed by the entire frozen gap. The result maps to the gap's image regardless of the earlier state. These state sets have size at most $w-1$, including the final set after the suffix. Padding the sets with unused states and relabeling produces a width $w-1$ ordered program with exactly the original label at every vertex of the restricted face. In particular the edge model and its direction rules restrict without change.

## Completing the induction

For width one the permutation-run bound already applies to all directions. Suppose the result holds for width $w-1$. If $m<n^{1-a_w}$, bounding the density on all remaining directions by one costs an excess of at most $m/(2n)\le n^{-a_w}/2$. Otherwise, for sufficiently large $n$ this part has $m\ge k$. Apply the inductive bound on every good restricted face and bound the density by one on every other face. The mean face density and mean face deletion fraction equal those of the remaining cube, by uniform edge sampling. Conditionally on the previously fixed bits, the density in these directions is therefore at most

```math
\frac12+C_{w-1}k^{-a_{w-1}}+4\delta_{\rm rem}
+O(k^2R/m)+k\cdot 2^{-\lfloor(R-1)/L\rfloor}.
```

Here $k^{-a_{w-1}}\le n^{-a_w}$. For $w\ge2$ we have $a_w\le1/8$, so the gap probability is $O(n^{-1/2+2a_w}\log n)=O(n^{-a_w})$ with an absolute constant. The last term is smaller. Averaging over the fixed choices in the long permutation runs and then weighing by the numbers of directions proves the claimed bound. The absolute constants in the estimates and the uniform range $0<a_w\le1/8$ allow the inductive constants to satisfy $C_w\le C_{w-1}+w!+C$ for absolute $C$, absorbing the finitely many small dimensions into $C$. This gives the stated growth and the consequence for slowly growing widths.

## Repeated reads in an oblivious program

The half-density conclusion also holds for a fixed width $w$ if the list of bits to read can use repetitions and has length at most $D n$ for a fixed $D$. The list and the two maps at each step are arbitrary, with the choice of which bit to read fixed before the program sees the input. More precisely, for every $\epsilon>0$, in sufficiently large dimension the model has density at most $1/2+\epsilon+4\delta$.

First suppose that each bit is read at most $q$ times. Partition coordinates by their number $r$ of reads. For any group with $r\ge1$, fix a reference order on its coordinates. Color a pair of coordinates by the relative order of their $2r$ reads in the program, distinguishing which coordinate is earlier in the reference order. There are at most $\binom{2r}r$ colors. Fix a block size $K\ge3$. Finite Ramsey gives a threshold such that we can greedily partition the group into monochromatic $K$-blocks with fewer than that many coordinates left. For $r=0$ the labels are constant on any face using only unread coordinates, so this group can be handled by the width-one bound.

Consider a monochromatic block. Number the reads of each of its coordinates from $1$ to $r$. For two read numbers $a<b$ there are three possibilities, uniform over distinct coordinates $i<j$ of the block.

- Read number $b$ of $i$ precedes read number $a$ of $j$. Then all reads with numbers $a,b$ are ordered first by coordinate and in increasing reference order.
- Read number $b$ of $j$ precedes read number $a$ of $i$. Then they are ordered first by coordinate and in decreasing reference order.
- Neither of these happens. Then every read numbered $a$ precedes every read numbered $b$, including reads of the same coordinate.

Say two distinct read numbers are grouped if one of the first two alternatives occurs. If $a,c$ are grouped for $a<c$, every pair of read numbers between them is grouped in that same order, by their order within each coordinate. Conversely, if $a,b$ and $b,c$ are grouped for $a<b<c$, they have the same orientation because both fix the order of the reads numbered $b$. Take three distinct coordinates in that orientation. Read number $c$ of the first precedes read number $b$ of the second, which precedes read number $a$ of the third. Homogeneity makes $a,c$ grouped as well. Consequently the read numbers split into contiguous classes. Each class is one forward or backward pass over the block, with all reads of a given coordinate consecutive in that pass. All reads in an earlier class precede all reads in a later class.

Fix the coordinates outside this block. Compose the constant transitions between the reads into adjacent maps, then compose all the reads of a coordinate within each pass into one map selected by that coordinate's bit. There are at most $q$ passes. To compute the same label with one read in reference order per coordinate, store the accumulated transformation of the state set in each pass. In a forward pass append the selected map, while in a backward pass prepend it. At the end compose the completed maps of the passes in their original order and apply the initial state and label map. The resulting read-once program has width at most $(w^w)^q$ and computes exactly the original label on the block face.

Apply the read-once bound with that fixed width on each $K$-block, then average over the bits outside it. Choose $K$ large enough for its error to be less than $\epsilon/2$. The total number of leftover directions is bounded for fixed $w,q,K$, so their density excess is vanishing as $n$ grows. Errors from deletions add over the partition by direction. For the length hypothesis $D n$, set aside the at most $D n/q$ coordinates read more than $q$ times, and fix their bits when applying the preceding argument to the other directions. Their own contribution can exceed half by at most $D/(2q)$ in normalized density. Choosing $q$ sufficiently large proves the claim.

For example, a fixed number of read-once programs with different variable orders can be run consecutively, storing the final state of each. The resulting tuple label still comes from a bounded-width program of linear length.

The reduction uses only the length and width restrictions. In the unrestricted conjecture the endpoint labels need not admit such a representation.

## Separate reset and permutation programs for the directions

Each direction can instead use a private program to decide retention, reading the bits other than its own direction. No common order or shared endpoint labels are required. At each step, the transition is an arbitrary function of at most $b$ input bits, with its query set fixed in advance. A transition is either a constant map or a permutation from a fixed finite abelian group for that selector. The program may revisit its bits indefinitely and has no length bound.

For fixed $b$ and a fixed bound on the group sizes, models of this form that become square-free after deleting an $o(1)$ fraction of all cube edges have limiting upper density at most one half. This includes private two-state selectors, since every map on two states is a constant or a permutation of order at most two. When each step uses at most one bit and the private programs have two states, the model satisfies the quantitative upper bound

```math
\frac12+O(n^{-1/2})+2\delta.
```

### Revealing the most recent reset

For a private program scan backward to determine its last constant transition on a uniform input. At any step we already know some bits. If none of their completions can make the current map constant, skip that step. Otherwise reveal all its yet unknown query bits and test for a constant transition. If it is constant, record its value and stop. Each such test reveals at most $b$ bits. Given the history, whenever a test is made, at least one assignment to those fresh bits makes the map constant. Thus its conditional probability of success is at least $2^{-b}$.

The probability of reaching test number $t$ is at most $(1-2^{-b})^{t-1}$. The expected number of revealed bits is therefore at most $b2^b$. Revealing the bits used on one input fixes the whole scan for every input with their observed values: it fixes the tests performed, each skipped step was impossible under already known values, and any constant map found depends only on its queried bits.

Choose a uniform coordinate $K$-face by taking a uniform vertex $x$ and independently a uniform set of $K$ free directions. Call a free direction good if all the bits revealed by its scan at $x$ are frozen in the face. For any direction $i$ conditioned to be free, the other $K-1$ free directions are uniform among the other $n-1$ bits. They meet the revealed set with probability at most $(K-1)b2^b/(n-1)$, by averaging its size. In a good direction, the last reset and its value, or the fact that there is no reset, are fixed throughout the face. By a union bound the probability that the face has any bad direction is at most $K(K-1)b2^b/(n-1)$.

### Polynomial selectors on the restricted face

After the fixed last reset each step acts as a permutation from that selector's abelian group. Extend its group-valued dependence on its queried bits by the identity on any input patterns for which it is a constant map. These extensions agree with the true steps on the face. The product of the suffix steps is a sum in an abelian group. Groups of bounded order embed in a bounded product of a common cyclic ring. For example, take the modulus to be the least common multiple of all possible orders of cyclic factors and use enough factors to accommodate the largest group. Under this encoding, each step is a vector of functions of at most $b$ bits with values in that ring. Multilinear expansion by inclusion-exclusion gives a polynomial of degree at most $b$ for each function, so their sums also have degree at most $b$. The final Boolean retention test is a function of their values.

The [directional polynomial bound](directional-polynomial-selectors.md) gives density at most $1/2+\epsilon$ on a good face if $K$ is sufficiently large and the model's face is square-free. For any square-free comparison graph $H$, the probability the face contains even one model edge missing from $H$ is at most $K2^{K-1}\delta$. On a face avoiding those missing edges, the model is square-free. Its mean face density is its ambient density. Choose $K$ large enough for the polynomial estimate, fix it, and let $n$ grow with $\delta=o(1)$ to obtain the half-density bound.

For $b=1$ with two states, the selector in each good direction is affine over $\mathbb F_2$, hence constant or balanced. Fix all bad directions within the sampled face. In a resulting slice with $k$ good directions and $m$ fully retained directions, the model has at most $k/2+m/2$ retained directions' worth of edges. If $m\ge2$, square counting among just the full directions shows that at least a quarter of those directions' edges must be deleted to obtain a square-free graph. Thus the excess in the $k$ good directions is bounded by half the volume of one direction plus twice the deletions. This holds also for $m=0,1$. Bound the density of the bad directions by one and average over faces. The expected fraction of bad free directions is at most $2(K-1)/(n-1)$, using the individual scan bound above. The resulting finite upper bound is

```math
\frac12+\frac1{2K}+\frac{K-1}{n-1}+2\delta.
```

Taking $K$ of order $\sqrt n$ proves the quantitative assertion.

With arbitrary length, allowing three states and arbitrary maps in a private program already permits every Boolean edge selector. Write its function as a disjunctive normal form. The three states record that some clause has passed, the current clause is still possible, or the current clause has failed. Read the literals of each clause, moving from possible to failed when a literal is false. At a clause boundary, move from possible to passed and from failed to possible, leaving passed fixed. The boundary transition can read any bit with the same map for both choices. This gives an exact three-state implementation without the reset and abelian-permutation restriction or a bound on the number of reads.
