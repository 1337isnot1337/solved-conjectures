# Vertex separators with a comparison of minimum degree three

**Research draft, worker eg05, 12 December 2026.** This is a partial structural reduction for [Erdős problem 64](https://www.erdosproblems.com/64), with no independent review or Lean verification. It uses the [routing lemma](VARIABLE-EXPANSION-ROUTING.md) and the [earlier cut argument](VARIABLE-EXPANSION-CUTS.md). See the [source and check record](VARIABLE-EXPANSION-SOURCES.md).

Write $`E_1(x)=\exp(x)`$ and $`E_{i+1}(x)=\exp(E_i(x))`$. A dyadic cycle is a simple cycle of length a power of two. All graphs are finite and simple except for explicit auxiliary multigraphs.

**Theorem F.** There is an absolute $`C`$ with the following property. Take $`0\lt\varepsilon\le1/2`$ and a dyadic-free graph $`G`$ of order $`n`$ with at most $`n/E_2(C/\varepsilon)`$ vertices of degree below three. The following argument produces at least one of these outputs.

1. A set of at most $`\varepsilon n`$ vertices whose removal leaves components of order at most $`E_4(C/\varepsilon)`$.
2. An actual nonempty simple graph of minimum degree at least three, without a dyadic cycle, on at most $`E_2(C/\varepsilon)`$ vertices.

In particular, a least-order counterexample to the original conjecture has the first conclusion. For order exceeding the second bound this follows by minimality, and for smaller order no deletion is needed. In a counterexample of order exceeding four times the first bound with vertex expansion greater than $`4\varepsilon`$, the second construction must work. Otherwise a union of surviving components of order between $`n/4`$ and $`n/2`$ contradicts expansion. These bounds are extremely large. The argument allows sparse separators at every scale and rules out neither output in general.

The same bound applies to a region $`U`$ of any minimum-degree-three dyadic-free host if the external neighborhood of $`U`$ has order at most $`|U|/E_2(C/\varepsilon)`$, increasing $`C`$ if needed. Apply the theorem at $`\varepsilon/2`$ to the subgraph induced on the closed neighborhood of $`U`$. Only vertices of the external neighborhood can have degree below three. Restrict the deletion to $`U`$ in output 1. This form counts distinct outside vertices, however many times they occur.

**What the comparison changes.** EvanDashRust proved a [separator alternative with two possible degree-two vertices](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/UnrestrictedSmallSeparators.md), then a [comparison retaining minimum degree three for positive vertex expansion](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/UnrestrictedExpanderFullComparison.md). We use the rational incidence counts of [FiniteHubExpanderComparison](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/FiniteHubExpanderComparison.md), its grouping into sets of three to five at vertices of higher degree, and the [disjoint link count](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/ManyHubLinkPacking.md). The transfer here has to work across **many different expanding pieces**. A high-degree vertex may occur just once in each of very many pieces. A comparison in each piece separately could charge the same high-degree vertex many times.

We use two bipartite incidence graphs between the pieces and the high-degree vertices. Two cycles through a common piece suffice, since at most four entries have to be paired anywhere. A second point is the order of the constants. We compress the information in a local comparison to short lengths and residues using a modulus controlled by the fraction of logical vertices. This separates the allowed losses at sparse cuts from the maximum sizes of the pieces between logical vertices. We can then use consecutive degree cutoffs with large gaps and charge the incidences of a single intervening band as losses.

## 1. Transferring paths across several skeletons

Fix integers $`M\ge2`$ and $`L\ge M`$. We use a collection of disjoint ordinary graphs, indexed by $`i`$. Each contains a skeleton $`R_i`$ in the following sense. Its $`N_i`$ logical vertices are distinct ordinary vertices. An edge of $`R_i`$ represents a private graph, called a slot, between its ends. All slot interiors are mutually disjoint, avoid the logical vertices, and have order at most $`L`$. There is a simple passage between the ends inside each slot. The edge menu consists of the lengths of all such passages. The ordinary graphs have no vertex in a prescribed external set $`X`$, whose members are called hubs. Genuine edges from slot interiors to hubs are also available.

Use the [routing lemma](VARIABLE-EXPANSION-ROUTING.md) on each skeleton. Here we require its conclusions, with $`m_i\le M`$ and a **common** modulus $`g\le M`$. We will group skeletons to obtain this common modulus. Let $`\phi_i`$ be its potential in $`\mathbf Z/g\mathbf Z`$. At an oriented edge $`uv`$ an entry is an actual simple path from some $`x\in X`$ to $`u`$ with nonempty interior in that slot, avoiding $`v`$, with no other logical vertex or hub. For length $`l`$ its value is
```math
l+\phi_i(u)\pmod g.
```

We require two lists of entries on each skeleton, of common values $`A`$ and $`B`$ respectively, the same across all indices. They need not be different values. Within a skeleton the underlying edges across both lists are distinct, nonexceptional and pairwise compatible in the routing lemma. Suppose
```math
A+B\equiv 2^j\pmod g,\qquad j\ge v_2(g),
```
where $`v_2`$ is the exponent of 2 dividing a positive integer. For this lemma take all $`N_i`$ at least $`(10L)^{6} 2^{30M}`$. This convenient bound is far from optimal.

We use two sparsity bounds from [Liu and Montgomery, Theorem 1.1 and Corollary 1.3](https://arxiv.org/abs/2010.15802v2). Some absolute $`A_0`$ bounds the number of edges per vertex in every dyadic-free graph. Also a simple graph with no cycle of length $`2\pmod{2g}`$ has at most $`A_M`$ edges per vertex, with $`A_M=C_0(1+M)^2`$ for an absolute $`C_0\ge1`$. Indeed for average degree $`d`$ sufficiently large their interval runs over all even lengths from $`\log^8\ell`$ to $`\ell`$ for some $`\ell\ge d/(10\log^{12}d)`$. For $`d\ge2C_0(1+M)^2`$ the interval has width greater than $`2M`$ by taking $`C_0`$ large.

**Transfer lemma.** Suppose each list on skeleton $`i`$ has at least $`\rho N_i`$ entries. For a nonempty family $`I`$ of such skeletons, if
```math
100 A_M(|X|+|I|)\le \rho\sum_{i\in I}N_i,
```
the physical graph contains a dyadic cycle.

**Proof.** First observe the length freedom if a simple cyclic pattern has already been specified. Each occurrence of a hub uses two entries there, and each visited skeleton has two or four entries to be paired. All hubs are visited once, with distinct entry edges on the skeleton side. Supposing the pairing gives one circuit, the routing lemma realizes it as a simple physical cycle. At a visited skeleton the paths joining paired entries use no entry edge, since the opposite pole of each entry is forbidden. Different traversed logical edges can use arbitrary allowed weights independently, and all internal vertices remain private. Slots of entry edges are used only for their designated arms. If a skeleton is used twice the two routes are vertex-disjoint, including their logical ends.

At each such skeleton $`i`$ the contribution, including all its arms, takes **every** value congruent to the sum of the entry values modulo $`g`$ in
```math
[2N_i^{1/3},N_i^{2/3}].
```
Indeed the total actual arm length is at most $`4(L+1)\le N_i^{1/3}`$. Subtract it before applying the lemma. The sum of the progressions is a full progression of step $`g`$ between the sums of their first and last terms, as follows by adding intervals of consecutive integers after division by the step. By the order bound the ratio of the last sum to the first is greater than $`2^{2M}`$ and the first exceeds $`2^{2M}`$.

Any residue $`2^k\bmod g`$ with $`k\ge v_2(g)`$ recurs among powers of two with exponent gaps at most $`g`$. Indeed modulo the odd part the period is at most that part, using period one for odd part one. The residue modulo the 2-part is already zero. Its first occurrence with this property is at exponent at most $`v_2(g)+g`$. Thus the progression contains a power of two whenever its residue has this form.

If any skeleton has one entry of each list at the same hub, the resulting one-visit pattern has residue $`A+B`$ and we are done. Otherwise color the hubs independently red or blue with equal probabilities. Keep red incidences for list A and blue ones for list B. For each list the expected retained fraction is one half, so the probability of retaining at least a quarter is at least one third. The two events at one skeleton are independent because the hub sets there are disjoint. Keep skeletons with both conditions. Some coloring leaves a subfamily of total order at least one ninth of the previous total.

Form two bipartite multigraphs, one per retained list, with this subfamily and the appropriate hub color as parts. Each retained entry gives one incidence edge. In either graph call a cycle suitable if its length is $`2k`$ with $`k\equiv1\pmod g`$. Two distinct parallel edges are allowed as a cycle of length two. The edges on no suitable cycle therefore form a simple graph with at most $`A_M(|X|+|I|)`$ edges. If a retained skeleton is on no suitable cycle of one color, that color contributes at least $`\rho N_i/4`$ such edges there. If no skeleton is on suitable cycles of both colors, summing would give
```math
\frac{\rho}{36}\sum_{i\in I}N_i\le 2 A_M(|X|+|I|),
```
contrary to the hypothesis.

Take such a pair of cycles. At one common skeleton exchange their continuations, pairing across the two colors. At every other common skeleton keep the two passages separate. This gives a single circuit with at most two visits per skeleton and no repeated hub. If the two half-lengths are $`k_A,k_B`$, its residue is
```math
2k_A A+2k_B B\equiv 2(A+B)\equiv 2^{j+1}\pmod g.
```
The preceding length argument completes the proof. $`\square`$

## 2. A bounded list of data for each incidence

Consider one skeleton as in Section 1 with its own $`m,g,\phi`$, where $`m\le M`$. It is 3-connected, hence has minimum degree at least three. Assume its order is $`N`$, that the exceptional set is as in the routing lemma and that we are in a dyadic-free host. If $`m`$ is a power of two then so is $`g`$, and the cycle conclusion of the routing lemma already gives a dyadic cycle of sufficiently large weight. We may therefore suppose $`m`$, and hence $`g`$, have an odd divisor greater than one.

Group the incidences at each logical vertex into groups of three, four or five as in [UnrestrictedExpanderFullComparison](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/UnrestrictedExpanderFullComparison.md). This is possible for every degree at least three. Call an incidence of an edge at one of its ends a stub. Temporarily merge every external hub to a single vertex $`x`$, retaining only the edges to ordinary slot interiors, removing any duplicate edges. Each slot is considered with these edges to $`x`$, with no other hub edges.

For an integer $`L_1\ge M`$ mark a slot unusable if it meets any of the following conditions.

* It has more than $`L_1`$ interior vertices or is an exceptional edge.
* After merging, some interior vertex has degree below three in this slot with $`x`$.
* This merged slot with $`x`$ has a dyadic cycle.

Declare a group bad if it contains an unusable slot, or if different slots in it have entries at its common vertex whose lengths sum to a dyadic less than $`M`$. In testing this second condition we may use any two hubs for the entries. Write $`Q`$ for the total number of groups. We have $`Q\ge3N/5`$.

**Comparison lemma.** One may take $`\eta=\eta(M)>0`$ with $`1/\eta\le E_2(C_1 M)`$ for an absolute constant $`C_1`$ so that if fewer than $`\eta Q`$ groups are bad, one obtains at least one of the following.

1. A simple nonempty graph of minimum degree at least three with no dyadic cycle, of order at most $`(L_1+1)E_2(C_1 M)`$.
2. Two lists on the skeleton as in Section 1, with values satisfying the required recurrent sum, each having size at least $`\rho N`$ for $`\rho=\eta/(100(1+\kappa))`$, provided $`\rho N\ge1`$. Here $`\kappa`$ bounds the number of edges incompatible with a fixed edge, including itself.

**Information retained.** Orient every logical edge. Its type records whether it is usable, the potentials at both ends, and, for usable edges, the common residue of its through lengths modulo $`m`$. At each of its two ends record the following two sets for entries in the slot ending at that pole.

* All **actual lengths less than** $`M`$.
* All length residues modulo $`g`$, including those of longer entries.

Lengths in these records are taken before adding the endpoint potential. Merging does not change the sets since an entry uses only one hub edge. For unusable edges the arm information can be blank. Record each group by its list of oriented edge types with tail or head designation, its potential and whether it is bad. There are at most $`\exp(C_2 M)`$ group records, with an absolute $`C_2`$. In particular the alphabet has no dependence on $`D`$, $`a`$, $`L`$, $`L_1`$ or the number of hubs.

**Balances.** Normalize the group counts to sum to one. They are a point of a rational polytope given by nonnegativity, this normalization and equality of the numbers of tails and heads of each edge type. Here we give the bounds in the rational balance argument of [FiniteHubExpanderComparison](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/FiniteHubExpanderComparison.md). For $`s`$ record types, the columns of the equality matrix on the support of any vertex are independent, since otherwise small opposite changes preserve feasibility. Taking a nonsingular square minor and applying Cramer's rule, all coordinates at that vertex have a common denominator at most $`B=(6s)^s`$, by the determinant expansion. The point of normalized counts is a convex combination of at most $`s+1`$ vertices by Carathéodory's theorem. Some vertex has coefficient at least $`1/(s+1)`$. All records in its support occur with actual frequency at least $`1/((s+1)B)`$. Use as $`\eta`$ half the minimum of this bound over the indicated range of $`s`$. Thus no record in that support is bad and every such record occurs at least $`2\eta Q`$ times.

Clear the common denominator at the chosen vertex. Put one logical vertex for each resulting group copy and match tails to heads by type. This may give loops and parallel edges. Replace it with a finite simple cover as follows. Index the oriented edges from 1 through $`e`$. Give every vertex copies indexed by $`\mathbf Z/(2e+1)\mathbf Z`$, lifting edge number $`d`$ from every tail index $`i`$ to head index $`i+d`$. No shift equals zero or its own negative, and shifts of different edges are distinct even up to sign. This preserves the prescribed groups and makes the graph simple.

For each edge insert a private copy of any actual merged slot of the recorded type, respecting its orientation and using a common $`x`$. Drop $`x`$ if isolated. Otherwise take three disjoint copies of the model identifying their three vertices $`x`$ into one. The resulting graph is simple. The logical vertices have at least three distinct neighbors from their through passages because the logical graph is simple. The other ordinary vertices have degree at least three by usability. A retained $`x`$ has at least three neighbors after tripling. The order is at most $`(L_1+1)E_2(C_1 M)`$ after increasing $`C_1`$, since the cleared group total is at most $`B`$ and the cover and tripling cost at most a fixed polynomial in $`B`$. Test this finite graph for a dyadic cycle. A negative test gives conclusion 1.

**Reading a positive test.** A dyadic cycle cannot stay in one merged slot. If it avoids $`x`$ and visits more than one slot, it uses whole transits, all divisible by the same odd divisor of $`m`$. This too is impossible. It therefore uses $`x`$. Removing $`x`$ exposes two end portions up to the first and last logical vertices, and zero or more whole transits between. There must be a logical vertex, since different slots meet only at logical vertices and $`x`$. Each end portion including its edge to $`x`$ is an entry at the corresponding pole.

Let the cycle length be $`D_*=2^j`$. A complete transit has length at least $`m/2`$ since its doubled length is zero modulo $`m`$. With an odd factor in $`m`$, we have $`m/2\ge 2^{v_2(g)}`$. If there is no complete transit, the two entries use different slots at one logical vertex. Their total cannot be less than $`M`$. Otherwise both actual lengths occur in the short records at the original group, contradicting its goodness. Consequently $`j\ge v_2(g)`$ in all cases.

The assigned potentials are consistent across each through passage modulo $`g`$, by the recorded type and the routing lemma. Summing them along the intervening transits, twice each internal potential cancels. The two entry values $`A,B`$ therefore have sum congruent to $`D_*`$ modulo $`g`$, also when both poles are the same. In the original skeleton each end role occurs on at least $`2\eta Q`$ stubs by the group frequencies and the residue sets. Choose one actual entry at each occurrence, using the genuine hub for its incident edge. Each underlying edge accounts for at most two stubs. Each list thus has at least $`\eta Q`$ distinct available edges. Greedily choose $`\lceil\rho N\rceil`$ for the first and then the same number for the second, excluding incompatible edges across both lists. The displayed choice of $`\rho`$, the lower bound on $`Q`$ and $`\rho N\ge1`$ suffice. This proves the comparison lemma. $`\square`$

## 3. Preparing expanding pieces

We give some details of the decomposition to track the dependence on a degree bound. Consider first an ordinary graph with maximum degree at most $`D`$, obtained from $`G`$ by omitting a set of vertices. We will distinguish two classes of omitted vertices below.

Fix $`0\lt a\le1`$. Split components at any edge cut with fewer than $`as/\log^2(2s)`$ edges on the smaller side of order $`s`$, until all components satisfy this cut profile. The number of edges removed is at most $`C_3 an`$ for an absolute $`C_3`$. Indeed charge each smaller-side vertex less than $`a/\log^2(2s)`$. Successive charged sizes at a particular vertex at least halve, so the sum is bounded by the convergent series obtained by taking at most one term per dyadic size range. Set aside one endpoint of each cut edge for the final separator. These endpoints are **retained** throughout the analysis of the pieces.

For a component $`J`$ with the cut profile, choose $`L_0`$ polynomial in $`D/a`$ such that
```math
as/\log^2(2s)>2D\quad\text{for all }s>L_0.
```
The following claims hold when $`|J|`$ is sufficiently large, with threshold polynomial in $`D/a`$. This follows the centroid and skeleton arguments in EvanDashRust's [ExpandingSubcubicTorso](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/ExpandingSubcubicTorso.md) and [BoundedDegreeShoreReturns](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/BoundedDegreeShoreReturns.md).

* After deleting at most two vertices, there is a giant containing more than half the original vertices. Otherwise a union of components of order between a quarter and half the original order contradicts the cut profile. All non-giant components together have at most $`L_0`$ vertices by the same cut bound.
* In the block-cut tree of $`J`$ use weight one at each cut vertex and count the noncut vertices at their blocks. A centroid is a 2-connected block $`B`$. A cut vertex cannot be the centroid by the preceding giant property. For a centroid block each union $`U_v`$ of outside components attached at $`v\in B`$ has order at most $`|J|/2`$, so $`|U_v|\le L_0`$. This also excludes a bridge as centroid for large order. We have $`|B|\ge |J|/(1+L_0)`$.
* After deleting two vertices in $`B`$ all surviving block vertices of the giant of $`J`$ remain connected inside the block, since excursions into attached groups cannot join different block vertices. The giant meets the block and all but at most $`L_0`$ surviving block vertices lie in it. Apply the [central skeleton collapse](VARIABLE-EXPANSION-POLES.md) to $`B`$, always replacing the parts off this giant between a separating pair by a single slot, including a previous link on the pair if present. Each such slot inside $`B`$ has at most $`L_0`$ internal vertices. The same argument works at every step since a giant cannot be contained inside one previously collapsed slot. The resulting simple skeleton $`R`$ is 3-connected. It has maximum degree at most $`D`$ and order $`N\ge |B|/(1+DL_0)`$, so is large for the threshold in question.
* For every skeleton edge take its ordinary slot including **all** the groups $`U_v`$ at its internal block vertices, and use the edge alone for a real link. Groups at logical vertices are set aside. Take $`L\ge L_0(1+L_0)+2`$ so that all slot orders and through lengths are at most $`L`$. After deleting the logical vertices the remaining components of $`J`$ have order at most $`L`$. A slot interior has no neighbors in $`J`$ outside that slot.
* The skeleton has the edge cut profile of the routing lemma with parameter $`a'=c_0a/D`$ for an absolute $`c_0>0`$. Lift a cut to $`J`$ by assigning groups at logical vertices to those vertices and each slot interior to a side containing one pole. At most $`D`$ edges cross per crossing logical edge. The smaller side has not decreased. For $`s'\ge s\ge1`$, $`s'/\log^2(2s')\ge c_0s/\log^2(2s)`$ by monotonicity beyond a fixed initial interval. This proves the profile.

Apply the routing lemma with $`W=L`$. Let $`0\lt\lambda\le1/2`$. Retain interest only in skeletons with
```math
N\ge \lambda |J|.
```
In each there are at least $`3N/2`$ edges and at most $`|J|`$ ordinary interior vertices available to all slots together. At most $`N/4`$ edges can have more than $`4/\lambda`$ interior vertices. There is a nonexceptional edge among the shorter slots. Its through length is at most $`1+4/\lambda`$. Since $`m`$ divides twice that length, we can take
```math
M=2\lceil1+4/\lambda\rceil
```
uniformly for these skeletons. We enlarge $`L`$ to at least $`M`$ if necessary. The routing lemma is applied with the enlarged bound. This estimate on $`m`$ is what allows the group frequencies of Section 2 to be chosen **before** $`D`$ and $`a`$.

## 4. Losses at cuts and hubs

Now take the omitted vertices to consist of a set $`X`$ of hubs and an intermediate set $`Y`$. A loss means an original vertex of degree below three, an incidence at a retained vertex of an edge to $`Y`$, or an incidence of a split edge. Write $`p`$ for the number of losses, including both ends of every split edge. Thus
```math
p\le |\{v:\deg_G(v)\lt 3\}|+\sum_{v\in Y}\deg_G(v)+2C_3an.
```

Across the retained skeletons test usability and group goodness as in Section 2. We bound the number of bad groups. Slot interiors are disjoint. Every lost incidence or original low-degree vertex in such an interior can spoil at most one slot, and each slot belongs to two groups. All other interior vertices have degree at least three in their slot with hub edges before merging. If an interior vertex meets two different hubs, merging could reduce its degree. Choose the length-two link through one such site for every such slot. These links have mutually disjoint interiors, and their number is at most $`A_0|X|`$ by the [link count in Section 3 of the cut note](VARIABLE-EXPANSION-CUTS.md).

If a merged slot contains a dyadic, it must use the merged hub since $`G`$ is dyadic-free. Replace the two edges there by their original incidences. Coincident real hubs would give a physical dyadic, so this produces a path between distinct hubs. Take one such witness per affected slot. Likewise take one witness for every group failing the short-sum test, by concatenating the two actual entries through their common logical vertex. They occupy different slots, meeting only there apart from possible coincident hubs, which again would give a dyadic.

These latter witnesses have length at most $`2L+3`$. Any ordinary vertex belongs to $`O(D)`$ of them. An interior vertex lies in just its own slot and can also occur in tests of its two endpoint groups. A logical vertex occurs in at most $`D`$ incident slot tests and in at most $`D`$ tests of groups based there, since entries stop at the first pole. Thus greedily taking disjoint ordinary interiors loses at most a factor $`O(DL)`$. Apply the link count for each possible dyadic length. In total, with an absolute $`C_4`$, the number of bad groups is at most
```math
2p+C_4 A_0DL^2 |X|
+2\sum_{i}\left(N_i^{1/4}+\frac{|J_i|}{L_1}\right).
```
The last terms pay for exceptional edges and slots too large for the comparison. This estimate is global. In particular it does not sum a hub count separately at every expanding component.

## 5. Choice of parameters and proof of Theorem F

Take $`\lambda=\varepsilon/4`$, $`M`$ as in Section 3 and $`\eta`$ from Section 2. Set
```math
\xi=\varepsilon\eta/10000,\qquad L_1=\lceil1/\xi\rceil,\qquad
a=\xi/(1+C_3).
```
We may decrease $`\eta`$ to at most $`\exp(-M)`$. Then $`L_1\ge M`$, and $`1/\xi\le E_2(C_5/\varepsilon)`$. Choose the constant in the hypothesis so that the original low-degree vertices number at most $`\xi n`$.

For a trial degree bound $`D\ge3`$, take $`L`$ in Section 3 large enough also to exceed $`L_1`$. Take the routing incompatibility bound $`\kappa`$ there with parameters $`D,a'`$ and use $`\rho`$ of Section 2. All of $`L`$, $`\kappa`$, $`1/\rho`$ and $`A_M`$ are at most a fixed power of $`D/\xi`$, since the incompatibility bound is independent of the order threshold. Choose a fixed absolute exponent $`C_6`$ large enough that for $`D'=\lceil(D/\xi)^{C_6}\rceil`$,
```math
\frac{2A_0}{D'}\le
\min\left\{
\frac{\xi}{C_4 A_0DL^2},
\frac{\rho\varepsilon}{1000 A_M M^3}
\right\}.
```

Start the degree bounds at $`D_0=\lceil 2A_0/\xi\rceil+3`$. Iterate $`D\mapsto D'`$ for $`\lceil 2A_0/\xi\rceil+1`$ steps. Since $`\sum_v\deg_G(v)\le2A_0n`$, at some step the vertices of degree in $`(D,D']`$ have total degree at most $`\xi n`$. These are $`Y`$. Take $`X`$ to be all vertices of degree above $`D'`$. We have $`|X|\le2A_0 n/D'`$ and $`|X|+|Y|\le\xi n`$. The graph on the other vertices has maximum degree at most $`D`$. No condition is imposed on how often a vertex of $`X`$ meets one or many components.

Run Section 3. Regard as small all components up to a bound $`K`$ chosen sufficiently large for every larger component to satisfy all the following conditions.

* Its centroid and skeleton exist with the stated bounds, and its skeleton order $`N`$ meets the routing threshold for $`D,L,a'`$.
* We have $`N\ge (10L)^6 2^{30M}`$, $`N^{-3/4}\le\xi`$ and $`N\ge 200 A_M/\rho`$.
* We have $`K\ge L`$.

The order bound $`N\ge |J|/((1+L_0)(1+DL_0))`$ shows that we can take
```math
K\le \exp(C_7\log^3(D/\xi))
```
after increasing an absolute constant, since $`M\le\log(1/\xi)`$ and all other parameters in the routing threshold are polynomially bounded in $`D/\xi`$.

If the skeletons of components larger than $`K`$ have total order at most $`\varepsilon n/2`$, delete all their logical vertices, together with $`X,Y`$ and the set-aside endpoints of split edges. This costs at most $`(\varepsilon/2+2\xi)n`$ vertices. No remaining component exceeds $`K`$. This is output 1.

Otherwise discard from consideration the large components with $`N_i\lt\lambda |J_i|`$. The remaining skeletons have total order greater than $`\varepsilon n/4`$. Section 4 has $`p\le4\xi n`$, and the total number of bad groups is at most $`13\xi n`$, using $`\sum_i N_i^{1/4}\le\xi n`$. Discard skeletons with at least $`\eta Q_i`$ bad groups. Since $`Q_i\ge3N_i/5`$, the discarded order is at most $`65\xi n/(3\eta)`$. Total order at least $`\varepsilon n/5`$ remains.

Apply the comparison lemma on each remaining skeleton. If any test produces a graph of minimum degree three or more without a dyadic, use output 2. Its order bound follows from $`(L_1+1)E_2(C_1M)\le E_2(C_8/\varepsilon)`$. Otherwise every skeleton has the two required lists. There are at most $`M^3`$ possibilities for the triple $`(g,A,B)`$. Choose one common triple on a family $`I`$ with total order $`S\ge\varepsilon n/(5M^3)`$. Then
```math
|X|\le\frac{\rho S}{200 A_M},
\qquad |I|\le\frac{\rho S}{200 A_M}.
```
The first inequality is the upper cutoff requirement and the second uses the order threshold. The transfer lemma gives a physical dyadic, a contradiction.

Finally, the iteration count is $`O(1/\xi)`$, and each step multiplies $`\log(D/\xi)`$ by at most a fixed constant. Thus $`\log(D/\xi)\le\exp(C_9/\xi)`$ even at the final step. Our bound on $`K`$ gives
```math
K\le E_2(C_{10}/\xi)\le E_4(C/\varepsilon).
```
This proves Theorem F. $`\square`$

**Limits.** Neither the graph order in the comparison nor the order of a residual component is practically small. The smaller graph in output 2 is built from actual slots whose ends are newly matched, with an identified hub when present. Minimality can therefore be used among all graphs in the original question. Minimality within a more restrictive class, for example cubic or 3-connected graphs alone, would need an additional argument that the comparison respects the class.
