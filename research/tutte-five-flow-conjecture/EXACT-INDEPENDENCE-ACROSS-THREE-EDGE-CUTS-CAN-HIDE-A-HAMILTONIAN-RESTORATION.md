# Exact independence across three-edge cuts can hide a Hamiltonian restoration

There are simple three-connected cubic graphs $`K`$ of arbitrarily large order $`n`$ with marked edges $`f,g`$ at distance proportional to $`n`$ such that **every exact Gaussian third-current moment in both marked orders is zero**. Subdividing the marks and joining their new vertices nevertheless gives a Hamiltonian cubic graph and hence a nowhere-zero four-flow. All four [rooted endpoint polynomials](EXACT-THREE-CURRENT-MOMENTS-FROM-SERIES-CLASSES-AND-THREE-EDGE-BONDS.md) have positive constant terms and vanish at $`-5`$.

More strongly, after prescribing currents on up to $`cn`$ arbitrary additional edges for an absolute $`c>0`$, the two marked currents in a uniform native flow are conditionally independent whenever the prescription is feasible. Each conditional marginal can depend on the nearby prescriptions. Without any pins both marked currents are uniform.

The graphs have cyclic edge connectivity three. The [modular construction at arbitrarily high cyclic connectivity](BOUNDED-OBSERVATIONS-CAN-MISS-EVERY-RESTORED-FIVE-FLOW-MODULO-A-FIXED-POWER.md) proves large divisibility in that setting. Exact vanishing there remains open.

## A physical section with constant transfer in the zero sector

There is a simple three-connected Hamiltonian cubic graph $`H`$ on 40 vertices with two distinguished sites. Remove those sites and retain the six incident half-edges. The boundary count is **exactly 540,000** on every pair of ordered nonzero triples whose sums are both zero. On every other conserving six-word it lies between 255,168 and 747,600. Thus the transfer is constant on the entire $`12\times12`$ zero sector and positive on each of the four $`13\times13`$ nonzero sectors.

Here are all data for the finite calculation. A two-digit word $`ab`$ denotes the edge from $`a`$ to $`b`$.

```text
X   04 05 15 06 16 26 17 27 37 28 38 48 39 49 59
Y   04 15 25 16 26 36 07 17 27 08 38 48 39 49 59
Z   03 04 14 05 15 25 16 26 36 27 37 47
```

In order, the pieces and their input and output sites are

```math
 (Z,0,1),\quad (Y,5,0),\quad (X,0,4),\quad (X,0,7),\quad (X,0,4).
```

At each junction delete the output site of the preceding piece and the input site of the next one. Match their three incident ends, ordered by the displayed edge lists from position zero, using respectively the permutations $`(0,1,2),(1,2,0),(0,1,2),(1,2,0)`$ in one-line notation. The two outer sites are the distinguished sites of $`H`$.

To verify the count, in each small piece compute a table with outgoing total $`t`$ at its input, total $`-t`$ at its output and zero elsewhere. Assign units to the chords of a spanning tree and solve uniquely on the tree from the leaves. Multiply successive tables after permuting and negating the middle triple, exactly as the physical join prescribes. A nonzero total passing through the whole section has the same $`t`$ in every piece by conservation. This counts the extensions for all 820 conserving words. The [standard-library verifier](verify_exact_three_cut_independence.py) implements the contraction, checks connectivity after all 780 pairs of site deletions in $`H`$, and supplies a Hamiltonian cycle in $`H`$.

## Exact native independence at linear distance

Chain $`m\ge4`$ copies of $`H`$, joining successive copies at their output and input sites by three-edge sums. Choose each matching to carry the two half-edges of the Hamiltonian cycles to one another. Deleting the join sites turns these cycles into spanning paths, and the two matching wires then give one Hamiltonian cycle. Repeating yields a simple cubic Hamiltonian graph on $`38m+2`$ vertices. A three-edge sum of two simple cubic three-connected graphs is three-connected. If a deleted pair of vertices is on one side of the sum, replace any passage through the lost junction on a path in that side by a path through the intact other side. If one vertex is deleted on either side, each side stays connected and at least one joining wire survives. Each junction is a cyclic three-edge cut.

Choose $`f,g`$ on the Hamiltonian cycle at the two surviving outer sites. These edges are separated by the intervening cuts, so their distance grows linearly. Subdividing them preserves the cycle as a Hamiltonian cycle of the augmented graph. Its complementary matching and alternating cycle edges supply a three-edge coloring, hence a nowhere-zero four-flow.

The three currents across every native junction sum to zero. Among the $`m-2`$ interior copies, each whose internal edges are free from pins therefore has a constant transfer on both independent boundary triples. A pin on a joining wire fixes one entry of the corresponding boundary word and can be kept on that side. At most $`m-3`$ interior-edge pins leave at least one unobserved interior section. At that section the count of any two groups of events on opposite sides is 540,000 times a product of their separate counts. Normalization proves conditional independence, including when other pins are present on both sides. The proof gives a factorization of the unnormalized table even when a prescription is infeasible.

In particular take one additional spectator $`h`$. A clean section puts $`h`$ on one side and the two marks on different sides. The side with only one mark has a uniform unconditioned marked current by multiplication by the four scalars. The expectation of its nontrivial multiplicative character is zero. Consequently both third-current moments vanish for this $`h`$. This argument uses unpinned flows for the unqualified moment; conditional independence with extra pins gives no uniformity claim about the pinned marginals.

## The positive constant term at every endpoint

In **every** simple three-connected cubic graph, disjoint edges $`f,g`$ lie on different arms of a theta rooted at either designated endpoint $`v`$ of $`g`$. Choose an endpoint $`w`$ of $`f`$. Three internally disjoint $`v`$–$`w`$ paths use every incident edge at either end. If $`f,g`$ are on distinct paths we already have the desired theta. Otherwise the path $`P`$ containing both has $`g`$ first and $`f`$ last. It has an interior vertex. At least one of the other two paths has an interior vertex since the graph is simple. In the connected graph $`K-\{v,w\}`$, take a shortest path from the interior of $`P`$ to the union of the other path interiors. Write its ends as $`z\in P`$ and $`y\in Q`$, and denote the remaining original path by $`R`$. Three internally disjoint paths from $`v`$ to $`z`$ are

* the initial part of $`P`$, containing $`g`$,
* $`R`$ to $`w`$ followed by the final part of $`P`$ in reverse, containing $`f`$,
* the initial part of $`Q`$ followed by the path from $`y`$ to $`z`$.

The contracted Tutte weights of these rooted thetas are positive. The [all-rank endpoint identity](EXACT-THREE-CURRENT-MOMENTS-FROM-SERIES-CLASSES-AND-THREE-EDGE-BONDS.md) now gives the four positive constant terms and four exact roots at $`-5`$ in the constructed family. In a three-connected minimum obstruction each constant term at a disjoint marked pair would be a positive multiple of five.

## What one endpoint detects exactly

Write $`Q_{fe}=\sum_x\lambda(x_f)\lambda(x_e)`$ for the ordinary two-edge magnitude Gram matrix of $`K`$. At an endpoint $`v`$ of $`g`$, put $`S_{fg}(v)=\sum_r(-1)^{b-r}5^{r-2}U_r(v)`$, where $`b`$ is the native cycle rank. The all-rank evaluation has the exact formula

```math
 16 S_{fg}(v)=3\sum_{e\ni v}Q_{fe}-Q_{fg}.
```

Indeed, take outward currents on the star $`g,h,k`$ at $`v`$. Write $`L=\lambda(x_g)+\lambda(x_h)+\lambda(x_k)`$. Two of the currents equal a common value $`a`$, and the remaining one is $`-2a`$, so $`L=\lambda(a)`$. Checking whether $`k`$ is the exceptional edge gives the pointwise identity

```math
 \psi(x_g)\psi(x_h)
 =\tfrac12\bigl((1-i)L-(1+i)\lambda(x_k)\bigr).
```

Summing this and the identity with $`h,k`$ interchanged gives imaginary part $`(\lambda(x_g)-3L)/2`$. Multiply by $`\lambda(x_f)`$ and sum on native flows. The coefficient of the bond term in the imaginary part of the [exact moment identity](EXACT-THREE-CURRENT-MOMENTS-FROM-SERIES-CLASSES-AND-THREE-EDGE-BONDS.md) is $`-8`$. Orienting $`g`$ outward gives $`S_{fg}(v)`$ at its tail; reversing $`g`$ for the head cancels the sign in the endpoint divergence. This proves the formula. On the triangular prism with triangles $`012,345`$, matching $`03,14,25`$, and marks $`01,45`$, direct rooted-support enumeration gives the polynomials $`5+X`$ at 4 and $`3`$ at 5. The verifier checks both values against the independent native Gram calculation.

In particular even a nonzero theta residue at one endpoint is already detected by the full endpoint-star independence test. In fact that independence test itself is determined by the three ordinary two-edge marginals between the incident edges and the opposite mark. To see why, condition on a remote marked current. For any nontrivial multiplicative character $`\chi`$, the three observables $`\chi(x_e)`$ on the outward oriented star span all star observables transforming by $`\chi`$ under common scaling. On the three exceptional-slot choices their evaluation matrix at $`a=1`$ is $`J+(\chi(-2)-1)I`$. Its eigenvalues $`\chi(-2)+2`$ and $`\chi(-2)-1`$ are nonzero because $`-2`$ generates the four units. The trivial-character observables depend only on the exceptional slot and are independent of the remote current by scalar symmetry. Decomposition into the four characters proves the claim. The same argument reduces a third-current test with its spectator incident to the other mark to ordinary two-edge marginals. A spectator away from both endpoints can carry additional information.

## A positive use of the nonzero sectors

The same section restores a marked pair between arbitrary outer three-port graphs whenever each outer graph supplies one nonbalanced triple after opening its mark. One sufficient test on each outer graph is to subdivide its marked edge, join the subdivision to one of the three ports, and pair the two remaining ports. A five-flow on this cubic closure produces the required nonzero total at the three ports after cutting the added edges, with imbalance at the subdivision. Scale the two outer assignments so the proposed joining edge has opposite outward currents at its ends. The resulting triples have opposite nonzero totals and extend through the physical section. With $`l\ge1`$ consecutive sections at least $`255168^l13^{l-1}`$ full flows result even with these two outer assignments fixed, since each intermediate ordered triple has 13 choices of the required total.

These three-port closures are bridgeless if the graph obtained by capping the original three ports at a single site was three-edge-connected and cubic. Deleting that site gives a connected bridgeless graph. A component of the deletion would need three incident cap edges, and a bridge in the deletion would have a side incident to at most one cap edge, giving a cut of width at most two in the capped graph. Subdividing the marked edge preserves bridgelessness, and adding an edge between surviving sites preserves it too. Thus when these closures are smaller than a proposed least counterexample their flows follow from minimality.
