# Two partition tests for all ternary demands on the original graph

Partition the vertices of a graph into connected regions and any remaining individual vertices. In each region choose an internal subgraph with exactly two rooted proper ternary gain colorings. All edges outside the selected subgraphs are physical wires. The tests below imply that the original graph is $`\mathbb Z_3`$-connected: every ternary demand of total zero is the divergence of a nowhere-zero assignment on its physical edges. There is no restriction on the parity of any region's number of contacts.

For a region let $`h`$ be the difference of its two rooted colorings. A zero-sum demand in that region with nonzero $`h`$-weighted sum has a physical solution. Indeed the two terms in its gain-character sum are distinct third roots of unity in $`\mathbb F_4`$. This holds for demands at arbitrary interior vertices. [The rooted character identity and the two-coloring criterion](REDUCING-TERNARY-BOUNDARIES-BY-ROOTED-GAIN-COLORINGS.md#two-profiles-and-three-site-replacements).

To obtain the graph $`X`$ on the wires, coalesce the contact owners of each region that have the same $`h`$ value. Keep the other individual vertices. Its sites in a region represent only the *occupied* labels, those incident with wires. The partition $`\mathcal B`$ of sites by region has singleton blocks for the individual vertices. The graph $`Y=X/\mathcal B`$ has one vertex per bank or individual vertex. Loops can carry either current. For a partition $`\mathcal P`$ of the sites of $`X`$ write $`d(\mathcal P)`$ for the number of physical wires crossing it. Write $`\mathcal P\vee\mathcal B`$ for the partition obtained by additionally joining all sites in each bank.

## An even subgraph for the initial orientation

Suppose a spanning connected even subgraph $`L`$ of $`X`$ exists and every region has all three occupied labels. If the wires outside $`L`$, considered on $`Y`$, have a three-flow, the original graph has a three-flow. If that smaller wire graph is $`\mathbb Z_3`$-connected, then so is the original graph.

Fix a physical target $`b`$ of total zero. On $`Y`$ orient the wires outside $`L`$ with the required regional totals and individual vertex demands. For the first assertion take $`b=0`$. Pull these currents back to the original wire endpoints. In each region the residual physical demand has total zero, so only those regions with zero residual $`h`$ moment need a correction. Mark the three distinct label sites of each such region in $`L`$. The [simultaneous Euler-tour theorem](SIMULTANEOUS-TERNARY-TRANSFERS-ON-ONE-EULER-TOUR.md) gives one orientation of $`L`$ with divergences $`+2,-2,0`$ on each marked triple and zero on all other sites. This changes the residual moment at every marked region by a nonzero amount modulo three. It preserves each regional total and each individual vertex demand. Now every region has a nonzero moment and fills physically. If one region has just two occupied labels, the [one prescribed pair](SIMULTANEOUS-TERNARY-TRANSFERS-ON-ONE-EULER-TOUR.md#one-specified-transfer-in-each-component) serves it when its residual moment is zero. The other marked regions continue to use triples. The proof also works component by component whenever each marked group is in one component, with at most one prescribed pair per component.

The following sufficient condition produces both required subgraphs. For every partition $`\mathcal P`$ require

```math
 d(\mathcal P)\ge 2(|\mathcal P|-1)+4(|\mathcal P\vee\mathcal B|-1).       \tag{1}
```

This is exactly the condition for two edge-disjoint spanning trees on $`X`$ and four spanning trees on $`Y`$, all six using disjoint physical wires. Apply Edmonds' matroid union formula to two copies of the graphic matroid of $`X`$ and four of the graphic matroid of $`Y`$ on that same ground set. For any retained wire set $`A`$, the components on $`X`$ give a partition $`\mathcal P_A`$. The components on $`Y`$ give $`\mathcal P_A\vee\mathcal B`$. The rank formula requires at least the right side of (1) outside $`A`$. Such an $`A`$ omits every crossing wire of $`\mathcal P_A`$, proving sufficiency. Conversely each of the six trees must cross every applicable partition in at least its number of parts minus one, proving necessity. [Edmonds' matroid intersection and union theorems](https://math.mit.edu/~goemans/18453S17/matroid-intersect-notes.pdf).

Keep the whole first tree on $`X`$. In the second tree take the symmetric difference of paths pairing the odd-degree sites of the first tree. Their union is a connected even spanning subgraph $`L`$. On $`Y`$ the remaining wires contain the four other spanning trees. The four-tree theorem of Han, Lai and Li gives $`\mathbb Z_3`$-connectivity there, so the argument supplies all original demands. A quotient consisting of a single vertex accepts its zero demand directly. [Han, Lai and Li, *Nowhere-zero 3-flow and ℤ₃-connectedness in graphs with four edge-disjoint spanning trees*](https://doi.org/10.1002/jgt.22231).

## One selectable wire per region

Suppose now that every region has at least two occupied labels. Let $`s(\mathcal P)`$ count the regions with occupied labels in at least two parts of $`\mathcal P`$. A second sufficient condition for $`\mathbb Z_3`$-connectivity of the original graph is

```math
                   d(\mathcal P)+s(\mathcal P)\ge4(|\mathcal P|-1)
                        \qquad\text{for every }\mathcal P.              \tag{2}
```

To see why, allow one additional wire between any two different occupied label sites of each region. Condition (2) is exactly the condition for four spanning trees on $`X`$ after choosing at most one such wire per region. Give each possible additional wire its own place in a candidate set $`E`$ that also contains every physical wire. Let $`r_4`$ be the rank of the union of four graphic matroids on these candidates. Let $`r_D`$ be the rank of the partition matroid which admits all physical wires and at most one additional wire per region. The maximum common independent size is

```math
 \min_{S\subseteq E}\big(r_4(S)+r_D(E\setminus S)\big)
   =\min_{T\subseteq E}\big(4(|V(X)|-c(T))+r_D(E\setminus T)\big),
```

where $`c(T)`$ counts components including isolated sites. Indeed the union formula for $`r_4(S)`$ introduces $`T\subseteq S`$ and the term $`|S\setminus T|`$. For fixed $`T`$ the minimum over $`S`$ of this term plus $`r_D(E\setminus S)`$ is $`r_D(E\setminus T)`$, by the rank inequality and equality at $`S=T`$. For the component partition of $`T`$, the rank outside $`T`$ counts at least all crossing physical wires and one available additional wire per split region. Thus (2) gives maximum size $`4(|V(X)|-1)`$. Necessity follows by counting the tree edges across any partition. This proof uses only the two matroid rank formulas cited above.

Add one allowable wire in each region whose extra wire was unused by the trees. The resulting graph is $`\mathbb Z_3`$-connected by the four-tree theorem. For an arbitrary physical demand $`b`$, compress it in each region to demands on two different occupied labels, preserving both its total and its $`h`$-weighted total. The two label values are distinct modulo three, so this two-equation system is invertible. It also handles demands at an unoccupied third label. Keep the original targets at individual external vertices. The total compressed demand is zero.

Take a nowhere-zero realization on the wired graph with these compressed demands. Delete every additional wire and keep the currents on the physical wires. The residual demand in a region has total zero. Its $`h`$ moment is the nonzero current of its additional wire times the nonzero difference of its endpoint labels. It therefore has a physical solution. This proves (2).

For any nonflowable graph with such a specified regional decomposition, some physical wire partition violates (2). Under the three-occupied-label hypothesis, with the one exception allowed above, some partition also violates (1). The two witnesses may differ. In a globally vertex-minimum four-edge-connected counterexample, any spanning even reserve as in the first argument also leaves a cut of width at most three on $`Y`$ whenever $`Y`$ has smaller order and at least two vertices. Otherwise the smaller graph would already provide the zero-demand orientation. These conclusions require the specified regions and contact data.

[Exact checks of the packing ranks and native demand lifts](verify_two_partition_tests_for_ternary_networks.py).
