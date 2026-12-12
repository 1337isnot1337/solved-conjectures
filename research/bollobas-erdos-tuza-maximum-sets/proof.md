# A super-square-root lower bound for hitting maximum independent sets

Let $h(G)$ denote the minimum cardinality of a set meeting all independent sets of maximum cardinality $\alpha(G)$.

**Theorem (candidate).** There are absolute constants $c,c'>0$ and graphs of every sufficiently large order $n$ such that

```math
 \alpha(G)\ge cn,\qquad h(G)\ge c'n^{27/50}.
```

Equivalently, every deletion of fewer than $c'n^{27/50}$ vertices preserves the independence number. This improves the exponent in [Alon's square-root examples](https://arxiv.org/pdf/2103.05998v2#page=2) when one requires some fixed positive independence ratio. The ratio here can be very small. The theorem is partial progress on [Bollobás–Erdős–Tuza, maximum sets](https://github.com/1337isnot1337/solved-conjectures/issues/1631). It still allows $h(G)=o(n)$.

The idea of using a collection of cliques to specify an omitted copy, with a guaranteed loss of one group if the specification is incomplete, comes from the [random-deletion construction in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/d58b2b51b476eb7950f943cad9083683e5a2cc81/research/afkk-random-induced-subgraphs/proof.md). That construction needs the full optimum in all but at most one of the preceding copies at each step. Here many prescribed losses are possible at once. We prove the upper bound even for inconsistent attempts to collect extra vertices. In the other direction we must survive deliberate deletions, including deletions inside the mechanism that pays for earlier losses.

## 1. Units, groups and the accounting rule

Take $N$ large. Put $H=\lfloor N^{0.54}\rfloor$. All other powers used as counts are rounded up. Decimal exponents in this proof are exact. We will build a graph on $\Theta(N)$ vertices. Call a vertex forbidden to the independent set a pin.

Start with $N$ **data units**, each a clique of alternatives worth one vertex. All pairs of different data units are anticomplete. Above these are three layers of **groups**. A group has two modes, ordinary and active, joined completely to each other. Each mode consists of slots, and each slot is a clique of vertices. We may specify which labels can occur together by putting an edge between any incompatible pair in different slots. Each vertex has one label. Multiple representatives and variants of that label in the slot are allowed.

* A group with $b+1$ active slots has $b$ ordinary slots. Each ordinary slot is a **unit** worth one vertex. The ordinary slots have no edges to one another. The number $b$ may depend on the layer.
* A group is **full** in an independent set if it uses all $b+1$ active slots. Every other use contributes at most $b$. A full group must specify one target unit. A first-layer group targets a data unit. A second-layer group targets a data or first-layer unit. A third-layer group targets a second-layer unit.
* We will ensure that all full groups in any independent set target distinct units. We will also ensure that they make the targeted units unavailable, according to the rule below.

In each group order the active slots arbitrarily as a path with $b+1$ vertices. Associate ordinary unit $j$ to the edge between active slots $j$ and $j+1$. Making that unit unavailable excludes its ordinary slot and **both** endpoint slots in active mode. For a data unit it simply excludes its clique.

Let $A$ be the total number of units, including the $N$ data units. If $s>0$ distinct units of a group are made unavailable, the group contributes at most $b-s$ in either mode. Indeed $s$ edges of a path have at least $s+1$ endpoints. In particular a targeted group cannot be full. Thus, with $f$ full groups, the extra $f$ vertices are paid for by $f$ different unavailable units. We get $\alpha\le A$. Conversely all units can take ordinary choices with no full groups, so $\alpha=A$. This reasoning uses no assumption that an incomplete active selection follows a valid specification.

## 2. How to make a target unavailable

For each layer able to target a unit $u$, give $u$ a coordinate taking values in $[k]$ for the indicated number $k$ of tests of that layer. A data vertex has one variant for every pair of coordinate values, one for each layer that can target it. An ordinary slot of a group in the first two layers has variants for its unit's single coordinate. In an active slot take variants for every combination of the coordinates of the incident path edges. The third layer needs no variants. In all these cases the alternatives still lie in one clique per slot.

Each test $j$ of a layer is performed by one designated active slot in every group of that layer. A label in this slot specifies a subset $S$ of eligible target units. Join that label, in all its variants and copies, to every lower vertex whose variant takes value $j$ for a unit of $S$. We say the test marks those units at coordinate value $j$. When all $k$ tests of a full group mark the target, that unit is unavailable as required, including both endpoints in the case of a path edge.

For the lower bound we arrange that **every unit which is not a target** has, separately in each applicable layer, some value not marked by any of our active groups. Call these values free. This leaves an available variant in every untouched data unit and on every ordinary slot and active path vertex we need, before accounting for pins. A path vertex uses the two free values of its incident units if it has two. There are at most a constant number of variants per label. Only edges described in the construction are inserted.

## 3. Certificates and sharing information

We spell out how to impose the conditions on full groups by graph edges. All identity strings and field elements below need $O(\log N)$ bits. Units in each target universe are numbered by distinct integers starting at 1.

**Boolean checks.** To implement a Boolean circuit put one slot for each wire with the two possible values, and a slot for each gate labelled by its constant-size truth table of valid local assignments. Require agreement with the incident wire slots by edges, and restrict required outputs to 1. Constants and copies of bits work the same way. A slot labelled by an integer or tuple can expose any of its bits to a wire by the same consistency condition. An assignment satisfying the checks gives a compatible vertex in every slot, and using all slots forces satisfaction. Comparisons of $O(\log N)$-bit integers, and additions, products and reductions modulo a fixed $O(\log N)$-bit prime, cost $`\mathop{\mathrm{polylog}}N`$ slots of bounded alphabet by ordinary binary algorithms. These are descriptions of finite graphs. No assumption on the time to find an independent set is involved.

**Stored tables.** An arbitrary fixed list of at most $M$ records of $O(\log N)$ bits can be read by $`\mathop{\mathrm{polylog}}N`$ slots of alphabet $O(1+\sqrt M)$. Store the list in a square array of side $\lceil\sqrt M\rceil$, with an extra validity bit. Pick a row and column in separate slots. For each output bit, use another slot with labels (column, bit). Require column agreement and require the bit to be the entry for the chosen row and that column by incompatibilities with the row slot. Expose the bits as above and check validity. This implements arbitrary lookups even for a list having no short formula.

**Sorted lists.** Layers two and three each use the following rule within that layer. If it has $g$ groups and target universe $[m]$, every full group carries a sorted list

```math
 0=z_0,\ z_1,\ldots,z_g,\ z_{g+1}=m+1.
```

The entries $z_1,\ldots,z_g$ consist of strictly increasing valid targets followed by zero or more copies of $m+1$. A full group selects an index $a\in[g]$ and checks that $z_a$ is its own valid target. All checks are made inside the group. For example use one index slot with $g$ labels, a binary representation of the index, and conditional equality tests at all $g$ positions. Across groups in this layer require consistency of corresponding list bits, and disallow equal selected indices. The list uses $`O(g\mathop{\mathrm{polylog}}N)`$ slots. Apart from the index slot, bounded alphabets suffice. Thus different full groups in this layer always specify different targets. Conversely any assignment of distinct targets to any subset of groups is possible as far as these checks are concerned. List the targets in order, then assign their indices, independently of the group numbering.

To exclude duplication between layers one and two, a full first-layer group with data target $x$ must give an index $`a\in\{0,\ldots,g\}`$ and two numbers $l,r$ with $l\lt x\lt r$. For each bit of $l,r$ use a slot labelled (index, bit), requiring the index to agree with a single index slot. If its index is $a$, require agreement of that bit with the corresponding bit of $z_a,z_{a+1}$ respectively in **every** second-layer group, by edges to those particular bit slots. Here $g$ is the number of second-layer groups, and data identifiers are the same as in their list. This uses only $`\mathop{\mathrm{polylog}}N`$ slots with alphabets of size $O(g)$. A full second-layer group forces the two endpoints to be consecutive in the common list, making equality of targets impossible. If there is no full second-layer group, duplication across those layers is already impossible. For a desired disjoint assignment with empty second layer use the gap between the two sentinels. No other two layers share target units.

## 4. The first layer

Use the records of the [packing lemma](packing.md), with the $N$ points identified with data units. There are $G=\lceil N^{0.56}\rceil$ groups in this layer. A full group must choose a record assigned to it, specifying its data target $x$ and its two symbols. Check this by the stored table construction and apply the first-layer comparison from Section 3. An empty table has no valid record. It can be implemented by a circuit with an impossible output condition and nonempty slots.

Use two tests. The respective test slots carry the two symbols of the record, verified by their bits. Each marks the entire support of its symbol at the corresponding value, so both mark $x$. Between different groups of this layer, disallow a pair of first-test symbols whose supports intersect. This ensures different targets among full groups. For a packing furnished by the lemma all these incompatibilities are avoided. Moreover, on any data point outside the packed targets, at least one of the two values stays free. Indeed the two supports of a record intersect only at the target, and different records in the packing have disjoint support unions.

Every first-layer active label uses one representative per variant. Every ordinary slot has $D=\lceil N^{0.22}\rceil$ representatives per variant. There are $`\mathop{\mathrm{polylog}}N`$ active slots per group, padded with harmless singleton-label slots to a common length of at least two. The record lookup costs an alphabet of $O(N^{0.34})$ per slot. The comparison uses $O(N^{0.325})$ labels per slot by the parameters below. Each symbol slot uses at most $\lceil N^{0.435}\rceil$ labels. This layer therefore uses

```math
 O(N^{0.56+0.435}\mathop{\mathrm{polylog}}N)=o(N)
```

vertices, counting all variants and ordinary representatives. The graphs are defined in order. Slot counts, including any padding, are fixed before numbering these units as targets of the next layer. The length of identifiers can be fixed in advance, for example at $\lceil 3\log_2 N\rceil$ bits, by the size bounds here and below.

## 5. Polynomial tests in the upper layers

Use parameters as follows. Here $g$ is the number of groups, $p$ a prime between $N^\beta$ and $3N^\beta$ (which exists for large $N$), and $L=\lceil N^\gamma\rceil$ for layer 2 or $L=2\lceil N^\gamma\rceil$ for layer 3.

| Layer | $g$ | $\beta$ | $\gamma$ | Eligible units |
| --- | --- | --- | --- | --- |
| 2 | $\lceil N^{0.325}\rceil$ | $0.33$ | $0.33$ | Data and layer 1 |
| 3 | $\lceil N^{0.22}\rceil$ | $0.23$ | $0.54$ | Layer 2 |

Within each layer use $k=600$ tests. Both target universes have at most $2N$ units for large $N$. Write the identifier of a unit $x$ in base $p$ and use its digits as coefficients of $P_x\in\mathbf F_p[X]$. Distinct units give distinct polynomials of degree at most 6. A full group carries its sorted list as in Section 3. Test $j$ has a slot labelled by $(z,w)\in\mathbf F_p^2$, checked by the circuit to satisfy

```math
 w=P_x(z)
```

for its specified target $x$. It marks all $y$ with $P_y(z)=w$. The choices of $z$ at different tests are unrestricted. Every test marks $x$.

Provide $L$ representatives of each ordinary label and each bounded or index circuit label, per variant. In a test slot provide $\lceil 4L/p\rceil$ representatives of each pair per variant. Thus even if a group has fewer than $L$ pins, in each test for any prescribed $x$ at least $3p/4$ of the arguments $z$ still have a representative of $(z,P_x(z))$ in **every** variant. Each discarded argument costs at least $\lceil4L/p\rceil$ different pins. This leaves the choice of variants open until markings from above are known. In the circuit slots every desired label still has a representative in every variant.

Given any assignment of distinct targets to at most $g$ groups with fewer than $L$ pins each, we can realize those specifications and simultaneously leave a free value on every other eligible unit. For each group and each test independently choose a uniform remaining argument. For $y\ne x$, the chance of marking $y$ in one test of the group is at most $8/p$ by the polynomial root bound. The chance that some other unit has no free value is at most

```math
 2N (8g/p)^{600}=o(1)
```

by independence between tests and the union bound over groups for each test. This argument is for a given set of pins and assignment. The graph contains the choices for all of them, so no union bound over pin sets is needed.

Each group has $`O(g\mathop{\mathrm{polylog}}N)`$ slots, most with bounded labels. The single large index slot has $g$ labels. Include the ordinary mode with one fewer slot than the active mode as before. Each group has $`O(gL\mathop{\mathrm{polylog}}N+p^2+pL)`$ vertices. The total exponents in the two layers are bounded by

```math
 \begin{aligned}
  &\max(2\cdot0.325+0.33,\ 0.325+2\cdot0.33,\ 0.325+0.33+0.33)=0.985,
  \\ &\max(2\cdot0.22+0.54,\ 0.22+2\cdot0.23,\ 0.22+0.23+0.54)=0.99
 \end{aligned}
```

up to polylogarithmic factors. The number of variants per label is bounded by $600^2$. This proves the size claims in sequence, first for the second layer and then for the third.

These rules complete the graph. The only edges between layers are those specifying markings and the consistency of first-layer gap certificates with second-layer lists. All ordinary selections without active groups can indeed coexist. The target and distinctness checks verify the upper bound in Section 1.

## 6. Avoiding any $H$ pins

Fix a set of at most $H$ pins. We specify which groups to fill and which units they will target, before choosing the final representatives.

1. Let $T$ consist of all data units containing even one pin. Forbid every first-layer group containing even one pin anywhere. Both counts are at most $H$. By the packing lemma fill allowed groups with the selected records for all but fewer than $\lceil N^{0.322}\rceil$ points of $T$.
2. In the first layer call an ordinary unit damaged if its ordinary slot has at least $D$ pins. Every such unit is in a group forbidden at step 1. To the second layer assign all these units and all the uncovered points of $T$. There are at most
   $\lceil N^{0.322}\rceil+H/D=o(N^{0.325})$ assignments. Exclude from use as full groups all second-layer groups containing at least $L_2=\lceil N^{0.33}\rceil$ pins. This loses at most $H/L_2=O(N^{0.21})$ groups, so there is ample room for distinct groups for the assignments. Choose the lists and polynomial tests as in Sections 3 and 5. Complete each full first-layer group's gap certificate, possible because the two target lists are disjoint and those first-layer groups have no pins.
3. In the second layer call an ordinary unit damaged if its ordinary slot has at least $L_2$ pins. Each belongs to a group excluded from full use in step 2. These units are the targets for distinct third-layer groups. Their number is at most $H/L_2=o(N^{0.22})$. Every third-layer group has fewer than $L_3=2\lceil N^{0.54}\rceil$ pins. Choose the third-layer lists and tests by the same argument.

Take ordinary mode in every group not designated full. Omit exactly the targeted units and use all other ordinary slots and data units. In the data units still needed there were no pins. Each ordinary slot still needed has fewer pins than the number of representatives per variant. A group designated full has none of its own ordinary units targeted. Choose the free values from each applicable layer for every unit not targeted, and use the corresponding variants throughout, including at each active slot incident to one or two path edges. All labels needed in these variants have surviving representatives by construction. This gives one independent set avoiding the pins. Its size is $A$, since every omitted unit was paid for exactly once.

## 7. Order and density

There are $2\cdot 600$ vertices in each data unit, and all other layers together contain $o(N)$ vertices. Hence $|V|=1200N+o(N)$, $\alpha=A\ge N$ and $h>H$. For arbitrary sufficiently large $n$ use $N=\lfloor n/1300\rfloor$ and add a clique of the requisite order joined completely to the graph. Its maximum independent set has size at most one, so every maximum independent set of the enlarged graph is an original one. This proves the theorem. $\square$
