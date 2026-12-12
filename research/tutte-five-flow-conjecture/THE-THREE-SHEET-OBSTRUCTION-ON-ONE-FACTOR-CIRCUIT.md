# A single factor circuit obstructs three simultaneous five-flow repairs

In a cubic graph with no proper three-edge-coloring, **every** choice of factor, admissible marks, auxiliary even circulation and factor phases has a circuit on which no three of the four distinguished flows admit a common additive correction. The same circuit works for all four choices of a triple and for every decomposition of the prescribed totals. The Petersen graph attains the surviving bound of two disjoint pairs. This concerns a common correction on each circuit. A single distinguished flow can have an omitted residue even on the obstructing circuit.

## Choosing the auxiliary circulation with prescribed tests on the circuits

Use the [four-sheet construction](FOUR-COMPATIBLE-SECTIONS-AND-THEIR-MATCHING-SAFE-SUMS.md) on a finite simple cubic graph $`G`$. Orient a spanning 2-factor $`F`$ cyclically, with complementary matching $`M`$. Choose an even subgraph $`Z`$ with oriented cycle current $`g`$, marks $`U\subseteq M\cap Z`$, and signs $`t_e=2c_e-5`$ of the centers on factor edges. At a vertex the two signs differ exactly when its matching edge is unmarked. These are the admissibility conditions. The four combinations $`h_i=f_i+2g`$ are nonzero on $`M`$ for every compatible decomposition.

Fix, independently on each circuit, one of two tests.

- On a circuit of the first type prescribe $`t_e=g_e`$ on the **occupied** factor edges, where $`g_e\ne0`$. Passing this test omits residue zero for every sheet.
- On a circuit of the second type prescribe one sign $`\kappa_C`$ on all **unused** factor edges, where $`g_e=0`$. Passing this test omits residue two if $`\kappa_C=-1`$, or three if $`\kappa_C=1`$, for every sheet. Adding the negative of that residue repairs all four.

Write $`\mathcal C_1,\mathcal C_2`$ for the two sets of circuits and $`D`$ for the tested edges and $`B\subseteq D`$ for the physical failures of their prescribed signs. Include isolated vertices in the even subgraph

```math
                 W=(F\setminus D)\cup(M\cap Z).
```

Indeed, starting with $`F\mathbin\triangle Z`$ and toggling each entire circuit of the second type gives $`W`$. Contract its components and retain just the images of $`D`$, with all loops and multiplicities. Let $`T`$ consist of the components of odd order.

**Fixed support.** Fix $`Z`$, its orientation, the circuit types and the signs $`\kappa_C`$. With marks and phases free under the admissibility conditions, the possible failures are exactly the $`T`$-joins of this multigraph. Each arises in $`2^s`$ ways, where $`s`$ is the number of nonisolated circuits of $`W`$. The statement permits every admissible marked set, including ones whose image after contracting $`F`$ is not a forest.

For the proof, let $`J`$ consist of $`U`$ and the factor edges with $`t_e=1`$. The phase rule is $`\partial J=\mathbf 1`$ over $`\mathbb F_2`$. Once $`B`$ is specified, the values of $`J`$ on $`D`$ equal the prescribed positive signs toggled on $`B`$. Its values on $`M\setminus Z`$ are zero. The free edges are exactly $`W`$. The positive targets alone have even boundary after contraction. To see this, write $`[C]`$ for the oriented unit circulation on a factor circuit and form the integral circulation

```math
 g+\sum_{C\in\mathcal C_1}[C]
   +\sum_{C\in\mathcal C_2}(1+\kappa_C)[C].
```

On a cut of a $`W`$ component this is zero except on its positive-target edges, on which it is two in the factor orientation. Hence $`B`$ must have odd boundary exactly $`T`$ in the contraction. Conversely that condition leaves an even number of parity demands in each component of $`W`$. Solve them on a spanning tree. A circuit has two solutions and an isolated site has one. This gives both the count and a construction. When feasible, a minimum-cost choice for nonnegative edge costs follows by a shortest $`T`$-join. This extends the [unshifted parity calculation](OPTIMIZING-UNSHIFTED-FOUR-SHEET-ZEROS-BY-PARITY-JOINS.md) to any prescribed mix of the two tests.

**Global choice.** For every fixed $`F`$ and every prescribed assignment of the two tests and their uniform signs, varying $`Z,U`$ and the phases gives precisely the zero sets of Klein-group flows nonzero on $`M`$. In particular a proper three-edge-coloring suffices to select $`Z`$ constructively for *any* such tests, while a cubic graph without one can pass no choice of tests on all circuits.

To prove this, keep $`W`$ as one binary coordinate of a Klein flow. Off $`W`$ prescribe the other coordinate to be one except on $`B`$, where it is zero. On each component of $`W`$ the physical boundary width has the parity of its order by cubicity. Extending the second coordinate to an even subgraph therefore requires exactly the same $`T`$-join condition. Conversely start with any Klein flow nonzero on $`M`$, let $`W`$ be its first coordinate support and take

```math
            Z=W\mathbin\triangle\bigcup_{C\in\mathcal C_1} C.
```

Then $`D=F\setminus W`$ and $`M\cap Z=M\cap W`$. Orient $`Z`$ arbitrarily and apply the fixed-support construction to its prescribed zero set. A nowhere-zero Klein flow on a cubic graph is a proper three-edge-coloring in the three nonzero group elements.

## Four physical edges on a circuit

Return to **fixed** admissible data. Partition each factor circuit into four classes

```math
 A_C^\pm=\{e\in C:g_e\ne0,\ t_eg_e=\pm1\},
 \qquad I_C^\pm=\{e\in C:g_e=0,\ t_e=\pm1\}.
```

Choose any one of the four classes independently on each circuit. Their union is the exact physical zero set of a Klein flow nonzero on $`M`$. Indeed choose the first test and, if necessary, reverse the phase on that ring to make the selected occupied class its failure set. For a selected unused class choose the second test and its appropriate sign. These choices preserve the given $`g`$ and marks, and the parity argument constructs the Klein flow. In particular the union is a matching, since two zeros at a cubic site force the third edge to vanish.

Let $`\omega_{\mathrm{w}}(G)`$ be the minimum number of odd-order components of a spanning even subgraph, counting isolated vertices. Each failure set meets every odd-order component of its $`W`$ with odd boundary. Choose the smallest class on each circuit. Then

```math
 \sum_C \min\{|A_C^+|,|A_C^-|,|I_C^+|,|I_C^-|\}
                      \ \ge\ \left\lceil\omega_{\mathrm{w}}(G)/2\right\rceil .
```

The left side counts the maximum number of edge-disjoint groups of four edges, each group on one circuit and using each class once. It is also at least the **flow resistance** $`r_f(G)`$, the smallest number of edges whose removal leaves a nowhere-zero Klein flow. Indeed deleting the chosen smallest classes leaves just such a flow. In a non-three-edge-colorable cubic graph $`r_f(G)\ge1`$, so each admissible assignment has at least one group. Cyclically five-edge-connected graphs of ordinary resistance two already have unbounded flow resistance. [Weak oddness of cubic graphs](https://arxiv.org/abs/1602.02949) · [Mattiolo, Negrini and Pagani, Theorem 1.1](https://arxiv.org/pdf/2604.22501#page=2)

There is also a linear lower bound at **cyclic edge-connectivity six**. The graphs of Lukoťka, Máčajová, Mazák and Škoviera on $`99r`$ or $`99r+1`$ vertices require at least $`r`$ vertex deletions for a proper three-edge-coloring. Deleting the two endpoints of each selected zero edge of a Klein flow leaves a proper three-edge-coloring by its three nonzero values. Every choice of the factor, marks, auxiliary circulation and phases on these graphs therefore contains at least $`\lceil r/2\rceil`$ edge-disjoint four-edge groups. The groups can share a factor circuit. [Lukoťka et al., Section 9](https://arxiv.org/pdf/1212.3641#page=16)

On one such group the four sheet values on the $`A_C^-`$ edge are all zero. On the $`A_C^+`$ edge they are two ones and two fours. On the $`I_C^-`$ edge three sheets carry three and the remaining sheet one. On the $`I_C^+`$ edge three carry two and the remaining sheet four. These multiplicities follow directly from the four prescribed totals. The union of the residues of **any three sheets** on these four physical edges is the entire field. No common shift can repair them there.

For a pair of sheets, residues zero, two and three are already present. The two sheets can share a correction only if they have equal values on **every** $`A_C^+`$ edge on **every** circuit containing all four classes. Otherwise one such circuit already contains both one and four on that edge. Each positive occupied edge splits the four labels into two pairs according to these values. A common pair therefore requires all these splits to coincide, since distinct partitions of four labels into two pairs have no pair in common. At most the two disjoint pairs of one partition can share corrections globally. Each pair may use its own correction on each ring.

The [exact verifier](verify_three_sheet_obstruction.py) gives a Petersen example with the two pentagons as factor, a single marked spoke and one compatible decomposition. One pair omits zero on the outer ring and four on the inner, and the other pair omits zero and one respectively. Their shared shifts give four physical nowhere-zero flows, two for each choice of shifts. This attains the pair bound while every triple fails on the same inner pentagon. The theorem applies without a cyclic-connectivity assumption, hence in particular in a hypothetical cyclically six-edge-connected minimum five-flow counterexample. Any success there must use sheet-dependent omitted residues if three distinguished sheets are to be repaired.
