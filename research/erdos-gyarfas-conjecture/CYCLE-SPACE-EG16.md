# A parity criterion via paths and complementary forests

Worker eg16, 12 December 2026. Research note for [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
The [Erdős–Gyárfás problem](https://www.erdosproblems.com/64) asks whether every nonempty finite simple graph of minimum degree at least three contains a simple cycle of length $`2^k`$ with $`k\ge 2`$. The criterion below is exact on the family of all subgraphs. I do not know how to force a subgraph satisfying it using minimum degree. No claim of a resolution, priority or independent review.

## Two path counts

In a finite simple graph $`G`$ let $`D(G)`$ count unordered collections of pairwise edge-disjoint simple cycles of power-of-two length, including the empty collection. Distinct cycles may share vertices.

For a set $`L`$ of positive integers let $`A_L(G)`$ count unordered collections of nonempty simple paths, taken up to reversal, subject to the following rules.

1. Path lengths in edges belong to $`L`$. No edge is used twice.
2. All terminal vertices of the paths are distinct. A terminal of one path may be internal to another.
3. Deleting all path edges leaves a spanning forest. Each tree, including any isolated vertex, contains an even number of terminals.

The third rule can equivalently count the odd-degree vertices of $`G`$ in each tree, by summing degrees modulo two over that tree. Write

```math
L_1=\{2^j-1:j\ge 1\},\qquad L_2=\{2^j-2:j\ge 2\}.
```

**Proposition.** For all such graphs,

```math
D(G)\equiv A_{L_1}(G)\equiv A_{L_2}(G)\pmod 2.
```

In particular, a power-of-two cycle exists in $`G`$ if and only if some subgraph $`J`$ has $`A_{L_1}(J)`$ even, and likewise for $`L_2`$. For the reverse test take a single such cycle as $`J`$, so $`D(J)=2`$. If there is no such cycle, every subgraph has $`D(J)=1`$.

In a cubic graph two paths sharing a vertex would have to use it as a terminal and an internal vertex, since the other possibilities require four edges or a repeated terminal. This would isolate a terminal in the complement, violating the forest rule. Thus the path edges form a spanning linear forest when unused vertices are included as singletons. Its component orders lie in $`\{1,2,4,8,\ldots\}`$ or $`\{1,3,7,15,\ldots\}`$ respectively, and every complementary tree has even order. If the two spanning forests have $`a`$ and $`b`$ components on $`n`$ vertices, then $`a+b=n/2`$.

## Weighted identity

Work over a commutative ring of characteristic two. Put $`U=1+\sum_{i\ge 1}u_i z^i`$ with $`u_1=1`$ and let

```math
p_\ell=[z^\ell]\frac{zU'(z)}{U(z)}.
```

Sum over the cycle collections above, now allowing all lengths, and over the path collections with all positive lengths allowed and the same two remaining rules. Then

```math
\sum_{\mathcal C}\prod_{C\in\mathcal C}p_{|E(C)|}
 =
\sum_{\mathcal P}\prod_{P\in\mathcal P}u_{|E(P)|+1}.
```

Here is a proof that keeps track of both simplicity and connectedness.

**Weight on a circuit.** Arrange $`\ell`$ distinct visits in cyclic order. Choose a nonempty set of gaps to cut. Each resulting tile of $`i`$ visits contributes $`u_i`$. In particular a single tile has $`\ell`$ possible starting gaps. The tile containing a fixed visit has $`i`$ choices of its position relative to that visit. The remaining tiles form an ordered sequence. The generating series is therefore $`zU'(z)/(1-(U(z)-1))=zU'(z)/U(z)`$. Reversing the reading direction preserves the sum.

**Pairing count.** Choose an even edge set and at each vertex pair its chosen incidences. This decomposes the set into unoriented closed trails. Tile their visits independently as above. First group by the partition of the edges into the edge sets of the trails. For any one part with degree $`2d\ge4`$ at a vertex $`v`$, fix the pairings elsewhere in that part. A closed piece missing $`v`$ prevents completion to one trail. Otherwise the cut produces $`d`$ strands between the $`2d`$ incidences. There are

```math
2^{d-1}(d-1)!
```

pairings making a single trail. Fix one strand with a direction and order and orient the others successively. This counts each pairing once. The number is even, and the summed tiling weight of that trail depends only on its length. Each nonsimple part thus contributes zero. A simple cycle admits one pairing, which gives the left side, including the empty choice.

**Regroup by the tile interiors.** Mark precisely the edges internal to tiles. The marked edges together with the prescribed transitions inside the tiles give unordered open trails, one per tile of at least two visits. A trail of $`s`$ edges has weight $`u_{s+1}`$. The unmarked chosen edges $`T`$ run between tiles. Write $`a_v`$ for the number of open trail ends at $`v`$ and $`b_v`$ for its degree in $`T`$. Attach the ends injectively to those incidences of $`T`$ and pair the remainder as singleton tiles. These choices recover the original pairings and cuts uniquely. When $`b_v\ge a_v`$ and $`b_v-a_v`$ is even, their number is

```math
\frac{b_v!}{(b_v-a_v)!}\,(b_v-a_v-1)!!,
```

with $`(-1)!!=1`$. Otherwise it is zero. Hence the count is odd precisely when $`a_v\le1`$ and $`b_v\equiv a_v\pmod 2`$. In particular all trail ends are distinct.

A trail with distinct ends and a repeated vertex still cancels. Fix its edge set and ends and add a distinguished auxiliary edge between the ends, permitting a parallel edge. A one-circuit pairing of the augmented set gives exactly one open trail up to reversal on deleting that edge, and conversely. A repeated vertex now has degree at least four. The same even pairing count applies. The attachments just counted depend only on the ends and the unused edges. Thus the surviving trails are simple paths, with one ordering up to reversal.

**Unmarked choices.** In the full graph of unused edges one must choose $`T`$ with odd-degree set equal to the terminals. If this graph contains a cycle, toggling its edges pairs the choices without fixed points. In a forest the boundary equation has one solution exactly when each component contains an even number of terminals, by stripping off leaves. This proves the weighted identity.

## Specialization

Over $`\mathbb F_2`$ set $`H=\sum_{j\ge0}z^{2^j}`$. Then $`H^2+H=z`$ and $`H'=1`$. Both

```math
U=1+H,\qquad U=(1+H)^{-1}=H/z
```

have $`zU'/U=H`$, giving $`L_1`$ and $`L_2`$. More generally $`U=(1+H)R(z^2)`$ for any formal series with $`R(0)=1`$ leaves the cycle weights unchanged. The path identity holds even with indeterminates in $`R`$.

## Checks and limitation

[Direct enumeration](verify_cycle_space_eg16.py) counts the two sides independently using only the Python standard library. Run `python3 verify_cycle_space_eg16.py` from this directory. On 12 December 2026 all 1,099 labelled simple graphs of orders one through five passed, as did these controls.

| Vertices | Edges | Cycle collections | First path count | Second path count |
| --- | --- | --- | --- | --- |
| 6 | 15 | 376 | 0 | 0 |
| 7 | 8 | 4 | 108 | 30 |
| 8 | 8 | 2 | 98 | 28 |
| 10 | 15 | 13 | 469 | 261 |

The last graph is cubic and the three counts are odd. Evenness on the whole graph alone cannot be forced by minimum degree three. A counterexample would require oddness on **every** subgraph for **every** admissible choice of the series above.

## Comparison and scope, screened 12 December 2026

[Erdős, 1995, p. 174](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0) gives the original question. [Ducoffe and Dumitru, v1](https://arxiv.org/abs/2609.28594v1) prove structural and finite-order restrictions. The [abelian cover result](../../results/erdos-gyarfas-abelian-covers/) and [binary rank projection](BINARY-RANK-PROJECTION.md) concern different settings. No assumption of cubicity, a boundary cut or an abelian cover enters the identity.

The nearest cycle-space work I located is [feixing-Aemeath's algebraic report](https://github.com/feixing-Aemeath/erdos-gyarfas-lean4/blob/c13e1fc801b9072482623ad14e53d91e13b2a0e6/reports/report_algebraic.md), including the marked-circuit parity calculation, and [Michael Devine, v1](https://doi.org/10.5281/zenodo.25075222), including Corollary 5. Divisibility of total support size alone allows several cycles. A girth bound excludes this ambiguity below twice the girth. Here the weight is applied to each individual simple cycle, at the cost of the unresolved parity test. [Enamakel's research log](https://github.com/senamakel/math-superagent/blob/f0b35053424007d21d71363ce4ed73e0c8baca9e/workspace/conjectures/erdos-gyarfas-run2/research/approaches/cycle-space-odd-part.md) records related obstructions to recombining supports. [MathLab, sponsored by Chengyi Fang, Hexagon v1](https://hexagonmath.org/pdf/2612.01080v1) and [Zenodo v2.0.0](https://doi.org/10.5281/zenodo.25118064) use further structural and projected tests.

The search included versions and linked records on GitHub, arXiv, Hexagon Math, Zenodo, DataCite and OpenAIRE. Search terms included variants of the problem name and number, cycle space, even subgraph, dyadic support, binary rank, simple circuit, symmetric difference, path cover, linear forest, circuit partitions and cyclic tilings. Pairings of incidences are standard in the [circuit partition polynomial](https://janos.cs.technion.ac.il/COURSES/236603-11/gp-cat-04-2011.pdf#page=17). This is a bounded comparison. In particular the search cannot rule out related identities under other names, unpublished work, unindexed code, or inaccessible versions.
