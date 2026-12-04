# Repairing puncture flows by changing the charges in four layers

Let $`f_1,f_2,f_3`$ be ternary flows on a finite loopless graph with pairwise disjoint zero sets. Let $`F`$ be their union. Apply the [tetrahedral decomposition](NONLINEAR-SUPERPOSITION-OF-THREE-PUNCTURE-FLOWS.md#four-labels-and-one-forest-calculation). An ordinary edge belongs to a single layer with its given nonzero current, and a marked edge in $`F`$ belongs to two layers with opposite currents. All four layers have the same divergence $`\alpha=\partial(f_1 f_2 f_3)`$. We use outgoing minus incoming divergence. A charged site has $`\alpha_v\ne0`$, represented by $`+1`$ or $`-1`$.

The charges can change **individually** while the four layers are sewn. The resulting positive count includes repairs missed both by the common-rule forest test and by every reorientation of the layers with the original common boundary. A physical example below also defeats all three of its two-witness repairs. There is no forest hypothesis on $`F`$.

## A positive count and its local responses

Give each layer its own new hub. Add an edge from that hub to each charged site $`v`$ with value $`\alpha_v`$. Each augmented layer now carries a nowhere-zero flow, by total divergence zero. Split it into its cycle-matroid blocks, keeping every physical occurrence distinct. A flow on the layer is equivalent to an independent flow on every block: conservation holds on each block by stripping pendant blocks at cut vertices, and the union of block circulations conserves.

Independently choose a nowhere-zero ternary flow on each augmented block and sum the four physical contributions after removing the hubs. Denote the ratio of a chosen edge value to its old value by its *sign*, represented by an integer $`\pm1`$. The resulting physical sum is a full three-flow precisely under these two conditions.

* At each marked edge the signs on its two occurrences are opposite. Their original currents were opposite, so the resulting contributions are equal and have nonzero sum.
* At each charged site two of the four hub signs are positive and two negative. Indeed the physical divergence there equals $`\alpha_v`$ times their sum. Four signs sum to zero modulo three precisely when they sum to zero as integers. There is no extra condition at an uncharged site.

Different successful block-flow tuples give different physical flows. An ordinary edge recovers its sole contribution from the output. At a mark of output $`x`$, the only two nonzero ternary values summing to $`x`$ are both $`-x`$. Every hub current is then recovered as the physical divergence of its layer at that site. Thus counting the admissible tuples counts distinct full flows. This includes independently changing each layer at fixed boundary and weighting the four by two plus and two minus signs. It also allows sign assignments that vary from one charge to the next.

For a block $`B`$ write $`q_B`$ for the number of its hub incidences. Their original signed values sum to zero modulo three since the block conserves at its hub. There is no block with $`q_B=1`$. A block with $`q_B=2`$ has two opposite charges, and in every block flow its two hub signs agree. Both signs occur with the same multiplicity by global reversal of that block.

Call a block fixed for the next calculation if it meets a marked edge or has $`q_B\ge3`$. This refers to fixing its boundary signs in one summand of the count. For every such block tabulate the multiplicity of its sign tuples on just its marks and hub edges. Every unmarked block with two hub edges gives one wire in a bipartite multigraph $`J`$ on the charged sites, joining its positive site to its negative site. All unmarked blocks with no charges contribute an independent factor, their total number of flows.

Choose one table row for each fixed block, rejecting rows disagreeing with the opposition rule at any mark. At $`v`$ denote by $`p_v`$ its number of fixed hub incidences and by $`a_v`$ the number of positive signs among them. Each free wire receives one sign, equal at both of its ends. The positive wires must form a spanning subgraph of $`J`$ of prescribed degrees $`2-a_v`$. Count all such subgraphs, with answer zero for an infeasible degree. Multiply this count by the selected row multiplicities, the common multiplicity for each unmarked two-charge block, and the unmarked zero-charge factors. The sum over fixed rows is exactly the number of physical flows obtainable by these augmented layers. In particular each positive summand proves nonvanishing on the original graph.

## A cut test and a bounded representative

For chosen fixed rows put $`d_v=-\alpha_v(2a_v-p_v)`$ as an **integer**. Orient each free wire for reference from its positive-charge end to its negative-charge end. Its signed unit value then has the required physical divergence precisely when the divergence on this oriented wire graph is $`d`$. The fixed rows extend exactly when

```math
                 |d(S)|\le |\delta_J(S)|\quad(S\subseteq V(J)).       \tag{CLW1}
```

Taking $`S=V(J)`$ includes total balance. For sufficiency, the cut inequalities give a real flow in the box $`[-1,1]`$ with divergence $`d`$. Replacing each variable $`y`$ by $`(y+1)/2`$ gives integral vertex demands because $`d_v\equiv p_v\equiv\deg_J(v)\pmod2`$. Integral transshipment gives values zero or one in the transformed box, hence signs in the original box.

Let $`P=\sum_v p_v`$. There are at most $`P`$ terminals with nonzero possible demands. A bound independent of the number of two-charge blocks is

```math
               P\le 4|F|+3\sum_B\max(0,q_B-2).                         \tag{CLW2}
```

At most $`2|F|`$ blocks meet marks, so marked blocks with at most two charges contribute at most $`4|F|`$. Every block with at least three charges satisfies $`q_B\le3(q_B-2)`$. For a fixed terminal bipartition it suffices to check (CLW1) at its minimum cut; $`d(S)`$ is constant for that bipartition. In $`J`$ retain one minimum cut per terminal bipartition and contract the connected components left after deleting the union of these cut edges. Each retained cut has at most $`4P`$ edges by the degree bound. All minimum widths are preserved: contraction can only raise them, and a retained minimizer cannot be split inside a contracted bag. Discard components of $`J`$ without terminals, where zero demands extend. This gives a contraction of the **wire graph** with at most $`4P2^P`$ edges and at most that many plus $`P`$ vertices. It decides every table-row combination. The original wire graph supplies the degree-factor counts if multiplicities are needed. When $`P=0`$ only the mark opposition and the fixed rows remain to be checked.

There is a direct positive criterion. If the fixed rows satisfy the mark opposition and $`d(V(J))=0`$, they extend whenever

```math
             |\delta_J(S)|\ge\min\{p(S),p(V(J)\setminus S)\}
                       \quad\text{for every }S.                       \tag{CLW3}
```

Indeed each of the two quantities bounds $`|d(S)|`$. For instance, if all blocks have zero or two charges, each fixed block can use either uniform sign by reversal and has zero signed charge total separately. A bipartite graph of marked oppositions between blocks therefore gives the required fixed choices, and (CLW3) suffices for a full flow. In this case $`P\le4|F|`$, independently of the size of the charged set.

There is also an exact test if the fixed blocks use only uniform reversals and we want **every** reversal choice compatible with the marks to work. Form the graph on fixed blocks joined by the marked oppositions, and assume this graph is bipartite. In each component $`C`$ choose a reference sign $`t_B`$ alternating across its edges. Let $`D_C(S)`$ be the sum of $`t_B\alpha_v`$ over the hub incidences of blocks $`B\in C`$ at sites $`v\in S`$, using integer signs. Each allowed choice independently multiplies every sign of one component by $`+1`$ or $`-1`$. The largest possible absolute net demand on a given shore is therefore $`\sum_C|D_C(S)|`$. By (CLW1) all these choices extend precisely when this sum is at most $`|\delta_J(S)|`$ on every shore, including the full shore. This uses the actual cancellations within each component and applies also to blocks with more than two charges.

## A repair missed by the fixed-boundary tests

Number the edges of $`K_6`$ lexicographically on vertices $`0,1,\ldots,5`$, directed from smaller to larger label. The following witnesses vanish at $`01,02,13`$ respectively.

```text
012121212212212
101221222121222
122221012222221
```

All four ordinary tetrahedral directions occur, and $`\alpha=(1,-1,-1,1,1,-1)`$. In particular the common-rule forest correction fails at vertex $`4`$, isolated in the marked forest. For the three pairs in lexicographic order, the sum supports admit respectively only ratios $`+1,-1,+1`$ on their two private marks. The difference supports admit the respective opposite ratios. Each of the six supports has exactly two full currents. Thus even the [independently varied two-support tests](SWITCHING-TWO-PUNCTURE-FLOWS-ON-THEIR-COMMON-EDGES.md#two-private-zeros-force-two-rigid-physical-blocks) all fail.

The following table describes simple reversals of the original augmented block flows giving a full repair. A block is specified by the charged sites whose hub edges it contains; its layer number is the tetrahedral label of the earlier decomposition. For this fixture the table lists every block.

| Layer | Charged sites of block | Multiplier |
| --- | --- | --- |
| 0 | 0,1,2,3,4,5 | + |
| 1 | 3,5 | + |
| 1 | 0,1,2,4 | − |
| 2 | 1,4 | + |
| 2 | 0,2,3,5 | − |
| 3 | 1,3 | − |
| 3 | 4,5 | − |
| 3 | 0,2 | + |

The four signs at each charged site split two against two. The mark $`01`$ joins the first and third rows, mark $`02`$ the third and eighth rows, and mark $`13`$ the first and sixth rows. All three oppositions hold. The resulting physical flow is $`122221222222212`$. Its negative is the other repair by block reversals. Allowing arbitrary currents on each augmented block gives four distinct full flows altogether.

The [standalone verifier](verify_changing_layer_charges.py) reconstructs the augmented blocks, checks the fixed-boundary and pair tests, and compares the positive count and the cut criterion with direct physical flow enumeration. In particular arbitrary reorientations inside each **old fixed-boundary** layer with two-plus/two-minus weights produce no flow for these inputs. The construction is a sufficient condition on a general graph; four-edge connectivity alone has not been shown to force the required table rows and cut bounds.
