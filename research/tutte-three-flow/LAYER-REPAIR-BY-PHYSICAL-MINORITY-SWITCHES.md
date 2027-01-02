# Layer repair by physical minority switches

A ternary flow on a quintic graph has exactly one minority incidence at every vertex. For three witnesses with disjoint zeros, the [four-layer repair](REPAIRING-PUNCTURE-FLOWS-BY-CHANGING-THE-LAYER-CHARGES.md) determines a list of admissible minority incidences at each physical vertex. One binary vector space then answers the global sewing question. A spanning set of actual switches at distinct vertices guarantees a repair whenever the target passes a linear parity test. In general a matroid rank calculation eliminates part of the graph exactly.

The quintic setting suffices for a descent from an arbitrary counterexample. Minimize the number of vertices, then the number of edges, among loopless four-edge-connected multigraphs without a three-flow. Parallel edges allow their endpoints to be identified and then lifted, since the sum of two nonzero ternary values can be any residue. A degree-four vertex can be completely split off while preserving four-edge connectivity on the other vertices. At degree at least six, one admissible split preserves the connectivities of all other pairs, and the remaining singleton cut has width at least four. A flow lifts over either operation by sending the replacement current through the original two-edge path. The order or its edge tie-break decreases. Consequently the chosen minimum is simple and quintic. Contracting any edge in it gives a flow on the quotient; pulled back to the remaining edges this is a private-zero flow, since a nonzero required current on the contracted edge would repair the minimum. Thus triples at arbitrary distinct punctures are available. The conclusions below apply to any such triple, without asserting that a minimum supplies a triple satisfying the sufficient rank condition. [Full splitting reduction and source](REMOTE-WALLS-IN-A-MINIMUM-OBSTRUCTION.md).

## Recovering the allowed minority from the incidences

Let the witnesses be $`f_1,f_2,f_3`$. Each ordinary edge is in one tetrahedral layer; a marked edge lies in two. Write $`t_{ie}=1`$ for the ordinary occurrence in layer $`i`$, $`t_{ie}=-1`$ for each occurrence of a mark and $`t_{ie}=0`$ otherwise. Put $`s_i(v)=\sum_{e\ni v}t_{ie}`$ and let $`\alpha=\partial(f_1f_2f_3)`$ be the common old layer divergence. The exact local list $`L_v`$ consists of those incidences $`h`$ at $`v`$ satisfying

```math
  s_i(v)+t_{ih}=0\pmod 3\quad\Longleftrightarrow\quad\alpha_v=0
              \qquad\text{for every layer }i.                         \tag{MS1}
```

Indeed, orient the trial physical currents outward at $`v`$ and write them as $`+1`$ at the four majority incidences and $`-1`$ at $`h`$, up to simultaneous reversal. The unique layer contribution to a given physical output is its value on a singleton occurrence and its negative on each of the two marked occurrences. Hence its reconstructed divergence is $`s_i(v)-2t_{ih}\equiv s_i(v)+t_{ih}`$. At an uncharged vertex every layer must conserve. At a charged vertex every reconstructed divergence must be nonzero, and these four values necessarily sum to zero because their physical sum conserves. In both cases these conditions suffice: put the recovered divergences on the hub edges. Their total at each hub is zero by summing the physical layer divergences, and conservation on every cycle-matroid block follows. Thus a full flow is counted by the layer construction exactly when its minority belongs to $`L_v`$ at every vertex.

Away from mark endpoints the lists have a simple description. Read all three witnesses outward and independently normalize their majority signs to $`+1`$. This only permutes the four ordinary projective directions. If their minorities coincide, all edges have one direction, $`\alpha_v=0`$ and all five choices work. With two distinct minority positions the other three incidences have the common majority direction. The two exceptional columns are opposite and have a second direction, so $`\alpha_v=0`$ and exactly these two minority positions work. With three distinct positions the two unused incidences have the common majority direction, and the three selected positions give the three other directions. The product of outward signs is then positive twice and negative three times, so $`\alpha_v\ne0`$. Equation (MS1) excludes the two repeated-direction positions and accepts the three singletons. At a marked endpoint (MS1) takes just five local tests.

## An exact binary circuit for a physical repair

The following calculation applies to *any* list of allowed minority incidences on a connected loopless quintic graph $`G`$. An empty list precludes a repair. Write $`V=\mathbb F_2^{E(G)}/\mathrm{Cut}(G)`$, put $`g_e=[\mathbf 1_e]`$, and choose a base incidence $`e_v\in L_v`$. Define

```math
   D_v=\{g_e+g_{e_v}:e\in L_v\},\qquad
   t=[\mathbf 1]+\sum_v g_{e_v}.
```

Each $`D_v`$ contains zero and a single choice from it changes at most one physical minority. A full flow with the given lists exists precisely when

```math
                        t\in\sum_v D_v .                              \tag{MS2}
```

Here the sum is the set of actual sums with one summand per vertex. For selected minorities $`h_v`$, let $`m_v`$ be the majority bit at $`v`$. Opposite outward signs at the ends of every edge $`e=uv`$ require
$`m_u+m_v=1+[h_u=e]+[h_v=e]`$ modulo two. These equations are solvable exactly when their right side is a cut. This gives (MS2). For each feasible choice there are exactly two physical flows, obtained by propagating the majority bits along a spanning tree and choosing the root bit either way. Thus twice the number of successful selections of **incidences** is the full positive layer count, even if distinct incidence choices produce equal vectors in $`V`$.

If $`t\ne0`$, put one column in a binary vector matroid for every actual nonzero switch, colored by its vertex, and add the distinguished column $`t`$. A repair exists exactly when a circuit through that column uses at most one other column of each color. If the switches in a successful sum are dependent, they contain a binary circuit. Discard its columns, which sum to zero, and repeat. A minimal successful sum therefore gives the claimed circuit, and conversely its support gives a physical repair. The minimum number of changed vertices equals the length of a shortest such circuit minus one. When $`t=0`$ the base choices already give two flows.

Write $`U_v=\mathop{\mathrm{span}} D_v`$ and $`U_S=\sum_{v\in S}U_v`$. One absolute obstruction is $`t\notin U_{V(G)}`$. It has a physical witness: a binary Eulerian edge set $`C`$ for which all edges in each $`L_v`$ have the same membership in $`C`$ and

```math
                    |C|+|\{v:e_v\in C\}|\equiv 1\pmod 2 .
```

Indeed the dual of $`V`$ is the physical binary cycle space, and these are exactly the conditions for its linear functional to kill all switches while detecting $`t`$. This certificate and (MS2) are independent of the base choices after translating their coordinates.

## A rank certificate and exact reduction

Take the largest $`S\subseteq V(G)`$ minimizing $`\dim U_S-|S|`$. It exists uniquely because rank is submodular and minimizers are closed under unions. For every $`A\subseteq S`$,
$`\dim U_A+|S\setminus A|\ge\dim U_S`$. The independent transversal theorem gives a basis of $`U_S`$ made of actual switch vectors selected at distinct vertices in $`S`$. Explicitly, apply the independent transversal theorem to the families $`D_v`$ with $`|S|-\dim U_S`$ additional independent dummy vectors, each available in every family. The inequalities are precisely those for a full independent transversal of the augmented families. At most that many dummy vectors can be used, so precisely $`\dim U_S`$ real, independent switches remain. Taking an arbitrary subset of them shows $`\sum_{v\in S}D_v=U_S`$. [Rado, A theorem on independence relations](https://doi.org/10.1093/qmath/os-13.1.83).

Project the target and the remaining actual lists to $`U_{V(G)}/U_S`$, after first testing $`t\in U_{V(G)}`$. A repair exists exactly when these remaining lists realize the projected target. Indeed any success downstairs leaves a residual in $`U_S`$, which the certified switches in $`S`$ fill. In particular $`t\in U_S`$ alone suffices. If $`r=\dim U_{V(G)}`$ and $`\dim U_A+|V(G)\setminus A|\ge r`$ for every $`A`$, actual switches at distinct vertices span the full space and **every linearly consistent target is attained**. For a chosen basis of $`r`$ such switches, fixing arbitrary minorities at every vertex outside its $`r`$ owners leaves exactly one solution among the two selected options at each basis vertex. This gives at least twice the product of the other list sizes in physical three-flows for the actual target.

If $`T=V(G)\setminus S`$ is nonempty, every nonempty $`X\subseteq T`$ satisfies

```math
         \dim((U_X+U_S)/U_S)\ge |X|+1 .                              \tag{MS3}
```

Otherwise $`S\cup X`$ improves the minimum or attains it with a larger set. Thus every remaining vertex has at least three distinct projected choices. Writing $`r'=\dim(U_{V(G)}/U_S)`$ leaves at most $`r'-1`$ sites. Their reachable sums are computed exactly by starting with zero and adding each projected list in turn, keeping at most $`2^{r'}`$ states and at most five transitions per state. A successful state supplies actual sites and switches by tracing predecessors and filling $`U_S`$. This residual consists of incidences of physical vertices; its rank can grow with the graph.

For the three fixed witnesses on the [strict six-vertex example](REPAIRING-PUNCTURE-FLOWS-BY-CHANGING-THE-LAYER-CHARGES.md#a-repair-missed-by-the-fixed-boundary-tests), the lists have sizes $`2,4,2,2,3,3`$. Three sites remain after the rank reduction, in dimension six. Two compatible minority selections give the four physical flows. The [standalone verifier](verify_physical_minority_switches.py) compares the lists, the Eulerian obstruction, the rank reduction and flow counts against direct enumeration. The obstruction and sufficient certificate apply to a fixed triple. It remains open whether a triple with a successful residual can always be found in a minimum graph.
