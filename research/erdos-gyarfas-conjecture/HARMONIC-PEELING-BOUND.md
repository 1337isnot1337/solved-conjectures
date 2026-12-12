# Erdős–Gyárfás conjecture: a density bound for pair and triple neighborhoods

**Status:** partial counting theorem, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Extends [the Hall-halving obstruction](HALL-HALVING-OBSTRUCTION.md).

Keep its hypotheses: $`B`$ is a bipartite subgraph of a minimum-order counterexample $`G`$, $`U`$ lies on one side, $`m=|U|`$, and $`2m-1<|G|`$. Let $`n_d`$ count opposite-side vertices with exactly $`d`$ neighbors in $`U`$. Write $`\phi(d)=\sum_{r=2}^d 2/r`$ for $`d\ge2`$ and $`\phi(0)=\phi(1)=0`$. Then for $`m\ge4`$
```math
                     \sum_d n_d\phi(d)\ \le\ 3(m-4)+\frac{14}{3}.
```
The inequality is strict when $`m>4`$. If every opposite-side neighborhood in $`U`$ has size at most three, the sharper integer inequality is
```math
                      3n_2+5n_3\ \le\ 8m-18 .
```
When only pair neighborhoods are usable, the direct bound $`n_2\le2m-4`$ also holds for $`m\ge4`$; the displayed mixed inequality is not a replacement for that stronger specialized bound.

## Proof

At any current subset $`S\subseteq U`$ of order at least two, the Hall-load obstruction finds a vertex $`x`$ of load less than three. Remove $`x`$, and iterate while $`|S|>4`$. The potential $`\sum_y\phi(|N_B(y)\cap S|)`$ decreases by exactly $`L_S(x)`$, since each incident opposite-side vertex with current degree $`r\ge2`$ loses $`\phi(r)-\phi(r-1)=2/r`$; all other terms are unchanged. Thus the charges telescope, irrespective of the order of removal. When the input has only pair and triple neighborhoods, each charge is a multiple of $`1/3`$, so being below three bounds it by $`8/3`$. Equivalently an original pair neighborhood contributes one total unit as its first left endpoint is removed and an original triple contributes $`2/3+1=5/3`$ upon losing its first two left endpoints (including any charge accounted for in the retained potential).

On the last four vertices, no two opposite-side neighborhoods can contain the same pair, since that would make a four-cycle in $`B`$. If one has all four, it is the only usable one, of potential $`1+2/3+1/2=13/6`$. If one has three, no other triple is possible (two triples on four vertices share a pair), and at most three additional pairs can occur, so the potential is at most $`5/3+3=14/3`$. If all usable neighborhoods are pairs, form the simple projected graph with one edge per label. It has no four-cycle: such a cycle lifts to an eight-cycle in $`B`$, also forbidden. A simple graph on four vertices with five or six edges has a four-cycle (it contains $`K_4`$ minus one edge). This case has potential at most four. Combining the base with the preceding charges proves both bounds. In the pure-pair case each removal instead costs at most two and the base costs at most four.

## Comparison and gap

For a set of high-degree vertices whose opposite-side neighbors are cubic and each has at most two high neighbors, the test reduces to the pure-pair projection. It gives no proportional improvement in that regime; related additive refinements are in [Loevseth's excess-degree work](https://github.com/ZackaryLoevseth/erdos-64-excess-degree-bounds) and the underlying comparison is [Ducoffe–Dumitru's](https://arxiv.org/html/2609.28594v1). The mixed inequality is useful only if a candidate subgraph has sufficiently many neighborhoods of size three or higher. For instance, a cubic bipartite full side with only triple neighborhoods is not automatically excluded: its two classes have equal order and $`n_3=m`$ is compatible with the asymptotic bound $`5n_3\le8m-18`$. No identical mixed potential bound was verified in searches on projection and peeling, and no priority claim is made. The next gap is forcing a suitable high-overlap bipartite piece from a general minimum counterexample.
