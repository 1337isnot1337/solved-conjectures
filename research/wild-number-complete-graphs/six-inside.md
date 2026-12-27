# Six colours internal to two teams

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** Suppose a one-factorization of $`K_{16}`$ has a split into two teams of eight with at least **six colours running entirely inside the teams**. After deleting any prescribed point the resulting colouring of $`K_{15}`$ admits ten wild edges. The case of exactly four exceptional colours gives at least **26 distinct winning partitions** at each root. The unrestricted order-15 case of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) remains open.

We use the [same notation, layout construction and overlap method](seven-across.md#earlier-results-and-the-new-case). Call the team containing the prescribed root red and the other blue. An exceptional colour has both crossing and internal edges. After removing six internal colours, the remaining edges inside each team form a perfect matching. Each exceptional colour uses at least one such edge on each team, so there are at most four exceptions. By [Krystian Boruszewski’s three-exception theorem](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/three-exceptions/README.md#what-if-the-deleted-point-is-chosen-in-advance) we may assume exactly four. Each has just one red and one blue edge, and five other colours are entirely crossing. Call a colour regular if it is entirely internal or entirely crossing.

## Choosing the quartet

Label a point by its unique exceptional **internal** colour. Each label occurs twice on each team. Take the root $`z`$ and the other red point $`a`$ with the same label $`Z`$. Their joining edge has colour $`Z`$. Each has one edge to blue in every other exceptional colour.

We choose a blue point $`u`$ labelled $`Z`$ and a blue point $`v`$ of another label $`L`$ such that

1. exactly one of $`au,av`$ has exceptional colour,
2. $`zu`$ does not have colour $`L`$,
3. $`zu,av`$ have different colours, and $`zv,au`$ have different colours.

In one fallback case specified below we use a different pair.

Suppose first that some $`u`$ labelled $`Z`$ has $`au`$ exceptional, of colour $`H`$. Among the six blue points not labelled $`Z`$, exclude the other two exceptional neighbours of $`a`$ and the blue neighbour of $`z`$ in colour $`H`$. If $`zu`$ is exceptional, also exclude the at most two points labelled by that colour. If it is regular, instead exclude the point joined to $`a`$ in that colour. There are at most five exclusions. For any remaining $`v`$, the edge $`av`$ has a regular colour. If $`zu`$ is exceptional, it differs from both the label of $`v`$ and the colour of $`av`$. If $`zu`$ is regular, its colour differs from the label of $`v`$ automatically and from that of $`av`$ by the last exclusion.

Otherwise both blue points $`u`$ labelled $`Z`$ have $`au`$ regular. Write $`v_i`$ for the blue neighbour of $`a`$ in each exceptional colour $`i\ne Z`$. These three points have labels different from $`Z`$. If $`zu`$ is regular for either $`u`$, use it and take any $`v_i`$ with $`zv_i`$ coloured differently from $`au`$. At most one choice is excluded.

It remains that $`z`$ reaches both blue points labelled $`Z`$ in exceptional colours $`P,Q`$, say at $`u_P,u_Q`$. Write $`R`$ for the last exceptional colour. The label of $`v_R`$ is $`P`$ or $`Q`$ since it is neither $`Z`$ nor $`R`$. By symmetry let it be $`P`$. Try $`u_Q,v_R`$. The only possible failure is that $`zv_R`$ and $`au_Q`$ have the same regular colour. If this happens and $`v_P`$ has label $`R`$, take $`u_Q,v_P`$ instead. The colour of $`zv_P`$ differs from that of $`zv_R`$, hence from that of $`au_Q`$. In both trials the colour $`Q`$ of $`zu_Q`$ differs from the label of the chosen point and from the colour joining it to $`a`$.

**Fallback.** In the remaining case $`v_P`$ has label $`Q`$. Pick a blue $`b`$ labelled $`R`$ different from $`v_Q`$, and put $`c=v_R`$. Then $`ab`$ is regular since $`b`$ is none of the $`v_i`$. Indeed, $`v_R,v_P`$ have labels $`P,Q`$ while $`b`$ has label $`R`$. Both $`zb,zc`$ are regular, since $`zc`$ has the colour of $`au_Q`$, while $`zb`$ cannot have colour $`Z,P,Q`$ or $`R`$. The colour of $`zc`$ equals that of $`au_Q`$ and differs from that of $`ab`$ since $`b`$ and $`u_Q`$ have different labels. The regular edge $`zb`$ differs in colour from the exceptional edge $`ac`$.

## Charge table

Outside the fallback case name the points $`b,c`$ so $`ab`$ is regular and $`ac`$ has exceptional colour $`H`$. In all cases the six quartet edges have distinct colours. In particular $`bc`$ is regular since the two blue labels differ. The exceptional colour of $`za`$ therefore differs from the colour of $`bc`$.

Use the 1,800 [two-team layouts](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/Teams.lean) and expose the crossing colour of $`ab`$ as before. The [checker](two-teams.cpp) also verifies that the regular crossing colour with $`zb`$, if present, has zero cost (row $`(0,5,15)`$). The remaining additional rows have $`r=1`$. Again $`q`$ records the points of the quartet paired inside it and $`s`$ those matched across teams, using bits of weights $`1,2,4,8`$ for $`z,a,b,c`$.

| Colour | $`q`$ | $`s`$ | Maximum new failures |
| --- | ---: | ---: | ---: |
| $`Z`$ | 3 | 4 or 8 | 0 |
| $`L`$ without $`ac`$ | 0 | 7 or 11 | 128 |
| $`L`$ with $`ac`$ | 10 | 11 | 244 |
| Other with $`ac`$ | 10 | 15 | 384 |
| Other without a quartet edge | 0 | 15 | 218 |
| Other with $`zb`$ or $`zc`$ | 5 or 9 | 15 | 144 |
| $`Z`$ in fallback | 3 | 12 | 144 |

The six regular internal colours cost at most $`5\cdot88+180=620`$. Outside the fallback write $`t`$ for the number of exceptional edges among $`zu,zv`$. The five regular crossing colours together cost at most $`300+(2+t)60`$, since those containing $`zu`$ or $`zv`$ do not spoil any layout. Each exceptional colour on $`zu,zv`$ is distinct from $`Z,H,L`$ and reduces its allowance from 218 to 144.

If $`H\ne L`$ the total is at most

```math
620+300+(2+t)60+128+384+218-74t\le1770.
```

If $`H=L`$ replace $`128+384+218`$ by $`244+2\cdot218`$, giving at most 1720.

In the fallback case $`Z,R,P,Q`$ have costs at most $`144,244,128,218`$ respectively. There are two regular crossing colours represented by $`zb,zc`$ in addition to $`ab`$. The total is at most $`620+300+120+144+244+128+218=1774`$. In all cases at least 26 layouts survive.

## What Lean checks

[The label argument](WildTeamsLabels.lean) gives the red pair and the two blue points of each label. [The first choice](WildTeamsChoice.lean) and [fallback](WildTeamsFallback.lean) produce the required quartet. [The charge proof](WildTeamsCharge.lean) uses a common upper bound of 1,770 in the two direct cases. When $`H=L`$, it allows $`218-90+166=294`$ for that colour in place of its table maximum of 244. This leaves the stated bound of 1,774 in the fallback as the worst case.

[`six_inside_layouts`](WildTeamsSix.lean) gives at least 26 distinct surviving partitions for each root with four mixed colours. Its external input [`TeamTables 2`](WildTeamsTable.lean) supplies the 1,800 layouts, 300 losses to the exposed colour and additional-loss bounds for quartets with **two red endpoints of internal edges** per mixed colour. The [cut proof](WildTeamsPartition.lean) converts a surviving partition to ten wild edges. [`six_inside`](WildTeamsSix.lean) also uses Boruszewski’s [prior prescribed-deletion result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/three-exceptions/README.md#what-if-the-deleted-point-is-chosen-in-advance) when at most three colours are exceptional.

Clear1nsight used OpenAI Codex for this argument and its checks. See [the shared credits](seven-across.md#earlier-results-and-the-new-case) for the original layouts, the closed-pair criterion and the earlier uses of overlap. The [replay instructions](seven-across.md#what-lean-checks) cover both notes. The [C++ calculation](two-teams.cpp) checks both tables in one pass. Its results are external inputs to the Lean proofs.
