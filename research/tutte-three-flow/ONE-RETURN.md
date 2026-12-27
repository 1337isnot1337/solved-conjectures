# Changing the direction of a single edge to the saturated set

Continue in the setting of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/PARTITION.md>. All the parts in this note are the ones produced by the stated contraction algorithm, with any order of the available steps. A modulo-three orientation on a part imposes the divergence condition at every vertex of the part, using all its incident edges. The exterior endpoints have no requirement in this local question.

For a part $B$ let $z=e(B,Z)$, let $d=e(B,W\setminus B)$, and put $D=z+d$. Call its edges to $Z$ the first group and the other boundary edges the second group.

**Theorem.** Every part of slack two admits both of the following prescriptions, whenever there are enough edges to make the specified choices.

1. All the first group enter $B$. Any chosen two in the second group enter $B$ and the rest leave.
2. All but one chosen edge of the first group enter $B$. That edge and the entire second group leave.

The first prescription follows from exposure, as in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/SATURATED-CUT.md>. We prove the second by induction over the contractions, including the intermediate parts of slack two.

Let $C$ be a smallest set of slack two through an ordinary vertex $q$ at the moment of contraction. It consists of ordinary vertices and possibly fixed vertices of weight two from earlier steps. Its preimage is $B$. In the current graph count only edges in the residual graph on $W$ after the earlier contractions. A fixed vertex in $C$ can be assigned any two entering edges of this graph, while all its edges from $Z$ enter. Indeed its part admits prescription 1. Assignments of internal edges to weights give such orientations when every weight is filled exactly. The weights at ordinary vertices already subtract all the first-group edges.

Suppose first that the chosen edge from $Z$ has its endpoint at an ordinary vertex $u$ of $C$. Give $u$ one additional unit of weight, since this edge now leaves. Reduce the weight of $q$ by three, changing its sign from negative to positive. These two adjustments are added even when $u=q$. The slack of $C$ is now zero. Any proper subset of $C$ through $q$ had slack at least three by minimality and the minimum at $q$. Every other subset has lost nothing. The resulting weights therefore admit an exact assignment of the internal edges. Expand the fixed vertices by prescription 1. This also handles the first step of the induction.

Otherwise the chosen edge has its endpoint in the part represented by a fixed vertex $v\in C$. Apply prescription 2 inductively to that part, so every residual edge at $v$ points out. For each $X\subseteq C\setminus\{v\}$ the remaining slack after charging the edges from $v$ into $X$ equals

```math
f(X)-e(X,\{v\})=f(X\cup\{v\})-2\ge0.
```

Here $f$ denotes the current contracted slack. The inequality uses the fixed vertex minimum two at that step. Equality holds on the full remainder. Assign the remaining internal edges exactly and expand all other fixed vertices by prescription 1. In both cases no edge of the second group of $B$ is used as an entering edge. This proves the theorem.

## Small boundaries

For a slack-two part $D+z\equiv1\pmod3$. If $G$ is 4-edge-connected and $D+z\le7$, **every** orientation of the boundary with net divergence divisible by three extends across the part. Reversing all directions is allowed. The table lists all possibilities.

| $D$ | $z$ | Extension up to reversal |
| --- | --- | --- |
| 4 | 0 | Any two edges enter by prescription 1. |
| 7 | 0 | Any two edges enter by prescription 1. |
| 6 | 1 | All leave by prescription 2. A three-three split can be reversed to make the unique edge at $Z$ enter, then uses prescription 1. |
| 5 | 2 | The unique minority edge may be in the second group by prescription 1 or in the first group by prescription 2. |
| 4 | 3 | Reverse if needed so the sole edge in the second group leaves. Prescription 2 gives any such balanced split. |

For a part of slack one, $D+z\equiv2\pmod3$. If $D+z\le5$ the possibilities are $(D,z)=(5,0),(4,1)$. In either case sending all edges from $Z$ into the part and selecting one more entering edge gives every type up to reversal.

**Consequence.** Suppose $G$ is 4-edge-connected and contracting any nonsingleton part of this partition gives a graph with a nowhere-zero 3-flow. Then each nonsingleton part of slack one satisfies $D+z\ge8$ and each nonsingleton part of slack two satisfies $D+z\ge10$. Otherwise the orientation on its contraction would lift. If there are $h$ nonsingleton parts among $t$ parts, then

```math
|\delta_G(Z)|\ge 3+\frac32(t+h).
```

Indeed a singleton of slack one has $z=0$ or $3$, and one of slack two has $z=2$. Thus $\sum_B(D+z)\ge5a+7b+3h$, whereas this sum is $2(a+2b-3)+2|\delta_G(Z)|$.

The same extra assumption rules out $|\delta_G(Z)|=6$. The partition inequality would force $a=0$ and $D=4$ for every part. Then $z$ is zero or three by the congruence for slack two, and every part is nonsingleton. The table applies. In the 5-edge-connected equality case $|\delta_G(Z)|=12$ from the preceding cut estimate, every part of slack two with $(D,z)=(5,2)$ must be a singleton.

These are restrictions on a possible counterexample. They do not show how to choose simultaneous directions at the remaining larger boundaries.
