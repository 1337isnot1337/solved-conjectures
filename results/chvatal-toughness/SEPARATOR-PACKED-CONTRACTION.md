# Complement-tight contraction via a packed internal graph

Balanced complete clique-boundary scope only; this is not a resolution of Chvátal's toughness conjecture. Written self-audit, no independent review or priority claim. This complements the internal-margin contraction in #2354, and uses the spanning-tree packing theorem of [Nash-Williams](https://doi.org/10.1112/jlms/s1-36.1.445) and [Tutte](https://doi.org/10.1112/jlms/s1-36.1.221).

First remove forced private home loops. Let $A$ be a proper family of at least two labels such that $A$ and its complement are both tight and every singleton of $A$ is tight. Then contracting $A$ is exact and **every** connected quotient assignment lifts while preserving all exterior endpoint choices, with no assumption of positive internal gap. In fact the same conclusion holds for any complement-tight $A$ whose wholly internal slots are exact pairs, whose crossing slots have only one eligible label in $A$ each, and whose incidence degree at every label $i\in A$ is exactly $2d_i$.

## Counting the internal structure

The number of slots wholly inside $A$ is $d(A)-t$, by the reserve equality on its complement. The number crossing $A$ is $2t$, by the two equalities and total balance. If all singleton labels of $A$ are tight, their total physical incidences are $d(A)+t|A|$. The wholly internal slots have at least two incidences in $A$ each (no private slots); the crossing ones have at least one. Thus the total is at least $2(d(A)-t)+2t=2d(A)$. Since $d_i\ge t$ for each label after private removal, the actual total is at most $2d(A)$. Equality implies $d_i=t$ throughout $A$, exact pairs inside, and one eligible label in $A$ per crossing slot. Visibility degree is $2d_i$ as claimed.

Let $H$ be the multigraph of exact-pair internal slots on $A$. For any partition of $A$ into $k\ge2$ nonempty parts, each part $C$ contains at most $d(C)-t$ wholly internal slots by reserve of its complement in the original label set. Since $H$ has $d(A)-t$ edges, it has at least $t(k-1)$ edges crossing the partition. The Nash-Williams–Tutte theorem gives $t$ physically edge-disjoint spanning trees in $H$. In the tight-singleton case every internal edge belongs to this packing, because $d(A)-t=t(|A|-1)$.

## Lifting any connected quotient assignment

For each $i\in A$ let $e_i$ count crossing slots eligible at $i$, and $c_i$ count quotient incidences at the contracted label in those slots. These exterior choices fix all the $c_i$ incidences because each crossing slot has a unique A label. There are $2t$ crossing slots and, since all internal slots require both incidences in $A$, the total $c_i$ is exactly $2t$. The all-split baseline (one A incidence per crossing slot, and each internal exact-pair slot used between its two labels) gives degree $2d_i$ at each $i$ by hypothesis. The assigned exterior choice differs there by $\delta_i=c_i-e_i$.

Let $u$ be the number of crossing slots doubled at the contracted label. It equals the number with no incidence there, since the pool has $2t$ seats allocated across $2t$ slots. At least two crossing slots are split by the quotient assignment: its contracted label has positive even degree in nonloop edges, as the quotient is connected and has another label. Thus $u\le t-1$. Every cut sum satisfies $|\delta(I)|\le u$ and the total deviation is zero.

Keep one of the $t$ edge-disjoint spanning trees untouched. The rest of $H$ has at least $t-1$ edges in every nontrivial cut. With capacity one per undirected edge, it therefore routes the integer balances $\delta_i$ (positive is supply, negative demand): replace each undirected edge by both unit arcs, use the usual max-flow cut criterion, and cancel any opposite simultaneous use. For each unit sent along an internal slot $i\to j$, assign both its ends to $j$ instead of one to each endpoint. The resulting degree is $2d_i$ everywhere by conservation. The untouched tree keeps all labels of $A$ connected to one another; the unchanged exterior incidences then connect all other labels just as in the quotient. Projecting an original connected assignment gives the converse, so contraction is exact.

## A consequence for the one-exception normalization

If all singleton labels except $x$ are tight after private-loop removal and a proper tight family contains $x$ with complement $A$ of size at least two, then $A$ is a block of the above kind; it is unnecessary to assume $A$ tight in advance. Indeed it contains $d(A)-t$ wholly internal slots by the given equality. Each uses at least two A incidences, and contributes at least one to the overcount
```math
\sum_{i\in A}|N(i)|-|N(A)|\le t(|A|-1).
```
Since $d(A)\ge t|A|$, equality is forced throughout, including $s(A)=t$. Thus this family can be removed by an exact contraction. A port system with only one exceptional singleton, irreducible under this rule, has no tight family containing the exceptional label except complements of singletons. This is a structural restriction of the port model, not one shown for all graph counterexamples.
