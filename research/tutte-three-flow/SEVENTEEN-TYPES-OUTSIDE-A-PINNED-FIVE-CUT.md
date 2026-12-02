# Seventeen types outside the pinned five-edge cut

Take a least nonfull four-pole with two double port owners $`v,w`$, in the case where the six-port remainder $`R`$ misses one exchange $`E_{pq}`$ and the two swapped ports have distinct ordinary owners. The [eight-exchange theorem](EIGHT-EXCHANGES-IN-THE-SIX-PORT-REMAINDER.md#the-nine-exchanges) gives a unique five-shore $`X\subset R`$ whose ports are $`p,q`$ and three ordinary edges $`r,s,t`$. Name $`r`$ the unique forbidden minority at $`X`$. Write $`Y=R\setminus X`$. The three edges from $`X`$ have **exactly two endpoints in $`Y`$**. The edges $`s,t`$ have the same endpoint, and $`r`$ has a different one. These two vertices are distinct from all four original port owners in $`Y`$.

Moreover the entire projective ternary boundary support of $`Y`$ is determined. Up to reversal, a balanced seven-tuple has five majority signs and two minority signs. Write $`a,b`$ for the other two labels from the original triple of $`p`$, and $`c,d`$ for those from the triple of $`q`$. **Exactly 17 of the 21 minority pairs occur.** The four missing pairs are

```math
                 \{r,s\},\quad \{r,t\},\quad \{a,b\},\quad \{c,d\}.
```

## What the six-port obstruction forces on seven ports

The forbidden original partition with the two triples as sign classes is still forbidden on $`R/X`$. If $`Y`$ supported minority pair $`\{a,b\}`$ or $`\{c,d\}`$, its signs on $`r,s,t`$ would all be equal, and its signs on $`a,b`$ would be opposite those on $`c,d`$. Extend to the contracted quintic vertex by giving $`p,q`$ opposite signs to match those two groups. The three equal interface signs sum to zero. This would give the forbidden partition. Hence both pairs are absent.

On the other hand, the all-equal six-trace occurs on $`R/X`$. With its six port signs positive, the sign on $`r`$ at the contracted vertex is negative, while $`s,t`$ are positive. The eight-exchange theorem pins that minority for every extension. On the $`Y`$ side the interface signs reverse. We conclude that $`\{s,t\}`$ occurs, whereas $`\{r,s\}`$ and $`\{r,t\}`$ do not. Also $`a,b,c,d`$ have four distinct owners. Two from the same original triple cannot coincide by simplicity. A coincidence between triples would force its own missing exchange, different from $`E_{pq}`$.

Let $`m`$ be the number of ordinary vertices of the least nonfull four-pole, and $`y=|Y|`$. Then $`y=m-2-|X|\le m/2-2`$. Every nonempty subset of $`Y`$ has boundary at least five in the original cap. A nonsingleton subset of $`Y`$ cannot have boundary five: such a genuine five-shore would have to contain at least $`m/2`$ vertices. For a proper bipartition of $`Y`$ with $`k`$ of its seven ports on one side and $`g`$ ordinary crossing edges, the two original boundaries give $`g+k\ge5`$ and $`g+7-k\ge5`$, hence $`g\ge2`$. [Five-shore size and the two-copy conversion from a missing five-minority](FIVE-CUTS-IN-A-LEAST-NONFULL-FOUR-POLE.md#two-conversions-from-five-ports-to-four).

## All missing partners of a label share an owner

Suppose two minority pairs $`\{i,j\}`$ and $`\{i,k\}`$ are absent from $`Y`$. Wire $`j,k`$ together and keep the other five ports. A five-trace with minority $`i`$ would lift to one of the two missing pairs, because the currents on the wire are opposite. If the resulting cap were four-edge-connected, the two-copy conversion would give $`m\le2y`$, impossible. Its deficient cut excludes its new cap vertex and isolates a nonempty proper ordinary subset. Before wiring that cut had at least five edges. Wiring loses two only if both labels are on the subset, so the old cut had exactly five. Its subset must be a singleton by the order bound. Thus $`j,k`$ have the same owner.

In particular $`s,t`$ share an owner $`u`$. Write $`h`$ for the owner of $`r`$. These vertices are distinct. If equal, all three ordinary exits from $`X`$ would go to $`u`$, and the original boundary of $`X\cup\{u\}`$ would be $`5+5-2\cdot3=4`$, a forbidden nontrivial four-cut.

Consider the graph on the seven labels joining two labels exactly when their minority pair is missing. Interchanging labels at the same vertex leaves its support unchanged. Thus a missing pair between distinct owner classes makes every pair between those two classes missing. Each label already has a missing partner by the first section, and the preceding wiring argument confines all its missing partners to that partner's owner. In particular no further missing pair is possible except these complete bipartite blocks. The known pairs match the owner class of $`r`$ to that of $`s,t`$, the class of $`a`$ to that of $`b`$, and the class of $`c`$ to that of $`d`$. The old four labels have distinct owners. If the first pair of classes meets the old four owners at all, it must therefore coincide with exactly one of the two old class pairs. The missing graph would then consist of $`K_{2,3}`$ and $`K_2`$. Otherwise it consists of $`K_{1,2}`$ and two copies of $`K_2`$.

## Excluding the larger block by two copies of the small side

Suppose the missing graph has a $`K_{2,3}`$. In each of two copies of $`Y`$, expose its size-two owner class as two external ports. Join the remaining five ports by a bijection such that the two size-three forbidden neighborhoods together cover all five joining positions. This is possible by making their intersection have size one. Cap the four external ports at a new vertex.

This cap is four-edge-connected. A cut splitting both ordinary copies costs at least two ordinary edges in each. If it splits one copy with the new root and the intact copy on opposite sides, the two edges from the root to that intact copy add to at least two internal crossing edges. If the root and the intact copy are on the same side, the cut is an original cap cut of the split copy, with all seven incidences counted. Cuts leaving both copies intact follow by contracting them to two vertices. The resulting triangle has side multiplicities two, two and five.

Prescribe opposite signs at the exposed pair of each copy. In any seven-trace one of those two labels is a minority, so exactly one joining edge is also a minority on that copy. The majority signs on the two copies must be opposite, because four of the five joining positions have the majority sign on each side. The minority positions on the joining edges must then coincide. Every such position lies in at least one copy's forbidden size-three neighborhood, independent of which exposed label there was the minority. This prescribed balanced four-trace cannot extend. Its four-pole has $`2y<m`$ ordinary vertices, contradicting minimality.

Only the missing graph $`K_{1,2}\sqcup K_2\sqcup K_2`$ remains, giving the claimed four absent minority pairs and six distinct ordinary owners. The [three-edge replacement](A-MISSING-SIX-PORT-EXCHANGE-REQUIRES-COINCIDENT-OWNERS.md) subsequently excludes this seven-port fragment from a least nonfull four-pole.
