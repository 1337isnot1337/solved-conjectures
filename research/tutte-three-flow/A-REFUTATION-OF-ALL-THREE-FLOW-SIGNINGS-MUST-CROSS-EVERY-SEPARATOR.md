# A refutation of all three-flow signings must cross every separator

Let $G$ be quintic and of minimum order among **all** four-edge-connected loopless multigraphs without a nowhere-zero three-flow. A bisection assigns signs $`\sigma_v\in\{-1,1\}`$ with sum zero. A cut test asks for $3|\sigma(S)|\le d(S)$, where $d(S)=|\delta_G(S)|$. Passing all bonds is equivalent to a three-flow by the prescribed-outdegree criterion. A family is *refuting* if every bisection fails a member. Two splits cross if all four intersections of their shores are nonempty. A nontrivial split has at least two sites on each shore. [Physical orientation criterion](THE-MINIMUM-NUMBER-OF-MONOCHROMATIC-ROUTED-TRAILS.md).

Every refuting family crosses **every nontrivial split**, including splits with disconnected shores. It crosses every split into two nonempty even shores **at least twice**. After discarding trivial cuts, the graph on the tests with adjacency given by crossing is connected. For tests that are bonds of bounded width, its diameter must grow with the order of the minimum.

## Balancing the outside of a shore

Fix a shore $A$ with at least two sites and partition its complement $B$ of size at least two into classes. Identify each class to a separate cap, discarding loops. Every cut in the quotient lifts to an original cut of the same width, even if a class was disconnected. Each cap degree has the parity of its class order by quinticity.

Pair the odd caps arbitrarily, leaving one aside if their number is odd. Add an auxiliary edge on each pair. Completely split off each even cap while preserving four-edge connectivity among the other sites. Reduce the odd cap set aside, if present, to nonloop degree five by admissible splitting. At each odd step the theorem protects all cuts separating two other sites. A cut isolating the odd cap still has width at least five. During complete splitting at an even cap only connectivity among the other sites is needed. There are always at least two sites left in $A$. Newly formed loops can be discarded. [Splitting theorem and lifting conventions](PRESCRIBING-ZERO-AND-NONZERO-SOCKET-SUMS-AT-ARBITRARY-CUTS.md).

The final graph has at most $|A|+1<|V(G)|$ sites. By global minimality it has a ternary flow. Orient its nonzero currents as one, lift along the split paths and restore loops as directed loops. Through paths contribute zero integer divergence at their splitting sites. Removing the auxiliary edges leaves cap divergences $\pm1$ opposite on each matched pair, zero at original even caps, and $\pm3$ at the odd cap set aside. Every original vertex in $A$ has divergence $3\sigma_v$ for some sign, since its restored degree is five. Every test supported inside $A$ passes. The total sign on $A$ is zero for even $|B|$ and has magnitude one for odd $|B|$.

If all odd caps are paired and $Q\cap B$ is a union of classes, summing divergences on $Q$ gives
```math
 |3\sigma(Q\cap A)|\le d(Q)+|\delta_M(Q\cap B)| ,
```
where $M$ is the chosen matching of odd classes. Entire pairs cancel. All edges of the physical cut of $Q$ survive the identifications, and the bound holds simultaneously for every union of the specified classes.

## One crossing test on an even split

If no test crosses a nontrivial $A\mid B$, solve each shore using one outside cap. The two sign sums have the same magnitude, zero or one. Reverse one signing if necessary to make their sum zero. Every tested cut has a shore contained in $A$ or $B$, so all tests pass.

Suppose $|A|,|B|$ are even and the only crossing test is $Q$. Solve $A$ with two caps $B\cap Q$ and $B\setminus Q$. They are both even or both odd. Solve $B$ with the analogous two caps. Both shore signings are balanced. Their contributions to the crossing test obey
```math
 x=|3\sigma_A(A\cap Q)|\le d(Q)+\mathbf{1}_{|B\cap Q|\;\mathrm{odd}},
 \qquad
 y=|3\sigma_B(B\cap Q)|\le d(Q)+\mathbf{1}_{|A\cap Q|\;\mathrm{odd}} .
```
Independent sign reversals give a bisection with divergence discrepancy $|x-y|$ on $Q$. If $x>d(Q)$, then $|B\cap Q|$ is odd, so $y\ge3$. The analogous implication holds when $y>d(Q)$. Hence $|x-y|\le d(Q)$ in all cases. The noncrossing tests still pass in their respective shores.

## Few shared physical edges in the odd case

Suppose both $A,B$ are odd and only one test $Q$ crosses their split. Put $j=|\delta_G(A)\cap\delta_G(Q)|$. If the family refutes all bisections then $j\le7$.

Keep $G[A]$ and attach all the original exterior incidences to two new caps, according as their endpoints **in $A$** belong to $Q$ or its complement. Join the caps by $h_A\ge4$ parallel wires. Any cut separating the caps pays at least four; a cut keeping them together has the width of a physical cut with a shore inside $A$. This graph is four-edge-connected even when one cap receives no original incidences. The sum of the two cap degrees is odd. Eliminate the even cap and reduce the odd one to degree five, retaining a smaller four-edge-connected graph on at most $|A|+1$ sites. As before its flow lifts. Reverse it if necessary to obtain $\sigma_A(A)=1$. The odd cap then has divergence $-3$.

Let $m_A$ count the exterior incidences on $A\cap Q$, and put $\epsilon_A=(m_A+h_A)\bmod 2$ in $`\{0,1\}`$. Summing on $A\cap Q$ together with its cap yields
```math
 |3\sigma_A(A\cap Q)-3\epsilon_A|
 \le |E_G(A\cap Q,A\setminus Q)|+h_A .
```
The only noninternal crossings in this sum are the cap wires. Use the same construction on $B$, with parameters $m_B,h_B,\epsilon_B$. An edge between $A$ and $B$ contributes one to $m_A+m_B$ precisely when it also crosses $Q$, and contributes zero or two otherwise. Thus $m_A+m_B\equiv j\pmod2$.

Take $h_A=h_B=4$ at even $j$, and $h_A=4,h_B=5$ at odd $j$. This gives $\epsilon_A=\epsilon_B$. Reverse the signing on $B$ to form a joint bisection. The two cap inequalities bound its divergence magnitude on $Q$ by $d(Q)-j+h_A+h_B$. This is at most $d(Q)$ whenever $j\ge8$. Every remaining test stays valid on its own shore.

## One crossing component carries the obstruction

Discard singleton-shore cuts, which every bisection passes, and count each split once. Root all shores away from a fixed vertex $r$. The union $U_C$ of the shores in any component $C$ of the crossing graph is compatible with every test. In fact, an outside shore containing a member also contains each of its crossing neighbors, by compatibility and noncontainment of the two neighbors. It therefore contains $U_C$. Every other outside shore is disjoint from, or contained in, each member it meets and hence is disjoint from or contained in $U_C$.

The first gluing forces $`U_C=V(G)\setminus\{r\}`$ for every component: the union contains a nontrivial shore and misses $r$. If two components had this union, a shore of one could not contain a shore of the other since it would then contain their entire union and be trivial. Interchanging the components also rules out containment in the opposite direction. All their shores would thus be disjoint, contradicting equality of the nonempty unions. Consequently the crossing graph of every nontrivial refuting family is connected. After deleting any single test, the remaining family still crosses every nontrivial even split.

In fact the nontrivial splits compatible with every remaining test after one deletion all have odd shores and are pairwise compatible. Suppose two such splits cross. Any remaining test compatible with both has a shore contained in a single corner. Indeed choose its shore $Y$ contained on one side of the first split; this is possible up to interchanging the roles of its two shores. The other side of the first split meets both sides of the second. Thus the complement of $Y$ does also, and compatibility forces $Y$ wholly to one side of the second split. Consequently each of the four corners gives a split compatible with every remaining test. The original two splits have odd shores, so opposite corners have the same parity and adjacent corners have opposite parity. Two nonempty corners therefore have even order, and their complements contain the other three nonempty corners. This contradicts the two-crossing theorem.

## One cut shared across many exchanges

Choose any nonempty matching on distinct sites, allowing matched pairs that are nonedges of $G$. Add the matching, completely split off all its endpoints, and lift a flow from the smaller graph. If the matching covers all sites, take an Euler orientation of the augmented even graph directly. Otherwise the number of remaining sites is even and at least two. Removing the matching gives an orientation $D$ of the physical edges with integer divergences $+1,-1$ on each paired set and $\pm3$ elsewhere. This realizes an arbitrarily prescribed matching simultaneously. The signs of its pairs can depend on the lift.

In the single-pair case name the defects $u,v$ with divergences $+1,-1$. Complete to a bisection $\sigma$ by their natural signs. In a refuting family some test $S$ fails. Only a cut separating the defects can fail. Orient $S$ toward $u$; the change of divergence there is $+2$, so every physical cut edge points out of $S$ in $D$ and $d(S)\equiv1\pmod3$.

Let $P$ be the positive sites from which $u$ is reachable and $N$ the negative sites reachable from $v$ in $D$, allowing paths of length zero. The same $S$ contains all of $P$ and misses all of $N$. For **every** $s\in P$ and $t\in N$ reverse a directed $s$–$`u`$ path and a directed $v$–$`t`$ path. The first lies in $S$ and the second outside $S$. The resulting orientation has unit defects at $s,t$ and the original divergence signs everywhere, so its natural completion is still $\sigma$. Now use the opposite completion, swapping the signs of $s,t$. In a failed test $R$, taken to contain $s$ and avoid $t$, the divergence change from this orientation is $-4$. The cut can have at most one outward arc. It is distinct from $S$, whose at least four cut edges still point out. Therefore
```math
 |E_G(S\cap R,V(G)\setminus(S\cup R))|\le1
```
for every pair in this entire Cartesian product, with the **same** $S$. Each physical $P$–$`N`$ edge is in the indicated diagonal for its endpoints, so distinct such edges need distinct second tests $R$. In particular the width-one-modulo-three members of a refuting family already distinguish every pair of sites by the first cut, including nonadjacent sites. The argument uses only the balanced transfer and the two rounding choices once $D$ is given. [Earlier balanced-transfer and path tests](GLOBAL-SINGLE-ZERO.md#transfers-and-balanced-defects-coexist-with-full-criticality).

## Width and crossing diameter bound the order

Suppose a family of $k$ nontrivial **bonds** of widths at most $w$ refutes every bisection. Let $h$ be the diameter of its crossing graph. Denote by $B_w$ the uniform bound on the number of bonds of width at most $w$ separating any two specified sites of a globally minimum graph. [Rooted bond bound (TB1)](BOUNDED-CONTRACTION-MINORS-FOR-TERMINAL-BONDS.md#enumerating-every-bond-at-fixed-terminals).

Any bond $C$ of width $p$ crosses at most $\binom p2 B_w$ members. Choose one endpoint of each edge of $\delta C$. Both connected shores of a crossing bond $D$ meet both sides of $C$, so each contains an entire edge of $\delta C$. The chosen endpoints of those two distinct edges are separated by $D$. Sum the rooted bound over pairs of edges. With $\Delta=\binom w2 B_w$ this gives
```math
 k\le(1+\Delta)^h,\qquad
 \frac{5|V(G)|}{2}\le k(k-1)\le(1+\Delta)^{2h}.
```
The first inequality bounds balls in a connected graph of maximum degree at most $\Delta$. For the second, every physical edge lies alone between opposite cells of two tests of width one modulo three and each pair accounts for at most two edges. [Private-diagonal bound](PRIVATE-DIAGONALS-IN-A-REFUTING-FAMILY-OF-THREE-FLOW-CUTS.md#two-opposite-signs-at-a-missing-edge).

At fixed width a refutation on a minimum of growing order therefore contains an arbitrarily long chordless path of physical bonds: take a shortest path of length $h$ in its crossing graph. Consecutive bonds cross, while all nonconsecutive pairs are compatible. The proof gives no uniform upper bound on the requisite widths or on these path lengths.
