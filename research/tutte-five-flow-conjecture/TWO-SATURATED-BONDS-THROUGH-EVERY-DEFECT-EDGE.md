# Two saturated bonds through every defect edge

Let $`G`$ be a minimum-order cubic counterexample to the five-flow conjecture and $`e=uv`$ any edge. A *private flow* for $`e`$ is an $`\mathbb F_5`$ circulation whose unique zero is $`e`$. Write $`[a]=\{a,-a\}`$ for a magnitude class. There are two such classes among the four nonzero currents.

**Theorem.** In at least $`1/18`$ of all private flows for $`e`$, the four old edges incident to the ends of $`e`$ have one common magnitude $`[a]`$, and the following holds. For each $`t\in[2a]`$ there is a bond through $`e`$, with a shore containing $`u`$ and omitting $`v`$, on which every other outward current equals $`t`$. Every such bond has size $`1\pmod5`$. If it has size six, both shores contain cycles. In particular, when the cyclic edge connectivity is at least seven, the two bonds both have size at least eleven. They occur in the **same** private flow.

The same conclusion holds for at least $`1/9`$ of the private flows conditional on any specified equal-magnitude currents, one on a chosen old edge at each end. These are statements about the original graph and its actual flow counts. [Minimum-order connectivity and girth](README.md#target-and-sources).

## Four neighboring branch choices

The two old edges at each end of $`e`$ have opposite outward currents. At each of their four remote vertices call the branch *equal* when the two currents pointing onward, away from $`e`$, are equal. For example, if the current from a defect endpoint to the remote vertex is $`s`$, the onward pair has sum $`s`$. Exactly three ordered nonzero pairs have that sum, and exactly one is equal.

Fix nonzero outgoing currents on one old edge at each defect endpoint. Any chosen branch at $`u`$ and any chosen branch at $`v`$ lie at the ends of an induced four-vertex path with middle edge $`e`$, by girth. On deleting that path, the six-port face calculation says that the outside extension count is a positive constant on **all** pairs of balanced nonzero triples at its two ends. Its other terms vanish on these triples, since the first two entries of each triple have nonzero sum. The positive coefficient is $`c_e/9`$, where $`c_e`$ is the positive number of extensions of the prescribed currents at the two defect endpoints. Reattaching the path with $`e=0`$ therefore makes each of the nine ordered pair choices at those two branches equally likely. Also, $`c_e`$ is the same for all sixteen initial current pairs. [Six-port face and its private-flow coefficient](GRAPHIC-PATH-FACE.md#consequence-for-a-hypothetical-counterexample).

Let $`X,Y`$ be the numbers of equal branches at $`u,v`$ respectively. Under the uniform conditional measure every branch indicator has mean $`1/3`$, and each opposite-end pair of indicators has product mean $`1/9`$. Thus
```math
 \mathbb E[(1-X)(1-Y)]=1-\tfrac23-\tfrac23+\tfrac49=\tfrac19.
```
The product is positive only at $`(X,Y)=(0,0),(2,2)`$, where it equals one. With probability at least $`1/9`$ **all four indicators agree**. No independence of the two branches at the same end is required. Exactly eight of the sixteen initial pairs have equal magnitude, giving the unconditional fraction $`1/18`$.

## Opposite saturated bonds and the tree test

Fix one of these flows $`h`$. In $`H=G-e`$, permit traversal of an edge in a direction when subtracting $`t`$ from its current in that direction leaves a nonzero current. A permitted path from $`u`$ to $`v`$ would restore $`e`$ by a circulation around the resulting cycle. Thus $`v`$ is outside the reachable set from $`u`$, whose outgoing edges all carry $`t`$. The reachable set is connected. Add all complementary components except the one containing $`v`$; they attach to the reachable set and the remaining outgoing edges still carry $`t`$. This gives a bond in $`H`$ and, after restoring the zero edge, a bond in $`G`$. This works for both $`t`$ and $`-t`$ and the two bonds are distinct. Conservation forces the number of crossings other than $`e`$ to be a positive multiple of five. The [cycle-routing refinement](ROUTING-FIVE-FLOW-REPAIRS-THROUGH-CYCLES.md) also permits keeping its contracted cycles intact during the search.

Suppose any such bond of size six has a tree shore. Root that tree at its endpoint of $`e`$ and attach formal leaves at the five other crossings. The five leaf currents all have one value $`t'`$ in the outward convention on this shore. For each branch, its entering current is the number of its descendant leaves times $`t'`$ by conservation. Each of the two branches at the root has magnitude $`[a]=[2t']`$, so the two positive leaf counts must be two and three. In particular each goes through an actual neighbor inside the tree. The two-leaf branch splits at its first vertex into one and one, forcing equal onward currents. The three-leaf branch splits into one and two, forcing unequal onward currents. At either possible root both branch indicators agree. This contradiction excludes a tree on either shore.

## The cuts away from the defect

Choose the two shores $`A,B`$ containing $`u`$, for respective outward currents $`t,-t`$. Put $`I=A\cap B`$, $`O=V(G)\setminus(A\cup B)`$, $`P=A\setminus B`$ and $`Q=B\setminus A`$. Only $`e`$ joins $`I`$ to $`O`$, since any other such edge would have two different outward currents. The two old neighbors at $`u`$ lie in $`I`$, and those at $`v`$ lie in $`O`$, by their different magnitude. Every edge leaving $`P`$ has outward current $`t`$ and every edge leaving $`Q`$ has outward current $`-t`$. Direct edge counting gives
```math
 |\delta P|+|\delta Q|=|\delta A|+|\delta B|-2.
```

Every connected component of $`P`$ or $`Q`$ gives an additional physical bond, disjoint from $`e`$, of width divisible by five. Indeed $`G-P`$ is connected: it is the union of the connected shores $`B`$ and $`V(G)\setminus A`$, which intersect if $`Q`$ is nonempty and otherwise are joined by $`e`$. Each component of $`P`$ attaches to this connected complement. The argument for $`Q`$ is the same. At width five the component must be a three-vertex path. The opposite connected shore contains the six distinct vertices consisting of $`u,v`$ and their four old neighbors, so it cannot be a cubic tree shore with five exits, which has just three vertices. Cyclic six-edge connectivity then forces the component itself to be that tree.

Consequently either there is a cyclic six-edge bond through $`e`$, or these components have total boundary width at least twenty. In the latter case some component yields a bond of width at least ten, or there are at least four vertex-disjoint three-vertex paths, each with all five exits carrying one outward current. The two possible outward currents on these paths are $`t`$ and $`-t`$. The result supplies physical cuts for every defect edge; it leaves open whether one can restore all edges of a deletable matching simultaneously.
