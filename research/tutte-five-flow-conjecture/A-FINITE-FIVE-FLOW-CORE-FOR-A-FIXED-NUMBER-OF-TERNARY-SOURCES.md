# A finite five-flow core for a fixed number of ternary sources

Let $`G`$ be a finite loopless cubic graph, let $`N`$ be a matching and let $`t`$ be a ternary flow with support $`H=G-N`$. Assume $`H`$ is connected and contains a vertex of degree three. Orient its edges to give $`t`$ value one. The degree-three vertices are sources and sinks, in equal numbers $`r`$. Suppressing its degree-two vertices gives a connected cubic bipartite multigraph $`J`$ with $`n=3r`$ directed strands. If $`t`$ is a coordinate of a nowhere-zero six-flow, its binary coordinate may be kept throughout all the ternary improvements below. [Ternary support and strands](REPAIRING-A-SIX-FLOW-BY-A-BIPARTITE-MATCHING.md#the-matching-on-the-ternary-support)

**Theorem.** Starting with such a support one can enlarge it until it is inclusion-maximal. For the resulting number $`r`$ of sources there is a cubic graph on at most
```math
 2r+\frac{1}{2}\left(\frac{4^{3r}+4(-1)^{3r}}5-12^r\right)
 \tag{SW1}
```
vertices with exactly the same answer to the nowhere-zero five-flow question. It is obtained from the original graph by removing a subset of the holes of the final row and suppressing their ends. Every five-flow decision in this reduction is for the unrestricted modular flow on the physical graph. If the original is a smallest counterexample and admits such a maximal row, its number of holes satisfies the stronger bound (SW4) below. Neither bound limits the number of possible sources.

## Improving the ternary support by simultaneous routing

Contract each edge of $`N`$ to obtain a directed graph $`K`$ on the ordinary arcs. Each contracted edge is a switch with two incoming and two outgoing arcs. Its two original vertices specify the straight pairing at the switch. On an ordinary arc any correction $`s`$ with $`t+s`$ still nonzero is either zero or one modulo three. Select the arcs where it is one. At a source or sink either all three arcs or none are selected. At a switch the numbers selected on the two sides agree as integers, since their difference lies between minus two and two and is divisible by three. Conversely these conditions uniquely reconstruct a correction on every hole: at either old end cancel the difference between its selected incoming and outgoing bits. The other end has the opposite difference. The hole acquires nonzero flow precisely when a single selected incoming arc continues along the other old end. This proves the criterion for all patterns simultaneously.

Any directed simple cycle in $`K`$ selects such a pattern and fills a hole. A cycle using only straight continuations would have been a directed cycle in $`H`$, whereas every strand there starts at a source and ends at a sink. In a maximal row $`K`$ is therefore acyclic. Topologically order its switches. No hole joins a strand to itself, since the section between its ends would give a directed cycle. Thus one can describe $`G`$ by its terminal strand incidences and a word of pairs of distinct strand labels in temporal order.

In this acyclic graph a strict improvement is equivalent to routing three units from each source of a nonempty proper set $`A`$ to the sinks of a set $`B`$ with $`|A|=|B|`$, with capacity one on each ordinary arc and capacity three at each chosen sink. Indeed integrality of ordinary maximum flow gives a selected pattern. If the pattern used only straight continuations wherever one incoming arc was selected, the selected bit would be constant along each strand and then across each branch of the connected $`J`$. That would select all arcs or none. Conversely every strict improvement has proper nonempty terminal sets: in an acyclic graph a nonempty balanced pattern with no sources is impossible, also for the complementary pattern. Equivalently some choice of switch pairings makes the cubic bipartite graph of routed terminal strands disconnected. To see this pair selected arcs together and unselected arcs together at each switch, or select a component of any disconnected routing. In particular if $`r\ge2`$ then in a maximal row **every** individual source–sink pair in $`K`$ has a directed separating cut of at most two arcs. The cuts and the word use no bound on how many holes cross a physical bond.

An improvement keeps every old ordinary edge and fills at least one hole. Connectivity persists, and the process terminates. With a binary coordinate fixed, every old hole already lay in its support. If the initial connected $`H`$ is a circuit, it can also be used to start the construction: follow the directed circuit from one end of any hole to the other and return across that hole. The correction selects only this directed interval and fills that hole, producing a connected branched support.

## Compressing the actual five-flow transfer

Keep the ordinary directions. Immediately after the sources, a state assigns one of the four nonzero residues modulo five to each of the $`n`$ strands. The source triples must sum to zero. At a switch on strands $`i,j`$ with input $`(a,b)`$, the allowable outputs are precisely
```math
                   (a+h,b-h),\qquad h\ne0,\quad a+h\ne0,\quad b-h\ne0.
                   \tag{SW2}
```
Choosing the sign convention on the hole makes $`h`$ its signed current. At the end each sink triple must sum to zero. This gives both directions of the five-flow test by conservation at the actual vertices.

Fix all other coordinates and $`a+b`$. Inside this fiber (SW2) connects every ordered pair of distinct states. The fiber has size four for $`a+b=0`$, and three otherwise. On a subset of size one its neighbor set has size at least two. On a subset of size at least two the neighbor set is the full fiber. As a result the number of reachable states never decreases. **Equality holds exactly when the whole reachable set is unchanged.** A singleton can lose its original state; the argument uses cardinalities and the equality condition.

All reachable states lie in the zero-total slice $`\Omega`$. At each end the $`r`$ separate triple equations give $`12^r`$ states. Indeed each first nonzero value admits three choices for the second excluding its negative. The elementary two-count recurrence for ordered nonzero residues of a given sum gives
```math
                |\Omega|=\frac{4^n+4(-1)^n}{5}.
                \tag{SW3}
```
For example the zero-sum count $`z_n`$ satisfies $`z_0=1`$ and $`z_{n+1}=4^n-z_n`$. Scalar multiplication by the four units acts freely on these states and commutes with (SW2). Every strict cardinality increase is at least four.

Read the word once, skipping exactly the switches which leave the reachable set unchanged. Induction gives the same reachable end set after processing the retained subsequence. Removing the skipped holes and suppressing their ends realizes that exact word as a physical cubic multigraph. It remains connected and bridgeless. In fact $`J`$ is bridgeless: a one-edge cut is impossible since its signed size in the source-to-sink orientation would be both one in absolute value and divisible by three. Each retained hole joins vertices in a subdivision of $`J`$. There are at most $`(|\Omega|-12^r)/4`$ retained switches, giving (SW1). Reconstruction of a full flow uses predecessors in the unshortened transfer. At a skipped step its incoming state may need to change.

In a counterexample the final reachable states avoid all $`12^r`$ admissible sink states. Thus there is an equivalent counterexample with at most
```math
                      \frac{|\Omega|-2\cdot12^r}{4}
                      \tag{SW4}
```
holes. In a smallest bridgeless counterexample every switch must already give strict growth. For $`r=1`$ the two end sets both equal the whole slice and a five-flow always exists. These conclusions concern the support of the transfer, so a removed switch need not preserve its number of realizations.

There is also a quantitative statement for the unshortened tensor contraction. Start uniformly on the source states and at each switch choose uniformly among the allowed outputs. Each fiber kernel is doubly stochastic. At a step of unchanged support the minimum positive probability cannot decrease, since every occupied fiber is full. At a strict-growth step each reachable output inherits at least a third of the previous minimum. Consequently whenever the five-flow section is nonempty its probability is at least $`12^{-r}3^{-(|\Omega|-12^r)/4}`$, independent of the length of the word. The argument gives no positivity for an empty section.

## A girth constraint on the parameter

The topological order yields a vertex order of the original graph: take all sources, the two ends of each switch consecutively, and then all sinks. At any prefix its earlier vertices with a later neighbor all have a later ordinary neighbor. Even the first end of a half-processed switch has its outgoing ordinary arc. Each strand crosses the prefix at most once, so there are at most $`3r`$ such vertices. Taking them and the next vertex as a bag gives a path decomposition of width at most $`3r`$. For a simple cubic graph of girth at least eleven this forces $`r\ge5`$. Bachtler and Heinrich prove that width at most ten gives girth at most eight and that girth is at most width minus two for widths at least ten. The reduction thus gives a finite core for a specified $`r`$ and a lower bound on $`r`$ in high girth. A uniform core bound would require additional control on this parameter. [Bachtler and Heinrich, Theorems 1.1–1.2](https://arxiv.org/pdf/2010.08373)

The verifier compares the directed routing criterion with ternary corrections, and the compressed five-flow transfer with full physical flow enumeration. It also checks the fiber growth and equality criterion. [Exact verifier](verify_ternary_switch_core.py)
