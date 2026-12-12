# Repairing a six-flow by a bipartite matching

Let $`G`$ be a finite loopless cubic graph. Start with a nowhere-zero flow over $`\mathbb F_2\times\mathbb F_3`$. Write its binary support as $`Z`$ and its ternary coordinate as $`t`$. Set $`N=\{e:t_e=0\}`$ and $`k=|N|`$. Seymour's six-flow theorem supplies these starting data on every bridgeless graph. We give a matching test for turning the pair into a five-flow. It allows a global choice of all integer lifts of the ternary coordinate. A second version allows the binary support to vary over the entire graph. [Seymour, *Nowhere-zero 6-flows*](https://doi.org/10.1016/0095-8956(81)90058-7).

These tests have a completeness property as the starting data vary. Every modular five-flow is obtained as $`s+2c\pmod5`$, where $`s`$ is an integer circulation of magnitude at most two, $`c`$ is a signed unit circulation and $`(\mathop{\mathrm{supp}}c,s\bmod3)`$ is a nowhere-zero six-flow. Indeed lift twice the given modular flow to an integer flow $`f`$ with magnitudes at most four. For this lift take representatives $`r_e\in\{1,2,3,4\}`$ and solve $`\partial x=\partial r/5`$ in the unit box. The fractional solution $`r/5`$ and incidence integrality give binary $`x`$, so $`f=r-5x`$ works. Arbitrarily orient the even subgraph of odd edges of $`f`$ to get a signed unit circulation $`a`$. Then $`s=(f-a)/2`$ and $`c=-a`$ satisfy the assertion, since $`s+2c=(f-5a)/2`$. Conversely any successful test below gives an integer five-flow outright.

## The matching on the ternary support

Orient $`H=G-N`$ so that every ternary value is $`+1`$. At a cubic vertex of $`H`$ all arcs point out or all point in. At a degree-two vertex one enters and one leaves. No vertex has one incident ternary edge by conservation, or zero incident ternary edges because the even subgraph $`Z`$ covers $`N`$ and cannot cover a cubic star. Thus $`N`$ is a matching. Suppress the degree-two vertices and set aside components of $`H`$ which are circuits. The resulting multigraph $`J`$ is cubic bipartite, with every strand directed from a source to a sink. A strand is the full path in $`H`$ represented by an edge of $`J`$.

To lift $`t`$ to $`s`$ with $`|s_e|\le2`$, choose $`1`$ or $`-2`$ on each directed strand. Conservation requires exactly one $`-2`$ at each vertex of $`J`$. Thus the negative strands form a perfect matching. On a circuit set aside above take $`s=1`$. This is always safe under any correction $`2c`$ there. On $`N`$ take $`s=0`$.

Fix an orientation of $`Z`$, writing $`c_i\in\{-1,0,1\}`$ along each ternary-directed strand $`e`$. A $`-2`$ strand can be selected exactly when it contains no $`c_i=1`$. Give $`e`$ the multiplicity
```math
                  p_e=1-\max_{i\in e}c_i\in\{0,1,2\}.                 \tag{SR1}
```
Let $`K`$ be the bipartite graph on the vertices of $`J`$ with these multiplicities. An ordinary perfect matching in $`K`$ is necessary and sufficient for a five-flow of the prescribed form with this $`c`$. On unselected strands $`1+2c_i`$ never vanishes. On $`N`$ the current is $`\pm2`$.

## Terminal deficits and a bounded cut witness

Work in one component of $`J`$ with parts $`L,R`$. The degree of a vertex in $`K`$ is at most three. At either end of a strand the local weight $`1-c_i`$ dominates $`p_e`$, and the three local weights sum to three by conservation of $`c`$. Put $`r_v=3-\deg_K(v)`$ and let $`h=\sum_{v\in L}r_v=\sum_{v\in R}r_v`$. These deficits are supported at ends of subdivided strands. Over all core components $`\sum h\le k`$. Indeed $`\max c_i-c_{\rm first}`$ is at most the number of unit rises along that strand. Each marked edge in $`N`$ gives one rise and one fall among its two endpoints, also counting the set-aside circuits.

A component with $`h\le2`$ always has a perfect matching in $`K`$. Add $`h`$ edges pairing the missing degree units on opposite sides. A cubic bipartite multigraph decomposes into three perfect matchings by Hall's theorem. At least one avoids all added edges. In particular **any starting six-flow with $`k\le2`$ can be repaired**, for every orientation of its binary coordinate.

More generally, a failure has a shore $`S=A\cup B`$, $`A\subseteq L`$, $`B\subseteq R`$ with $`|A|-|B|=d\ge1`$. Take $`B`$ to be the neighbors of a Hall-deficient $`A`$ in $`K`$. Every crossing edge of $`K`$ goes from $`L\setminus A`$ to $`B`$. Summing degrees gives
```math
           |\delta_K(S)|=r(A)-r(B)-3d\le h-3.                         \tag{SR2}
```
In particular the shore contains at least three deficit units on the source side and its complement contains at least three on the sink side. Sufficient terminal connectivity in this weighted graph therefore decides the lift regardless of the total number of physical vertices. These are cuts of the graph of *permitted strands*, which is obtained by suppression, deletion and use of the indicated multiplicities.

Reversing the ternary orientation on a core component exchanges $`c_i`$ with $`-c_i`$ and reverses the strand order. For the two orientations the two values of $`h`$ sum to $`\sum_e(\max c_i-\min c_i)`$ there: the local initial $`c_i`$ values for either orientation sum to zero by conservation at its sources. Consequently if this sum of ranges is at most five per core component, suitable independent component orientations give a five-flow. This includes arbitrarily many marked edges concentrated on at most two subdivided strands per component. It only uses a covering binary support and its signed circulation.

## Selecting the binary support globally

Now fix only the ternary coordinate and signs $`c_n=\pm1`$ for $`n\in N`$. Seek an arbitrary signed unit circulation $`c`$ realizing these signs. Along a strand in its ternary orientation let $`d_i`$ be the prefix sum of the changes imposed by the signed marked incidences, starting at zero on the first edge. At an internal vertex the change is the negative outward marked current. Thus the unknown values on the strand are $`u_e+d_i`$. Write $`m_e=\max d_i`$, $`l_e=\min d_i`$. On a set-aside directed circuit the prefix must close and its range must be at most two. These conditions suffice there, by translating the prefix into $`[-1,1]`$.

On the core the variables $`p_e=1-u_e-m_e`$ have the following equivalent constraints:
```math
 \begin{gathered}
       0\le p_e\le 2-(m_e-l_e),\qquad p_e\in\mathbb Z,
       \\ \sum_{e\ni v}p_e=3-r_v,\qquad
       r_v=\sum_{e\ni v}(m_e-d_{e,v}).
 \end{gathered}                                                       \tag{SR3}
```
Here $`d_{e,v}`$ is the first or last prefix value according to the end $`v`$. The degree equation is exactly conservation at $`v`$. Conversely (SR3) reconstructs the actual unit circulation by $`c_i=1-p_e-m_e+d_i`$ and the given marked signs. Negative capacities or negative required degrees give infeasibility. In particular the deficits are known **before** choosing the binary support.

Feasibility of (SR3) alone is a capacitated bipartite matching calculation with prescribed degrees. A full repair exists for these marked signs and ternary orientation exactly when one can choose a solution whose positive edges contain a perfect matching of $`J`$. Equivalently choose a perfect matching $`P`$, set lower bound one on its edges and zero elsewhere, and solve (SR3). For $`h\le2`$ in each component the single feasibility test suffices, by the three-perfect-matching argument. Varying the signs of $`N`$ then explores globally different binary supports and orientations without enumerating any routed circuit. A universal selection of suitable signs and ternary support in general remains open.

## A finite terminal matroid with the binary support free

One can decide a larger correction problem for fixed $`t`$ on a finite structure depending only on $`k`$. On the ternary-directed edges allow $`c_i\in\{-2,-1,0,1\}`$, and on $`N`$ keep $`c_n=\pm1`$. With $`s=1`$ the four possible sums $`s+2c_i`$ are $`-3,-1,1,3`$. With $`s=-2`$ they are $`-6,-4,-2,0`$. Thus the same sole obstruction, selecting a strand which contains $`c_i=1`$, decides modular nonvanishing. A successful sum can be rounded to an integer five-flow by the incidence argument above. The enlarged problem includes every signed unit repair and remains complete for five-flow existence as $`t`$ varies.

In (SR3) replace two by three in the capacity $`U_e=3-(m_e-l_e)`$, leaving the degree equations unchanged. For a circuit component require closure and range at most three. Let $`x_e`$ be the zero-one incidence of the perfect matching and put $`y_e=p_e-x_e`$. The exact core constraints are
```math
     \deg_x(v)=1,\qquad \deg_y(v)=2-r_v,\qquad
     x_e+y_e\le U_e,\qquad 0\le y_e\in\mathbb Z.                     \tag{SR4}
```
A negative degree or capacity rules out that choice of signs. On an unsubdivided strand the capacity is three, and $`y_e\le2`$ already follows from its degree, so the two choices there are independent. Write $`E_*`$ for the subdivided strands and $`T`$ for their endpoints in $`J`$. There are at most $`2k`$ such strands and $`4k`$ such terminals. Delete $`E_*`$ to obtain the bipartite graph $`J_0`$ with the same vertices as $`J`$.

Let $`\mathcal P`$ consist of the subsets $`Y\subseteq T`$ for which $`J_0`$ has a matching saturating every interior vertex and exactly the terminals in $`Y`$. The same family determines all the clean-edge constraints for $`x`$ and $`y`$. Indeed after fixing $`x_e,y_e`$ on the subdivided strands, the remaining $`x`$ is one matching saturating the interior. The remaining $`y`$ is a bipartite multigraph of maximum degree two and degree exactly two at every interior vertex. Alternating colors on its paths and even circuits, including double edges, decomposes it into two matchings saturating the interior. Conversely the sum of any two such matchings gives a valid $`y`$ on clean edges, independently of the first matching. It is enough to find three members of $`\mathcal P`$ with the prescribed terminal incidences, counting the latter two additively.

There is an exact linear representation of this family on the terminal set alone. Let $`B`$ be the bipartite adjacency matrix of $`J_0`$ with a separate indeterminate for each physical strand; parallel strands have their indeterminates added. Use the rational-function field in these variables. Form $`[I\mid B]`$ on left-part rows. Always include the columns of $`B`$ for the interior right vertices. They are independent because any perfect matching of the cubic bipartite $`J`$ still covers every interior right vertex in $`J_0`$. Quotient the column space by their span and retain only left-terminal identity columns and right-terminal adjacency columns. These retained columns span the quotient: a perfect matching of $`J`$ restricted to $`J_0`$ supplies one full basis by the determinant test below. This gives a representable matroid on at most $`4k`$ elements.

Specifically $`Y\in\mathcal P`$ if and only if the columns for the **unsaturated left terminals and saturated right terminals** form a basis in the quotient. Expanding the full determinant at the selected identity columns leaves precisely the minor of $`B`$ on the rows and columns that must be saturated. It is nonzero exactly when those vertices have a perfect matching, since different matchings give different indeterminate monomials. Incorrect cardinality already fails the basis test. This proof also supplies a deterministic oracle by ordinary matching, without symbolic determinant expansion.

For fixed $`k`$ the marked-edge pairing, the ordered lists of its $`2k`$ endpoint occurrences on the subdivided strands and free circuits, the terminal incidences and the terminal matroid take only finitely many combinatorial values. They decide the entire enlarged test for the given ternary row, including all signs of $`N`$ and all corrections on the clean graph. For example one may compute the at most $`2^{4k}`$ boundary entries by bipartite matching, then test (SR4) by finite choices on $`E_*`$ and three table entries. Components consisting entirely of a circuit and having no marked incidence need no entry. This yields a finite core for the **row**. A uniform bound on $`k`$ for a useful ternary row in a smallest five-flow counterexample has not been established.

## Eliminating the individual marked signs

There is a second compression when the number of subdivided strands $`b=|E_*|`$ is small even though they carry arbitrarily many marks. Let $`q`$ count the set-aside circuit components. For every subdivided strand guess its selection bit $`x_e`$ and its correction values at the two ends, relative to the direction of $`t`$. There are at most $`32^b`$ such patterns. The correction on that strand is allowed in $`[-2,1-x_e]`$. On every set-aside circuit use $`[-2,1]`$. The marks have values $`\pm1`$, with their signs still free.

On a subdivided strand, its first value fixes the parity on every edge: it toggles at each internal vertex, since the marked current is odd. Reject inconsistent last values. On a set-aside circuit there are two parity phases if its length is even, and none if it is odd. After choosing those phases, feasibility on the marked part is **one ordinary integral network flow**. To see this, split every strand at its two core ends, treating its prescribed edge values there as boundary data. On each remaining oriented edge $`i`$, including every mark, write $`c_i=a_i+2z_i`$ with any fixed integer representative $`a_i`$ of its assigned parity. Dividing the conservation equations by two gives an incidence system with integral right-hand sides by the toggling rule. The intervals give integral lower and upper bounds on $`z_i`$ after rounding. In particular the two possible signs on each marked edge are exactly the endpoints of a unit interval for $`z_i`$. Integral network feasibility is equivalent to the original bounded physical correction. The test uses no enumeration of the $`2^k`$ marked directions.

For the complementary clean part the three matching queries depend only on the guessed port values. At each terminal $`v`$, denote the correction at its end of $`e`$ by $`c_{e,v}`$ and write $`b_v`$ for the number of incident subdivided strands. The required multiplicities of the first matching and of the sum of the other two are respectively
```math
  1-\sum_{e\in E_*:e\ni v} x_e,\qquad
  2-b_v+\sum_{e\in E_*:e\ni v}(c_{e,v}+x_e).                         \tag{SR5}
```
Indeed on each clean edge $`y_e=1-c_e-x_e`$ and all three ternary-directed correction values sum to zero at their common core vertex. Conversely (SR5) enforces that conservation when the independently found marked and clean currents are assembled. The parity-constrained network and the terminal matroid therefore decide the enlarged correction problem exactly in $`2^{O(b+q)}\mathop{\mathrm{poly}}(|G|)`$ time, regardless of $`k`$. The table of feasible marked-port patterns, after eliminating the circuit phases, has at most $`32^b`$ entries. Together with the clean matroid on at most $`2b`$ terminals and their recorded incidences, this gives a finite test whose **stored size depends on $`b`$ alone**. Computing that table by the displayed method still costs a factor $`2^q`$. Neither a bound on $`b`$ in a smallest counterexample nor a universal choice passing this test follows from the compression.

## How small can the number of terminal strands be?

There is a restriction on any attempt to bound $`b`$ by cyclic connectivity alone. Let $`o`$ count the subdivided strands with an odd number of internal vertices. If $`t`$ belongs to any six-flow, the edge resistance $`r(G)`$ (minimum deletions making the remaining graph properly three-edge-colorable) satisfies
```math
                      r(G)\le\left\lfloor\frac{2b+2o}{3}\right\rfloor
                              \le\left\lfloor\frac{4b}{3}\right\rfloor . \tag{SR6}
```
Color $`J`$ using three perfect matchings in each component. Reserve one color for all marks $`N`$ and keep the core colors on clean strands. Every set-aside circle has even length: every vertex is incident to a mark and the covering even subgraph uses exactly one of its two circle edges. Color these circles alternately with the two other colors. Do the same along each subdivided strand. If its core color is not reserved, the first edge can retain its core color. The last does too unless there are an odd number of internal vertices, in which case delete the last edge. If its core color is reserved, delete its two terminal edges. This leaves a proper coloring at all surviving incidences, including where two or three subdivided strands share a terminal. Averaging over the choice of reserved core color, after a permutation of colors that keeps the mark color fixed, gives a cost of $`2/3`$ for each subdivided strand plus $`2/3`$ for each of the odd ones. Some choice attains the integer bound (SR6).

In particular there are cyclically six-edge-connected cubic graphs on which **every** starting six-flow has unboundedly many subdivided strands as the order grows. Lukoťka, Máčajová, Mazák and Škoviera construct such graphs with resistance at least $`r`$ on $`99r`$ or $`99r+1`$ vertices. Their vertex-deletion lower bound suffices here, since deleting one endpoint of each edge in an edge-deletion repair also leaves a three-edge-colorable graph. The terminal reduction therefore needs further information about minimal five-flow counterexamples to make its size uniform. [Small snarks with large oddness, Section 9](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i1p51/pdf/#page=18).

[Physical tests against signed circulations, modular flows and terminal matchings](verify_six_flow_matching_repair.py).
