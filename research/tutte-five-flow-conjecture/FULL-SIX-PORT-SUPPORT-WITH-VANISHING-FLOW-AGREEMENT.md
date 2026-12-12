# Full support can give exponentially small agreement across a cyclic six-cut

There is a constant $`C`$ such that for every $`n\ge2`$ a simple cubic graph has cyclic edge connectivity six and a cyclic six-cut with the following properties.

* **Every balanced tuple of six nonzero currents modulo five extends on each shore.**
* **Each shore contains at least $`n`$ vertex-disjoint odd cycles.**
* Choose independently and uniformly a nowhere-zero five-flow of each shore, including its port currents. The probability that the boundary tuples agree after reversing direction, even up to a common scalar, lies strictly between zero and $`C2^{-n}`$. The order of the graph is $`O(n)`$.

Consequently the closure of the normalized count vectors of physical six-shores contains two vectors with disjoint supports, even along shores whose odd-cycle transversal numbers tend to infinity. Cyclic six-connectivity, full support and these odd cycles do not yield a positive uniform lower bound on normalized agreement. The examples themselves admit five-flows and have girth six. A hypothesis using the larger girth of a minimum counterexample could give a different bound.

## Two six-port transfer matrices

A cell has three incoming ports $`L_0,L_1,L_2`$ and three outgoing ports $`R_0,R_1,R_2`$. For tuples $`a,b\in(\mathbb F_5^*)^3`$ the transfer entry counts all extensions having those incoming and outgoing values. Both sums equal a conserved $`t\in\mathbb F_5`$. Joining cells on the three wires multiplies their matrices in each sector $`t`$.

Use a hexagon with one port per vertex. Cell $`A`$ has cyclic order $`L_0 R_0 L_1 R_1 L_2 R_2`$ and outgoing wire $`i`$ continues to incoming label $`i`$. Cell $`B`$ has cyclic order $`L_0 L_1 R_0 L_2 R_1 R_2`$ and its outgoing port $`R_i`$ continues under label $`i+1`$ modulo three. All subsequent matrices incorporate this labeling. Given $`a,b`$, follow the hexagon and take the six successive partial sums of its signed port currents. The internal currents are determined by one initial value, which must avoid one value per distinct partial sum. Thus the entry is five minus the number of distinct partial sums. There are 12 input triples at $`t=0`$ and 13 at each nonzero $`t`$. The [short integer verifier](verify_six_port_transfer.py) gives the following bounds, including entrywise positivity after two cells.

| Cell | Total | Minimum row sum | Maximum row sum | Smallest entry of the square |
| --- | --- | --- | --- | --- |
| $`A`$ | zero | 13 | 13 | 10 |
| $`A`$ | nonzero | 10 | 12 | 5 |
| $`B`$ | zero | 8 | 8 | 3 |
| $`B`$ | nonzero | 9 | 17 | 5 |

## Joining different cells at cyclic width six

Choose a fixed bipartite cubic Cayley graph $`Q_0`$ of sufficiently large girth, with three involutory generators coloring its edges red, green and blue. Require at least two red–green circuit components of equal order. For an elementary construction, take the ball of reduced words of length at most $`g`$ in three involutions. Each letter acts by the usual edge swaps of its color inside the ball and fixes its unpaired boundary vertices. These three permutations respect no nonempty reduced word of length at most $`g`$, by its action on the empty word. Take their joint image with the three standard generators of $`(\mathbb Z/2)^3`$ and form its Cayley graph. The parity projection gives the bipartition and makes the red–green subgroup proper. Its cosets support the red–green circuits. We take $`g`$ large enough to choose three mutually distant edges below. The cyclic edge connectivity equals the girth by [Nedela–Škoviera, Theorem 17](https://dml.cz/bitstream/handle/10338.dmlcz/132921/MathSlov_45-1995-5_3.pdf#page=19).

Delete one edge of each color, putting all black ends on the left and white ends on the right. Choose the red and green edges in different red–green circuits and choose the three edges at pairwise endpoint distance at least seven. This is possible as the circuits themselves have length greater than $`g`$ and the forbidden radius-six balls have bounded size. The resulting fixed cell $`Q`$ is connected. Any component cut in $`Q_0`$ supported on the three deleted edges would have a forest side of at most one vertex, which cannot be isolated by these disjoint deletions. The six port owners in $`Q`$ have pairwise distance at least seven, also for the ends of the same deleted edge, by girth. The matrix $`Q_t`$ has a positive entry for every $`t`$. Giving the three colors values $`1,3,1`$ in a bipartite orientation first gives total zero. Swap red and green on the circuit of the deleted red edge before opening the edges. This changes exactly one of their values, giving nonzero total. Scaling supplies all nonzero totals. Incoming and outgoing signs can be accommodated by reversing the bipartite orientation.

All three cells admit three edge-disjoint paths across their left and right interfaces, using each port once. In each hexagon take three disjoint adjacent left–right pairs. For $`Q`$ the unit-capacity flow condition requires each ordinary cut to have width at least the absolute difference of its left and right port counts. A violation would have width at most two. Restoring the three deleted edges gives width at most five in $`Q_0`$. One side is a forest on at most three vertices. Each component on that side contains at most one port and has ordinary boundary at least its number of ports, by the cubic degree sum. This proves the claim by integral max-flow.

Consider any ring made of runs of like hexagons with $`Q`$ cells at transitions between the two kinds. The rings used below have several whole cells outside any two neighboring ones. They are simple. We show that every cyclic cut has width at least six. In a minimum cyclic cut of width at most five, each $`Q`$ cell is monochromatic with respect to the cut. A divided $`Q`$ induces a cut of width at most eight in $`Q_0`$, so one side inside $`Q`$ is a forest on at most six vertices. Each ordinary tree component with $`v`$ vertices contains $`p\le1`$ port and has internal boundary $`v+2-p>p`$. Moving that component to the other side lowers the cut. Its one or zero exterior ports cannot support a cycle on the side it leaves, contradicting minimality.

If there is a whole cell on each side, the two directions around the ring supply three edge-disjoint paths apiece between these cells. The paths can terminate at their respective incident ports, so no internal routing in either end cell is needed. Otherwise one cyclic side is contained in at most two partial hexagons, since each partial hexagon costs two or more cut edges. It would need two adjacent cells, a single interval in each, and at least two joining wires to contain a cycle. After paying four hexagon edges, at most one other crossing is available. Thus at least one interval uses no outer ports. For $`A`$ this gives at most one joining wire. In $`B`$ it must contain the two consecutive ports towards the common interface. The adjacent cells have the same type. In the stated $`B`$ wiring the consecutive outgoing pair maps to the incoming pair separated by two outgoing ports in one direction, and by a third incoming port and one outgoing port in the other. The inverse wiring has the corresponding property for the consecutive incoming pair. To contain the two wired ends, the other interval therefore pays at least two crossings, counting the unmatched third wire in the second direction. This excludes the last cyclic cut of width less than six. Any one hexagon and its complement give a cyclic cut of width six.

## Two positive boundary laws with different limiting totals

Products below denote physical chains of the specified cells with their current labels. Fix a large integer $`k`$ independent of $`n`$. Use two types of tile, each starting and ending in $`A`$,
```math
              U=A^k K,\quad K=A^2 Q B^2 Q A^2,
              \qquad V=A^2 Q B^k Q A^2 .
```
Every sector of $`K`$ has all entries positive: each square in the formula is positive and each $`Q_t`$ has a positive entry. The sectors of $`U`$ are positive as well, since every row of $`A_t^k`$ is nonzero. For $`k\ge4`$ write $`V=(A^2 Q B^2)B^{k-4}(B^2 Q A^2)`$. Both outside factors have all entries positive. Each tile contains an odd cycle. At a $`Q,B`$ interface the three owners on the $`Q`$ side lie in the same bipartition class. On the $`B`$ hexagon two of its three touching owners have opposite parity along the rim. An internal path of even length in $`Q`$, those two joining wires and an odd rim path give the required cycle.

For a nonnegative matrix the largest and smallest row sums bound its action on the all-ones vector. Let $`M_0`$ denote the total-zero block and use any nonzero $`t`$ for comparison. There are constants $`c>0`$ and $`D<\infty`$ independent of $`k`$ such that
```math
\begin{aligned}
 \min\mathop{\mathrm{rowsum}}(U_0)&\ge c13^k,&
 \max\mathop{\mathrm{rowsum}}(U_t)&\le D12^k,
 \\ \max\mathop{\mathrm{rowsum}}(V_0)&\le D8^{k-4},&
 \min\mathop{\mathrm{rowsum}}(V_t)&\ge c9^{k-4}.
\end{aligned}
```
Use the table in the middle of each product and fixed positive row bounds at its two ends. Choose $`k`$ so the smaller sector in each tile has maximum row sum less than half the larger sector's minimum row sum.

Close $`U^n V^n`$ as a ring, marking the six wires between the two runs. The matrix on either shore counts its flows with fixed boundary exactly. Its powers have all entries positive in every sector, hence both shores admit every one of the 205 projective balanced traces. Each shore has an odd cycle in each of its $`n`$ disjoint tiles and both have order proportional to $`n`$. For a uniform flow, probabilities of totals are proportional to the sums of the entries in the sector matrices. Iterating the row inequalities shows
```math
 \Pr_{U^n}(t\ne0)\le (52/12)2^{-n},\qquad
 \Pr_{V^n}(t=0)\le (12/13)2^{-n}.
```
The two independently sampled flows can agree up to a scalar only if both have total zero or both have nonzero total. The sum of the two bounds proves the claim, while strict positivity of the matrices gives positive agreement at every finite $`n`$. This separates exact support from any quantitative overlap estimate across the same physical cut.
