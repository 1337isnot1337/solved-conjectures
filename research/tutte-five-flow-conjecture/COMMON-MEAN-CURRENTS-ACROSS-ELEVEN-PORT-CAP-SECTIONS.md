# Common mean currents across eleven-port cap sections

Consider a cyclic eleven-edge cut in a smallest cubic five-flow counterexample with no cyclic cut of size at most nine. Orient the eleven labels from shore $`A`$ to shore $`B`$, using representatives $`1,2,3,4`$ on both. A cap joins three labels to a new vertex and matches the other eight in four pairs. Allow only caps whose pairs avoid the two ports of a leaf on **either** shore. At most two pairs are forbidden. Every allowed cap closes either shore to a smaller bridgeless graph admitting a nowhere-zero five-flow. [Shore and cap lemma](OPPOSITE-PAIR-REQUIREMENTS-ON-ELEVEN-PORT-SHORES.md).

Scale the repeated entry of the triple to one, giving a flow $`f`$ with triple $`(1,1,3)`$ in some order. Call both $`f`$ and $`2f`$ normalized, representing residues in $`[1,4]`$. Both have total current 25. Write $`X_A,X_B`$ for the realized boundary vectors of these normalized flows over all allowed caps. The two sets have **intersecting convex hulls**. For some $`N\le1{,}443`$ there are $`N`$ actual normalized flows on each shore, with repetition allowed, whose current sums coincide at every physical label.

## Each cap yields a realized four-element subset

Use $`f`$ with probability $`1/3`$ and $`2f`$ with probability $`2/3`$. At a label of value $`1,2,3,4`$ in $`f`$, the mean is respectively $`5/3,10/3,5/3,10/3`$. Every triple label has mean $`5/3`$, and each pair has one label at each mean. Thus
```math
 \mu_S=\tfrac53(\boldsymbol 1+\boldsymbol 1_S),\qquad |S|=4.        \tag{MC1}
```
Each shore produces such a selection of one label from each pair of every allowed cap.

Renumber the labels for a real weight so that $`w_1\ge\cdots\ge w_{11}`$. On shore $`A`$ match within $`\{1,2,3,4\}`$ and $`\{5,6,7,8\}`$, with the remaining three forming the triple. Each four-element group has three edge-disjoint perfect matchings, so at least one avoids both forbidden pairs. Any resulting selection has weight at least $`w_3+w_4+w_7+w_8`$. On shore $`B`$ instead match within $`\{4,5,6,7\}`$ and $`\{8,9,10,11\}`$. The selected weight is at most $`w_4+w_5+w_8+w_9`$. Thus
```math
 \max_A w\cdot\mu_S-\min_B w\cdot\mu_S
 \ \ge\ \tfrac53(w_3-w_5+w_7-w_9)\ \ge 0.                       \tag{MC2}
```
The extrema run over the realized MC1 selections. If both shores are leafless, use consecutive pairs among the highest eight and lowest eight respectively. The selected weights are bounded below by $`w_2+w_4+w_6+w_8`$ and above by $`w_4+w_6+w_8+w_{10}`$. The lower bound improves to $`\tfrac53(w_2-w_{10})`$. Disjoint compact convex sets admit a strictly separating weight, contradicting MC2. This proves intersection for the convex hulls of the two-scalar means themselves.

## A bounded number of flows realizes equality of sums

Write a common mean using nonnegative weights on the two families of four-element sets. Give each family a normalization equation with right side one. The remaining eleven equations equate the weighted incidence vectors. Their sum equals four times the difference of the normalization equations, so the system has rank at most twelve. At a vertex of its bounded feasible polytope the columns of the positive weights are independent. Let $`r\le12`$ be their number and $`m`$ their least common denominator. The two normalization rows are independent since each shore has positive weight. Cramer's rule on any nonsingular $`r`$-row minor shows that $`m`$ divides its determinant.

In the quotient by the normalization rows the eleven coordinate rows span dimension $`r-2`$ and sum to zero. Choose a basis among them. Omitting any of its elements, some row outside the basis must restore its rank, since the omitted row is the negative sum of the other ten rows. This gives at least $`r-1`$ distinct nonsingular minors containing both normalization rows, including the original basis.

Subtract $`4/11`$ times the difference of the two normalization rows from each coordinate row. Multiply both normalization rows by $`t>0`$. Each counted determinant now has magnitude at least $`t^2m`$. Every transformed column has squared norm $`t^2+28/11`$, since its coordinate portion is a centered indicator of a four-element set, up to sign. Cauchy–Binet and Hadamard's inequality give
```math
 (r-1)t^4m^2\ \le\ \det(M^{\mathsf T}M)\ \le
 \ (t^2+28/11)^r,                                                    \tag{MC3}
```
where $`M`$ is the transformed matrix. Take $`t^2=28/55`$. The bound on $`m^2`$ increases with $`r\ge2`$, since its successive ratio is $`(168/55)(r-1)/r>1`$. At $`r=12`$ the bound on $`m`$ is $`(168/55)^6/((28/55)\sqrt{11})<482`$. Thus $`m\le481`$.

Multiplying the weights by $`m`$ gives $`m`$ selections with multiplicity on each side. Realize each using $`f,2f,2f`$, giving $`N=3m`$ nowhere-zero capped flows on each shore with equal aggregate current on every label. For $`P_H(z)=\sum_{x\in X_H}z^x`$ this proves
```math
 \sum_b [z^b]P_A(z)^N\,[z^b]P_B(z)^N>0
 \qquad\text{for some }N\le1{,}443.                               \tag{MC4}
```
The exponent $`b`$ records the sum of the currents across the copies at each physical label. A common exponent for one copy would yield a nowhere-zero five-flow on the original graph. Descent from the bounded power in MC4 to one copy remains open. [Positive contraction for two fixed sections](ONE-DETERMINANT-FOR-OPTIMAL-BOUNDARY-AGREEMENT.md).

## Two specified capped flows can remain separated at both scales

Take two eleven-cycles with corresponding labels $`0,\ldots,10`$ and one port at each vertex. In a fixed cap choose the pairs $`(0,4),(1,6),(2,8),(3,9)`$ and the triple $`(5,7,10)`$. Orient the cycle edges and ports on the first shore in the positive cyclic and outward directions, and reverse both orientations on the second shore. For cycle representatives $`v_i`$ on the edge between $`i`$ and $`i+1`$, the physical port current is $`x_i=v_{i-1}-v_i\bmod5`$ on either shore. Use the cycle currents
```math
 \begin{aligned}
 h&=(3,2,1,3,4,3,4,3,4,2,4),
 \\ g&=(4,2,3,4,3,2,4,3,2,1,3).
 \end{aligned}
```
Their port vectors are $`(1,1,1,3,4,1,4,1,4,2,3)`$ and $`(4,2,4,4,1,1,3,1,1,1,3)`$. Both extend through the displayed cap. For a baseline $`v`$ let $`d_i`$ be one when $`v_i>v_{i-1}`$ and zero otherwise. Every vector of internal currents $`v'_i\in[1,4]`$ in its fixed-divergence section and its port currents $`x'_i`$ satisfy
```math
 v'_i-v'_{i-1}+x'_i=5d_i .
```
On the second cycle this uses the negative of ordinary divergence because both orientations are reversed. On the four-label interval $`I=\{0,1,2,3\}`$, both $`h`$ and the representatives of $`2h`$ have one ascent, while both $`g`$ and the representatives of $`2g`$ have three. Summing gives $`x'(I)=5\sum_{i\in I}d_i+v'_{10}-v'_3`$. Every trace in either of the two chosen sections on the first shore has interval sum at most eight, and every trace in either section on the second shore has interval sum at least twelve. This linear functional separates all four normalized scale choices of these two capped baselines.

The cycles joined on corresponding labels form the eleven-prism. Taking $`h`$ on both shores gives it a nowhere-zero flow. The two copies of $`I`$ together have a cyclic four-edge cut. This example isolates the dependence on the chosen baselines outside the stronger connectivity hypotheses of the shore theorem.

## Four incompatible sections at the unique minimum cyclic cut of a girth-twelve graph

There is a connected cubic graph of girth twelve whose unique minimum cyclic cut has size eleven and whose two capped baselines fail to glue at every normalized scale. Each shore has 117 vertices. The minimum distance between its eleven distinct port owners is six.

Use the Tutte 12-cage in its LCF labeling on $`0,\ldots,125`$. Delete vertices $`0,1,16,17,18,28,108,124,125`$ and call the remaining graph $`H`$. Order its degree-two owners by their original labels and match corresponding ports in two copies of $`H`$. On the first copy orient ordinary edges from smaller to larger label. On the second reverse them, and orient the joining edges from the first copy to the second. Use the four pairs and triple from the eleven-cycle example. The verifier records the ordinary and port currents for both baselines, checks modular conservation and cap compatibility, and computes both girths and the port distances. Using the first baseline in both copies gives a nowhere-zero five-flow on the full graph. [Sage's Tutte 12-cage construction](https://doc.sagemath.org/html/en/reference/graphs/sage/graphs/generators/smallgraphs.html#sage.graphs.generators.smallgraphs.Tutte12Cage). [Flow and cut certificates](verify_girth_twelve_cap_sections.py).

For each pair of scales the verifier lists a vertex set $`X`$ in the joined graph. A common trace in the specified sections would give an integer lift with prescribed total divergence $`d(X)`$. If $`o`$ arcs leave $`X`$ and $`i`$ enter, their representatives in $`[1,4]`$ force $`d(X)\ge o-4i`$. Each of the four sets violates this inequality by one.

| Scales | Vertices in $`X`$ | Outgoing | Incoming | Minimum divergence | Required divergence |
| --- | ---: | ---: | ---: | ---: | ---: |
| $`(1,1)`$ | 15 | 11 | 10 | −29 | −30 |
| $`(1,2)`$ | 9 | 7 | 4 | −9 | −10 |
| $`(2,1)`$ | 4 | 4 | 2 | −4 | −5 |
| $`(2,2)`$ | 4 | 3 | 3 | −9 | −10 |

The eleven joining edges separate two cyclic shores. Take any minimum cyclic cut, of size $`b\le11`$. Each shore is connected, since isolating a cyclic component of a disconnected shore would save a cut edge. Each has minimum internal degree two, since moving a leaf to the opposite shore preserves both cycles and reduces the cut. A shore of order $`n`$ therefore has $`b`$ degree-two vertices and $`n-b`$ degree-three vertices. Girth gives $`n\ge12`$. The edge-rooted nonbacktracking count gives $`n\ge12+90(n-b)/(3n-b)`$. At $`b=11`$ the right side is smallest. This implies $`3n^2-137n+1122\ge0`$, whereas this convex polynomial is negative at both twelve and thirty-three. Thus $`n>33`$. The closed internal neighborhoods of the boundary vertices contain at most $`3b\le33`$ vertices. A vertex outside them centers a full radius-two ball of the joined graph inside the shore. [Nonbacktracking count](ELEVEN-PORT-SHORE-ORDERS-AND-COMPULSORY-CAPS.md#two-rational-bounds-from-girth-twelve).

The verifier constructs twelve disjoint connected ten-vertex sets. Any cut of size at most eleven leaves at least one set intact, since every split set uses a distinct cut edge. The opposite shore of our minimum cyclic cut contains a full radius-two ball. For each of the 2,256 disjoint pairs consisting of a listed set and such a ball, the verifier augments a unit-capacity undirected flow up to twelve times. Exactly 336 pairs stop at eleven. In each, forward residual reachability from the source and the complement of reverse residual reachability from the target give the same vertex set, one of the two copies of $`H`$. Every minimum source side lies between those two sets. All other pairs route twelve units. Consequently the two copies of $`H`$ give the unique minimum cyclic cut as an unordered split. All four specified section pairs therefore fail at the unique minimum cut, with port owners at mutual distance at least six. The full normalized cap families on this graph have a common single-copy trace given by the first baseline in both copies.
