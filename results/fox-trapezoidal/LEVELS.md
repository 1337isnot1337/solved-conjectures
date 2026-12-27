# Winding levels and mixed volumes of Crowell trees

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3039> on Fox’s trapezoidal conjecture. This is a structural reduction and a partial result. The single-variable coefficient inequality needed for general alternating knots is still open here.

Give an oriented connected alternating diagram its usual winding numbers on regions. At a crossing the four numbers are $i,i+1,i+2,i+1$ in cyclic order, up to the choice of a starting sector. Call $i$ the crossing level. Crowell’s tree expansion of the absolute Alexander polynomial counts choices of one of the two incoming arcs at each nonroot crossing. One choice has weight $t$ and the other weight $1$.

We separate this statistic by crossing level. After subtracting the smallest possible count in each coordinate, the joint table of counts has three properties.

1. Its support is a full integer box. The length of side $i$ is the cycle rank of the part of the Seifert graph made from crossings at level $i$.
2. Each count in the table is a normalized mixed volume. The underlying polytopes come from the directed projection graph, with one polytope per arc level.
3. Fix the counts outside any interval of levels, and give the remaining counts arbitrary positive multiplicative weights. The distribution of any alternating sum of a subsequence of the remaining counts is log-concave with no internal zeros. This includes every single-level marginal, both with and without conditioning on all the other levels.

Fox’s conjecture concerns the **sum** of all the counts. The distinction between a sum and an alternating sum matters even for two levels.

## A volume formula for directed graphs

Let $H$ be a weakly connected finite directed multigraph, with $n$ vertices and $m$ arcs. Loops are allowed. Partition its arcs into $s$ nonempty colors. Require that at every vertex each color has equal indegree and outdegree. Write $m_j$ for the size of color $j$. Fix a root $r$ and let $T$ range over spanning trees directed away from $r$. Write $a_j(T)$ for the number of tree arcs of color $j$ and put
```math
\tau(x)=\sum_T\prod_j x_j^{a_j(T)},\qquad
b_j(T)=m_j-1-a_j(T),\qquad d=m-n+1-s .
```
Each color contains a directed cycle, so $b_j(T)\ge0$, and the sum of the $b_j(T)$ is $d$.

Take the real vector space of arc labels modulo differences of vertex potentials,
```math
V=\mathbb R^{E(H)}/\{(f(v)-f(u))_{u\to v}:f\in\mathbb R^{V(H)}\}.
```
Give it the image of the integer lattice. Write $q_e$ for the image of the unit vector at arc $e$. Color totals are well-defined on the quotient by balance. Their common kernel $W$ has dimension $d$, since the total map sends the $q_e$ onto all $s$ unit vectors. For each color set
```math
Q_j=\mathrm{conv}\{q_e:e\text{ has color }j\}.
```
Each $Q_j$ can be translated into $W$ by subtracting any one of its vertices. Use volume in $W$ with a fundamental parallelepiped of the induced lattice having volume one, and a point having volume one in dimension zero.

**Volume formula.** For $y_j>0$,
```math
\mathrm{vol}_d\left(\sum_j y_j Q_j\right)
=\sum_T \prod_j\frac{y_j^{b_j(T)}}{b_j(T)!}.
```
In particular, the number of trees with a given vector $a$ equals $d!$ times the usual mixed volume of the list containing $m_j-1-a_j$ copies of $Q_j$ for each $j$, whenever the multiplicities are nonnegative and sum to $d$. These conclusions are independent of the root.

**Proof.** A point in the sum on the left is represented by nonnegative arc lengths $z$ of color totals $y$. Every vertex is reachable from $r$, since the digraph is balanced and weakly connected. With $\ell(v)$ the shortest distance from $r$ for those lengths, replace them by
```math
z'_{u\to v}=z_{u\to v}+\ell(u)-\ell(v).
```
These lengths are nonnegative, represent the same point and have a rooted out-tree of zero arcs. Indeed a shortest path to each vertex uses only zero arcs after the change, and reachability supplies such a tree. Adding a potential difference to $z$ changes every path length to $v$ by $f(v)-f(r)$, so $z'$ depends only on the quotient point. Conversely any nonnegative representative zero on an out-tree is already reduced, since all its shortest distances vanish.

For a fixed tree $T$, the coordinates off $T$ identify $V$ with a standard lattice space by taking representatives zero on $T$. This is an integral change of coordinates since the required potential is obtained by adding or subtracting lengths on the unique tree paths. In these coordinates the nonnegative representatives of prescribed totals form a product of simplices, one in each color, of dimensions $b_j(T)$ and scales $y_j$. Eliminating one coordinate per color gives standard integer coordinates on $W$, so their product has the volume on the right for this tree. Uniqueness of reduction shows that two different trees give cells meeting only where at least one additional coordinate vanishes. Summing volumes proves the formula. The coefficient rule follows by the multinomial expansion of mixed volume.

For the mixed-volume convention and Alexandrov–Fenchel inequality, including lower-dimensional bodies, see Gao and Yuan, Section 2.1, <https://arxiv.org/pdf/2609.33651>. Their Theorem 1.5 gives a stronger numerical inequality in the particular case of a circulation and its reversal. The formula above allows unrelated balanced colors.

**Log-concavity along two colors.** Fix all but two coordinates of $a$ and vary the remaining two with constant sum. The tree counts are log-concave on this line, with no internal zeros. In fact, after fixing the common list of the other bodies, each comparison is Alexandrov–Fenchel for the two remaining bodies. To see the no-gap assertion as well, add a small ball to each body. All resulting mixed volumes are positive, so between any two indices their logarithms lie above the interpolated logarithms at the endpoints. Pass to the limit at positive endpoints. Indices requiring negative multiplicities are outside the possible range and can only add zeros at its ends.

The same conclusion holds if the two free colors are obtained by merging two groups of colors, with any fixed positive arc multipliers constant per original color. For rational multipliers, clear common denominators and replace each arc by the corresponding number of parallel copies before merging. This multiplies each tree weight by the desired factors up to a constant independent of the tree. For real multipliers take limits, using the same interpolation inequality. One may likewise begin with two arbitrary nonnegative circulations on the same directed graph whose supports cover its arcs. For integral circulations make that many copies of each arc in each color. Real circulations are limits of rational ones by decomposition into directed cycles, obtained by repeatedly subtracting a minimum arc weight around a positive cycle.

## Winding numbers and the Seifert graph

Suppose the diagram has at least one crossing. For the crossing-free unknot the tree statistic is empty. Form $H$ with crossings as vertices. Orient the arcs from overpasses to underpasses. Alternation makes this well-defined. At the head of each arc give it weight $t$ if it lies to the right of the oriented overpass and $1$ otherwise. We use Crowell’s out-tree rule for $\Delta(-t)$ up to a signed monomial. See Hafner, Mészáros and Vidinas, Theorem 2.1, <https://arxiv.org/pdf/2303.04733>, and the explicit side convention in <https://ora.ox.ac.uk/objects/uuid%3A192e6889-9360-40b8-8677-2ba6d2255553/files/dzc77sr175#page=38>.

Use winding numbers that increase by one on crossing an oriented strand from right to left. Color an arc by the smaller of the two adjacent winding numbers. Shift the arc colors and crossing levels by the same constant so that the smallest arc color is zero and the largest is $h$. At a crossing of level $i$, the two incoming arcs have colors $i,i+1$ and the outgoing pair has the same colors. In particular the color classes are balanced. The weight $t$ is on the lower incoming arc. To check this, draw the overpass pointing east. The southern half of the underpass is on its right, and the sectors on either side of that half have numbers $i$ and $i+1$ in some order. The northern pair have $i+1$ and $i+2$.

Pair the incoming and outgoing arcs of equal color locally. This is the oriented Seifert smoothing. If the underpass points north the southern half pairs with the eastern half, and if it points south the southern half pairs with the western half. Thus every Seifert circle has a single arc color. In the Seifert graph $G$, take these circles as vertices and connect two circles for each crossing where they meet. All edges join consecutive colors. Let $s_j$ count circles of color $j$ and let $G_i$ consist of the crossings of level $i$ with their incident circles. Set
```math
\beta_i=|E(G_i)|-|V(G_i)|+\#\text{components of }G_i,\qquad
\beta_{-1}=\beta_h=0 .
```
All simple cycles of $G$ lie in a single $G_i$. Indeed along a smoothed circle of color $j$ one side has winding number $j$ and the other has $j+1$. Locally, crossings with a lower circle attach on the former side and those with a higher circle on the latter. These two sides cannot be joined by a path of other circles and crossing connectors disjoint from the given circle, by the Jordan curve theorem. A simple cycle using more than one level would require such a path. This argument includes parallel edges, whose two-edge cycles stay at one level.

## Exact support

Let $a_j$ count tree arcs of color $j$, and let $m_j$ again denote the number of arcs of that color. Put $u_j=m_j-s_j$. We claim that the vectors with positive tree count are precisely
```math
a_j=u_j-\beta_j+k_j-k_{j-1},\qquad
0\le k_i\le\beta_i\ (0\le i\lt h),\qquad k_{-1}=k_h=0
```
with all $k_i$ integral. Write $c_k$ for the count at this vector.

For a subset $I$ of the colors, the maximum size $\rho(I)$ of a forest on their arcs, ignoring directions, is
```math
\rho(I)=\sum_{j\in I}u_j-\sum_{i:\, i,i+1\in I}\beta_i.
```
Indeed start with all selected circles disjoint. At every crossing having both circles selected, identify the two corresponding points. This gives the union of the selected arcs in $H$. The number of vertices touched is $\sum_{j\in I}m_j$ minus the number of edges of the induced Seifert subgraph on the selected circles. Its number of components equals that of the induced subgraph, including its isolated circles. Subtract to get the claimed rank formula, because the cycle rank of that subgraph is the sum of the ranks at the included levels. This last fact follows from generation by simple cycles and the disjoint edge sets of the $G_i$.

Apply the forest upper bounds to a prefix of the colors and to its complement. Since the full set has rank $\sum_j a_j$, they say exactly that
```math
0\le k_i=\sum_{j=0}^i (a_j-u_j+\beta_j)\le\beta_i .
```
To see that every corner occurs, order the colors in any priority order. There is an out-tree attaining the forest bounds for all initial segments in this order. For the first color, each weak component is strongly connected by balance. Contract the components, keeping isolated vertices, and apply induction to the remaining colors. Expand each component by a first-color out-tree rooted at the head of its unique entering tree arc, or at $r$ in the component containing $r$. This attains each successive bound, since contraction subtracts the first-color rank from each of those ranks. The same argument works if a color becomes entirely loops.

The rank formula now assigns each deduction $\beta_i$ to whichever of colors $i,i+1$ comes later. Thus $k_i=\beta_i$ if $i$ comes first in that pair, and $k_i=0$ otherwise. Any adjacent comparisons can be prescribed because the graph of consecutive colors is a path. So all corners occur. Varying just $k_i$ varies only $a_i,a_{i+1}$ at constant sum. The no-gap result for two colors fills in the integer box one coordinate at a time, beginning from its corners.

## What this proves about the coefficients

For a tree let $p_i$ be the number of choices of weight $t$ at level $i$ and $N_i$ the number of nonroot crossings there. Its arc counts satisfy
```math
a_j=p_j+N_{j-1}-p_{j-1},
```
where nonexistent levels have zero counts. Consequently $p_i-k_i$ is constant in the tree, by summing over $j\le i$. The minimum $k_i$ is zero, so the shifted count is precisely $k_i$. We obtain
```math
\tau(x)=\left(\prod_{j=0}^h x_j^{u_j-\beta_j}\right)
\sum_k c_k\prod_{i=0}^{h-1}(x_i/x_{i+1})^{k_i},
\qquad
\Delta(-t)\doteq \sum_k c_k\, t^{\sum_i k_i}.
```
Here $\doteq$ allows a signed monomial. No cancellation is needed in computing the absolute coefficients.

Fix $k_i$ outside an interval $L\le i\le R$. This is equivalent to fixing $a_j$ for $j<L$ or $j>R+1$, by the prefix formula on the left and the suffix formula on the right. For the remaining colors choose $x_j=w_j t^{\epsilon_j}$ with $w_j>0$ and $\epsilon_j$ either zero or one. Extract the fixed exterior exponents in $\tau$ first. Merging by the value of $\epsilon_j$ gives a two-color comparison, so the resulting polynomial has log-concave coefficients with no internal zeros. If all bits agree the result is a monomial. Up to a constant and a power of $t$, this polynomial is
```math
\sum_{k_L,\ldots,k_R} c_k
 \prod_{i=L}^R (w_i/w_{i+1})^{k_i}
 t^{\sum_{i=L}^R(\epsilon_i-\epsilon_{i+1})k_i}.
```
The ratios can be chosen arbitrarily positive. The nonzero differences of consecutive bits alternate in sign, and any alternating subsequence of signs can be obtained by switching the bit just at its prescribed indices. This proves the third property.

For Fox’s conjecture all differences must instead equal one at levels of positive width. Consecutive required differences of one cannot come from bits. In particular, the full mixed-volume formula and the two-color inequalities above leave a genuine additional step.

In fact one cannot conclude just from an arbitrary table of mixed volumes with the displayed support. To see this, take the plane with its ordinary integer lattice and polytopes
```math
K_0=[0,(4,0)],\quad K_1=\mathrm{conv}\{(0,0),(16,16),(1,0)\},
\quad K_2=[0,(0,4)].
```
For $i,j$ equal to zero or one, use $1-i,1+i-j,j$ copies of the three bodies respectively. The normalized mixed volumes, with rows indexed by $i$, are
```math
\begin{pmatrix}64&16\\16&64\end{pmatrix}.
```
The two diagonal entries are the segment length times the perpendicular width of the triangle. The others are the area of the rectangle and twice the area of the triangle. The distribution of $i-j$ stays log-concave under every positive reweighting by $a^i b^j$, since its middle entry is $64(1+ab)$ and its outer entries are $16a,16b$. The distribution of $i+j$ is $64,32,64$. This example uses arbitrary polytopes and makes no claim about realizability by a diagram.

## Checks

The accompanying Python script enumerates incoming choices for directed cycles arranged in consecutive levels. It compares two roots, the entire support box and all interval tests for a fixed choice of positive weights. In a separate small check, it projects nonnegative integer arc lengths directly to the quotient, counts distinct points and compares the top finite difference of the Ehrhart counts with the predicted normalized volume. Integer representatives suffice in that calculation. Indeed, a lattice point has an integral representative, and if adding the differences of real potentials makes it nonnegative, flooring those potentials preserves the inequalities with integral right hand sides. Color totals stay fixed by balance. These checks illustrate the formulas and are independent of the proof.
