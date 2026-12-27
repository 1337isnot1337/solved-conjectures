# Pairing six terminals across two triples

Let $H$ be a finite loopless multigraph with six distinct terminals, in two classes $A,B$ of three. For a set $U$ of terminals let $h(U)$ be the minimum size of a cut with $U$ as the terminals of one shore.

**Theorem.** Suppose every nonempty set containing no terminal has cut size at least four and every cut isolating just one terminal on one shore has size at least two. Then at least one of the following holds.

* $h(A)\ge3$.
* There is a bijection $\pi:A\to B$ such that $h(\{a,\pi(a)\})\ge4$ for every $a\in A$.

These cut conditions will be used for a reduction toward <https://github.com/1337isnot1337/solved-conjectures/issues/375>. The theorem itself requires no flow hypothesis.

## Counting cuts by labels

Given a list of cuts, label each vertex by a bit per cut, recording its side. Call the vertices with a given label a cell. Write $d$ for Hamming distance on labels. The sum of the cut sizes is the sum of $d$ over edges, called the cost. The parity vector of cut sizes is the bitwise sum modulo two of the labels of the cells with odd cut size. This follows by adding the endpoint labels over all edges.

Choose some distinct labels $p$ as centers with nonnegative integer radii $r_p$. Suppose all center distances satisfy $d(p,p')\ge r_p+r_{p'}$. For each center count the cuts of the sets of vertices whose labels are at distances less than $1,2,\ldots,r_p$ from it. Radius zero counts no cuts. The sum of these cut sizes is at most the cost. In fact each label belongs to at most one positive-radius ball, and its number of memberships in the nested sets there is
$$
w(x)=\max(0,r_p-d(x,p)).
$$
Within one ball an edge pays the absolute difference of the two membership counts. Between balls it pays their sum. Both are at most its distance by the triangle inequality. A label outside all balls has weight zero. In case of equality every edge must attain its full distance in this count.

## Four terminals

First consider four terminals under the same two cut hypotheses. We claim that one of their three divisions into pairs costs at least four to separate.

Suppose otherwise. Use one cut of size at most three for each division, choosing sides to give the terminals labels $000,011,101,110$. The even cells, meaning cells whose label has even weight, have cut size at least two each. Nonempty odd cells have cut size at least four. Write $C$ for the cost. Edges between distinct labels of the same parity cost two. Edges between opposite parities cost one or three. Thus $C$ is at least the sum of the cut sizes of the even cells and has the same parity as this sum. The same holds for the odd cells. In particular $8\le C\le9$.

If $C=8$, all four even cells have cut size two. The odd cells also have even cut sizes, since there are at most two nonempty ones, each with cut size at least four, and their sum is even and at most eight. Thus each coordinate cut is even, impossible since all three are at most three.

If $C=9$, the four even cells have cut sizes $3,2,2,2$. There are no edges between distinct odd cells or at distance three, by equality for the even cells. The odd cells have total cut size odd and at most nine. Thus exactly one odd cell has odd cut size. As all three coordinate cuts have size three, this cell and the even cell of cut size three must be at distance three, by the parity vector $111$.

If there is just one nonempty odd cell, the even cell of cut size three must send all three edges to other even cells, costing six. The odd cell costs at least five more. If there are two nonempty odd cells their cut sizes are four and five. Equality for the odd cells now also forbids edges between distinct even cells. Therefore the three edges from the even cell of cut size three all go to the odd cell of cut size four. Their union has cut size $3+4-6=1$ and contains one terminal, a contradiction.

## Failure of a matching

Suppose $h(A)\le2$. Call a pair $a,b$ with $a\in A,b\in B$ bad when $h(\{a,b\})\le3$. If the other pairs have no perfect matching, Hall's theorem gives one of two cases, interchanging the classes if necessary.

1. One terminal forms bad pairs with all three opposite terminals.
2. Two terminals in each class give four bad pairs across the classes.

Indeed a Hall violation on a set of one or three gives the first case, and a violation on two gives the second.

### Three pairs with a common terminal

Take the three cuts of size at most three separating the bad pairs and a final cut of size at most two separating $A$ from $B$. Label the common terminal $p=1110$, the opposite terminals $1001,0101,0011$ and the two remaining terminals $q=0000$. The cost is at most eleven.

Use radius two at $p$ and radius one at each of the other four distinct labels. The distances meet the radius condition. Both sets counted at $p$ and the three opposite terminal cells contain one terminal each, so cost at least ten together. The cell at $q$ thus has cut size at most one. If it has cut size zero, delete that cell. The remaining four terminals satisfy the four-terminal hypotheses since no edge went to the deleted cell. The first three cuts separate their three divisions into pairs for cost at most three each, a contradiction.

Otherwise the cell at $q$ has cut size one and all inequalities are equalities. The two sets at $p$ and the three opposite terminal cells each have cut size two. All four coordinate cuts attain their bounds.

Distinct labels at distance one from $p$ cannot be adjacent since they have identical memberships in the counted sets. Their cells have total cut size at most four, by the two cuts at $p$. Hence if present, such a cell is unique and has cut size four. Likewise no edge joins two distinct labels outside all balls. The cells outside all balls have total cut size at most $2+3\cdot2+1=9$ by summing the cuts of the outer balls. Each nonempty such cell has cut size at least four, so at most one of them has odd cut size. The parity vector must be $1110$, yet the only odd cell inside the balls is labeled $0000$ and no outside cell has label $1110$. This rules out the first case.

### Four pairs on a rectangle

Use the four bad-pair cuts in row order, and last the cut separating the classes. The labels are
$$
A:\quad 11001,\quad 00111,\quad 00001,\qquad
B:\quad 10100,\quad 01010,\quad 00000.
$$
The cost is at most fourteen. In the displayed order use either of the following assignments of radii.
$$
(2,2,0\,;\,1,1,1),\qquad (1,1,1\,;\,2,2,0).
$$
In each assignment the distances meet the radius condition. Each of the seven sets counted contains just one terminal, even when a center has radius zero. Thus both counts attain the full cost of fourteen, each counted cut has size two, and all four bad-pair cuts have size three.

Every terminal cell therefore has cut size two. At each of the four centers used with radius two, the cells at distance one from it have total cut size at most four, with no edges between distinct such cells, just as before. Any such nonempty cell contains no terminal and has cut size four.

There are no other occupied cells. Indeed a label outside all balls in both assignments has zero memberships in both counts. If it has an edge to a different label, that label's membership counts must both equal the positive distance of the edge. But a terminal label has counts $(2,1),(1,2),(0,1)$ or $(1,0)$. A label at distance one from a radius-two center is not a terminal label and has counts $(1,0)$ or $(0,1)$, since the four such centers have pairwise distance at least three. All other labels have two zero counts. No edge to a different label is possible, contradicting the lower bound four on the cut of a nonempty cell with no terminal.

All cell cut sizes are even, contradicting the four odd coordinate cuts. This excludes the last Hall obstruction and proves the theorem.
