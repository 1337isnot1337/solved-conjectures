# Local versus spanning cycles in the linear four-set reduction

The [four-set reduction](FOUR-SETS.md) asks for a cycle covering all points of **its own** chosen hyperedges. Even with arbitrarily large uniform point degree, linearity and four equal classes, one cannot require a cycle through all points of the ambient hypergraph. The construction below gives such an obstruction, locates witnesses inside it, and gives a strictly Hall-expanding balanced example without any witness.

## A sufficient condition on a subset of points

For a set $U$ of points, keep only four-sets contained in $U$. On $U$ form a graph by joining the six pairs in each retained four-set. If this graph has minimum degree at least $|U|/2$ and $|U|$ is sufficiently large, there is a witness using all of $U$. Color each graph edge by a four-set supplying it, choosing arbitrarily in case of a tie. Each color occurs at most six times. The rainbow Dirac theorem of Coulson and Perarnau gives a Hamilton cycle using each color at most once. Lift each cycle edge through its chosen label. Every such label sees all four of its points on the lifted cycle. This proof also works when the original family has repeated pairs. [Coulson–Perarnau, *A Rainbow Dirac's theorem*](https://doi.org/10.1137/18M1218881)

## A regular construction in which the subset matters

Let $q\ge4$ be a prime power and take a finite field of order $q$. Choose a field element $h$ different from zero and one. Use four point classes $A,B,C,D$, each indexed by the field. For every ordered pair $(a,b)$ introduce a label whose support is
```math
A_a,\quad B_b,\quad C_{a+b},\quad D_{a+hb}.
```
Every pair of points from different classes lies in exactly one support, since the four linear forms are pairwise independent. This incidence graph has $q^2$ labels, $4q$ points, and $4q^2$ incidence edges. Each point has degree $q$. It is connected, and deleting any one incidence keeps it connected. Indeed, for a label $l$ and one of its points $p$, choose a different label $l'$ through $p$, and two classes different from the class of $p$. The point of $l'$ in the first and the point of $l$ in the second determine a third label. This gives a 6-cycle containing the incidence $lp$.

Keep the vertices of this incidence graph as a set of *centers*. Replace each of its incidences $lp$ by a private copy of the same incidence graph with the corresponding incidence $l'p'$ deleted. Add the edges $lp'$ and $l'p$ between the centers and that copy. The old center edge $lp$ is removed. The new system remains connected and four-partite, has label degree four and point degree $q$, and remains linear. Each copy is linear internally. Any cycle leaving a copy must use both its new attachment edges and a path between the terminals that lost their original incidence. This gives no new cycle of length four.

Deleting the $q^2+4q$ centers leaves $4q^2$ connected components, each containing ordinary points. A simple cycle meeting the centers can visit at most $q^2+4q$ of these components, by cutting the cycle at the visited centers. A cycle avoiding the centers stays in one component. Thus no cycle visits all points, even as the hyperedge-to-point ratio $q/4$ tends to infinity.

For $q=4$ the entire connected incidence graph is 4-regular with equal shore sizes. If a cycle saturates all four incidences of each of its labels, the equal number of selected points must use all four of their incidences to those same labels, by counting. Such a cycle would span the entire connected graph. The separator rules this out. The same edge count shows that every nonempty proper label set has strictly more neighbors than labels. This gives a linear four-partite obstruction to a proof from strict Hall expansion alone.

## Locating the smaller witnesses

For every prime $q\ge5$, set $h=2$. Within any private copy, there is a cycle through all $4q$ points of that copy which avoids the label of its deleted incidence. In the template take the cyclic order consisting of the following four successive points for $i=0,1,\ldots,q-1$, with field arithmetic:
```math
A_i,\quad B_i,\quad C_{2i+1},\quad D_{3i}.
```
Each neighboring pair determines one label $(a,b)$. Along the four kinds of gaps, including the gap to $A_{i+1}$, the respective values of $b-a$ are
```math
0,\qquad -1,\qquad -3,\qquad -3/2.
```
They are distinct modulo every prime $q\ge5$. Within any gap kind the $q$ labels are distinct, so the lifts use $4q$ distinct labels. Translating every label by $(0,t)$, with the induced translations on its point classes, shifts all four differences by $t$. At most four translations use a prescribed label, leaving a translation that avoids it. The translated lifted cycle uses only intact incidences in the copy and attains the target.

The computations checked all pair incidences in the constructed systems at $q=4,5,7$ and the displayed cyclic orders at the six primes from 5 through 19. The counting and field arguments give the stated infinite families. The open step in [Erdős #642](https://www.erdosproblems.com/642) is to locate a suitable subset in every sufficiently dense host. [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121)
