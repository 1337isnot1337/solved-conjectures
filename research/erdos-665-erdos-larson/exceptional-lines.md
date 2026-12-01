# The sharp threshold for almost empty lines

This note distinguishes two geometric conditions in [the reduction for Erdős problem 665](README.md). Testing any fixed displacement from a plane's point count detects bounded gaps between **ordinary** plane orders. Testing the growing displacement in that reduction also detects bounded intersections with lines. The arguments below do not decide whether either set of orders has bounded gaps.

## An exact count

Let $S$ be a point set in a plane of order $q$ and put $Q(t)=t^2+t+1$. Fix an integer $i$ with $1\le i<q$, write $t=q-i$ and $u=|S|-Q(t)$. Select $2i$ lines which each meet $S$ at most once, if such lines exist. Let $E$ count selected lines disjoint from $S$, let $J$ count unordered pairs of selected lines whose intersection belongs to $S$, and let $F$ count holes (points outside $S$) lying on none of these lines. For each hole $x$, let $m_x$ count the selected lines through it. Then

```math
i^2-u=E+J+F+\sum_{x:,m_x\ge3}\binom{m_x-1}{2}.
```

Indeed, summing the number of holes on each selected line gives $2iq+E$. Of the pairs of selected lines, exactly $\binom{2i}{2}-J$ meet at holes. For a hole covered $m$ times, summing its incidences and subtracting its pairs counts it $m-\binom m2$ times. For $m\ge1$ adding $\binom{m-1}2$ counts it once. Adding the uncovered holes gives the total $Q(q)-Q(t)-u=2iq+i-i^2-u$. Rearrangement proves the identity.

Thus $u\le i^2$. At equality every selected line has exactly one point of $S$, that point lies on no other selected line, no three selected lines are concurrent, and every hole is on them. Conversely, choose $2i$ lines with no three concurrent, retain a private point on each, and delete every other point on their union. These operations give equality whenever private points are available. For smaller $u$, the displayed identity gives the precise budget for departures from equality.

## Constructing the designs below the threshold

Fix $i\ge1$ and an integer $u\le i^2$. In every plane of sufficiently large order $q$ the following construction has exactly $Q(q-i)+u$ points. Choose $2i$ lines with no three concurrent, by avoiding the finitely many intersection points of previously chosen pairs when choosing the next line. The pencils at those points and the previously chosen lines exclude only $O_i(q)$ of the $Q(q)$ candidate lines. Each selected line has $q+1-(2i-1)$ private points, so keep one as in the equality construction.

Now delete $i^2-u$ further points outside all selected lines, with no three of the further points collinear. This is possible by avoiding the selected lines, the finitely many secants already determined, and the points already chosen. The number of prohibited points is $O_{i,u}(q)$. Every unselected line loses at most $2i$ points to the first deletion and at most two to the second. Thus its trace has at least $q-2i-1$ points. The selected lines have singleton traces. All traces of size at least two form a pairwise balanced design, as each point pair determines its unique ambient line. Once $q$ is large these blocks are proper. This also proves sharpness of the threshold in arbitrary planes. No assumption on coordinates or the presence of an oval is needed.

## Consequence for the full problem

Fix any nonempty finite set of integer offsets $U$. The following statements are equivalent.

- The orders of finite projective planes have bounded gaps.
- For some constant $C$, for all sufficiently large integers $t$ and every $u\in U$, there is a design witnessing $D(Q(t)+u,C)$ in the notation of the [main note](README.md).

For the forward direction, choose an integer $L\ge1$ with $L^2\ge\max U$. If the gap bound is $B$, some plane order $q=t+i$ has $L\le i\le L+B$. The construction above applies uniformly since $i$ and $u$ range over finite sets. For all large $t$ we have $\sqrt{Q(t)+u}<t+1$. Each surviving block has size at least $q-2i-1=t-i-1$, which is greater than $\sqrt{Q(t)+u}-(L+B+2)$.

For the converse, fix any one $u\in U$ and embed the asserted designs by Shrikhande and Singhi's Theorem 1.1. The resulting orders differ from $t$ by a bounded amount, which gives bounded gaps. [Embedding theorem](https://doi.org/10.1007/BF02579251)

The [finite checker](check_exceptional_lines.py) tests the counting identity across all point subsets of the planes of orders two and three, using one admissible line choice per offset and subset. It also builds equality examples in six prime-order planes. The general proofs above use only the incidence axioms.

The unknown implication from frequent ordinary plane orders to frequent orders supporting a set of $q$ points with bounded line intersections is precisely the difference between this test and the sparse test for the full conjecture.
