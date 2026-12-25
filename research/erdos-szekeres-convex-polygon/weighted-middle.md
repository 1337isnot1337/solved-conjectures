# At most eighteen points can be the middle of a decreasing triple

[Erdős 107](https://www.erdosproblems.com/107) · [Issue 394](https://github.com/1337isnot1337/solved-conjectures/issues/394) · [Exact example check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-szekeres-convex-polygon/weighted-middle.py)

Give two adjacent vertices of a planar convex hull weight two and each of the remaining points $`R`$ weight one. Assume general position and that every subset in convex position has weight at most six. Use the [coordinates from the two anchors](https://github.com/1337isnot1337/solved-conjectures/blob/d6718375d6aba06a9da9a09e8ee7fd08ef81510b/research/erdos-szekeres-convex-polygon/weighted-hull-sweep.md#the-two-orders). In increasing $`x`$ order call a pair a **fall** if $`y`$ decreases and a **rise** otherwise. Let $`W`$ consist of the points that have both an incoming and an outgoing fall. Pairs need not be consecutive.

**Theorem.** We have $`|W|\le18`$. Equality occurs and forces $`|R|=20`$. If there is no decreasing subsequence of length six, then $`|W|\le16`$.

In particular, among 21 ordinary points at least four would have to lack an incoming or an outgoing fall. The [weighted obstruction problem](https://github.com/1337isnot1337/solved-conjectures/blob/d6718375d6aba06a9da9a09e8ee7fd08ef81510b/research/erdos-szekeres-convex-polygon/weighted-obstructions.md) asks us to exclude 21 altogether. That step and the original convex polygon conjecture remain open here.

## Two orders

The anchor lifts are $`p=(0,-1,0)`$ and $`q=(-1,0,0)`$, and ordinary lifts are $`(x,y,1)`$. The signs of determinants are preserved up to a common reversal. Both coordinates are tie-free on $`R`$. Exchanging coordinates exchanges anchors, reverses each fall and preserves $`W`$.

A cup has increasing consecutive slopes, a cap decreasing ones. Lengths count vertices. We use three elementary facts in either coordinate order.

1. A fall followed by any edge gives a positive turn. For a rise after a fall this follows from slopes. A negative turn on two falls would make a convex pentagon with the two anchors, of weight seven.
2. There is no five-cap, since it would be convex together with $`p`$. There is no seven-cup. A cup and cap with common endpoints form a convex polygon, so their lengths sum to at most eight.
3. A six-cup beginning at $`s`$ and ending at $`t`$ admits no incoming fall at $`s`$, by prepending. Every point strictly between $`s`$ and $`t`$ lies below the chord $`st`$, by the opposite cap of length three. If $`t`$ has an incoming fall, then $`y_t\lt y_s`$. Indeed, if $`y_t>y_s`$, every point before $`t`$ has smaller ordinate than $`t`$, by the previous two observations.

A decreasing six-tuple is a cup. Its first point $`A`$ is highest in $`y`$. In fact, a higher point could neither precede the first point nor lie between the endpoints by fact 3, and any point after the last could be appended by fact 1. Its last point $`B`$ is rightmost in $`x`$. Thus all decreasing six-tuples have these same endpoints.

There is no rising four-cap ending in $`W`$, since we could append an outgoing fall and get a five-cap. Exchanging coordinates excludes a rising four-cup ending in $`W`$. Also $`W`$ has no six-cup in either order, by prepending a fall. It has no decreasing five-tuple, since we could extend at both ends.

## Six labels

Consider any subset $`U`$ of the ordinary points with no rising four-cup or four-cap and no decreasing five-tuple. For $`i\in U`$ let $`P_i`$ be **one plus** the longest decreasing subsequence length in $`U`$ ending there. Define $`S_i`$ in the same way using subsequences starting there. Thus

```math
2\le P_i,S_i\le5,\qquad P_i+S_i\le7.
```

A fall increases $`P`$ and decreases $`S`$. Each row of constant $`P`$ or constant $`S`$ is rising.

For a rising pair $`ij`$ in $`U`$, let $`u,d`$ be the maximum numbers of edges of a rising cup and a rising cap, respectively, beginning with that pair. Label the edge by

```math
r_{ij}=(3-u,3-d)\in \{1,2\}^2.
```

On successive rises $`ij,jk`$ the first coordinate of the label strictly increases at a positive turn, and the second strictly increases at a negative turn. Indeed we can prepend $`i`$ to the appropriate chain starting with $`jk`$.

Let $`J_i`$ be the complement in this square of the upward closure of all labels on rises out of $`i`$, in coordinatewise order. Then $`r_{ij}\in J_j\setminus J_i`$. No outgoing label at $`j`$ can be weakly below $`r_{ij}`$ in both coordinates. The six possible downsets are

```math
0=\varnothing,\quad a=\{(1,1)\},\quad
h=a\cup\{(2,1)\},\quad v=a\cup\{(1,2)\},\quad
L=h\cup v,\quad F=\{1,2\}^2.
```

Points with the same label form a decreasing subsequence. In a rising row the labels are distinct and, when comparable by inclusion, occur smaller first. In particular each row has at most six points.

On a rising triple the following labels force the indicated turn.

| Cap | Cup |
| --- | --- |
| $`0,h,L`$ | $`0,v,L`$ |
| $`a,h,F`$ | $`a,v,F`$ |

For instance a rise from $`h`$ to $`L`$ has label $`(1,2)`$, so the turn into that edge must be negative. A rise from $`a`$ to $`h`$ has label $`(2,1)`$, so the turn out of it must be negative. Interchange coordinates of the labels for the other column. In particular **any rise into the start of a $`v`$ to $`L`$ rise makes a cup with it**.

## Counting rows

**Three rows contain at most sixteen points.** Take the rows $`P=2,3,4`$ in that order, or $`S=4,3,2`$ in that order. A repeated label goes by falls from earlier to later rows. Suppose at most one of the eighteen slots is empty.

Use a top cap $`t,m,e`$ labelled $`0,h,L`$, a bottom cup $`b,n,f`$ labelled $`0,v,L`$, and the middle point $`w`$ labelled $`0`$. We have falls $`t,w,b`$ and $`e,f`$. Thus

```math
t,w,b,n,f \quad\text{is a cup},\qquad
t,m,e,f \quad\text{is a cap}.
```

Their union is a forbidden convex heptagon. The same construction works with $`a,F`$ replacing $`0,L`$ throughout. At least one construction is available unless the missing slot is top $`h`$ or bottom $`v`$. If top $`h`$ is missing, the top quadruple $`0,a,L,F`$ must have a negative consecutive turn, since it cannot be a cup. Use that triple as the top cap and the corresponding bottom cup through $`v`$. A missing bottom $`v`$ is handled by a positive consecutive turn on the bottom quadruple and the corresponding top cap through $`h`$.

**If $`U`$ has no six-cup in either order then $`|U|\le18`$.** Suppose we have nineteen points, restricting to nineteen and recomputing the labels if needed. Each of the rows $`P=5`$ and $`S=5`$ must have at least three points by the preceding count.

At $`P=5`$ a rising cup of three vertices cannot start, since a decreasing four-tuple ending there would extend to a six-cup. Thus every outgoing rising label has first coordinate two, so $`J`$ contains $`v`$. The row consists exactly of $`v,L,F`$. Dually the $`S=5`$ row consists exactly of $`h,L,F`$. By the sum bound on $`P+S`$, these two rows lie in $`S=2`$ and $`P=2`$, respectively.

Neither $`0`$ nor $`a`$ can occur three times. Three occurrences would form a decreasing triple in $`P=2,3,4`$ and $`S=4,3,2`$. Its first point can start a cap through $`h`$ to $`L`$ (for $`0`$) or $`F`$ (for $`a`$) in $`P=2`$, using the $`S=5`$ row. Its last point can start the corresponding cup through $`v`$ in $`S=2`$, using the $`P=5`$ row. The repeated end label falls from $`S=5`$ to $`S=2`$, so we again get the forbidden heptagon. Each of $`h,v`$ is missing from one of the four rows of the appropriate depth, and each of $`L,F`$ occurs at most four times. This gives at most $`2+2+3+3+4+4=18`$ points.

Applying the count to $`W`$ gives the first bound. If there is no decreasing six-tuple in $`R`$, then $`W`$ has no decreasing four-tuple. In that case the three-row bound gives sixteen.

## Equality

Suppose $`|W|=18`$. There is a decreasing four-tuple in $`W`$, hence a decreasing six-tuple in $`R`$ with the endpoints $`A,B`$ above. Both are outside $`W`$. Suppose $`|R|>20`$. If $`A`$ were leftmost and $`B`$ lowest, every other point would have an incoming fall from $`A`$ and an outgoing fall to $`B`$. Thus, exchanging the coordinates if needed, the leftmost point $`z`$ differs from $`A`$.

Put $`U=W\cup\{z\}`$ and recompute all the labels there. This set of nineteen still has no rising four-cup or four-cap, since any such chain ends in $`W`$. It has no decreasing five-tuple, since the last vertex would be in $`W`$ and appending a fall would give a decreasing six-tuple starting at a point other than $`A`$. There is no six-cup in the exchanged order. It would have to start at $`z`$ by prepending, but in that order $`z`$ has no outgoing fall and the cup would be rising throughout.

So the $`S=5`$ row is still exactly $`h,L,F`$. By the eighteen-point bound there is a six-cup in the original order. Each such cup starts at $`z`$ and ends in $`W`$. By fact 3 all its other vertices are below $`z`$ and it ends strictly before $`A`$. It begins with at least three falls, since otherwise it ends with a rising four-cup. In particular $`z`$ belongs to $`S=5`$ and has label $`h`$, first in that row. Call the remaining two vertices of this row $`l,f`$, with labels $`L,F`$. Each starts a decreasing four-tuple in $`W`$, hence lies after $`A`$, by extending at both ends.

Consider the $`P=5`$ row.

* Every member $`c`$ before $`A`$ ends a decreasing four-tuple from $`z`$. A four-tuple in $`W`$ would lie after $`A`$. Thus $`c`$ is below $`z`$, and rises to both $`l`$ and $`f`$. The triple $`c,l,f`$ must turn negatively, since a positive turn would complete a six-cup ending after $`A`$. If two such members $`c,c'`$ occur in that order, then $`c,c',l`$ likewise turns negatively. This makes $`c,c',l,f`$ a rising four-cap. So there is at most one member before $`A`$, and there is one, the fourth vertex of the six-cup above.
* Every member after $`A`$ has label $`v,L`$ or $`F`$, since starting a rising cup of three vertices there would complete a six-cup ending after $`A`$. If all three labels occur there, the preceding member $`c`$ and the members labelled $`v,L`$ form a forced rising cup, again impossible.

Consequently $`P=5`$ has at most three members. The $`P=2`$ row starts with $`z`$ labelled $`h`$, so it has at most four members. The remaining two rows have at most six each. Since $`4+6+6+3=19`$, equality holds throughout. The $`P=2`$ row is $`z,b,l,f`$ in that order, with $`b`$ labelled $`v`$.

Return to the six-cup from $`z`$ with fourth vertex $`c`$. The point $`b`$ is above $`z`$, so it must come after the cup ends, by fact 3 and the chord condition. Thus $`c,b,l`$ is a rising triple with last two labels $`v,L`$, forcing a cup. Adding it to the initial four vertices through $`c`$ gives a six-cup ending after $`A`$. This final contradiction proves $`|R|=20`$.

## A sharp configuration

Use the template

```math
(0,0),(1,2),(2,3),(3,30),(4,31),(5,33).
```

Translate subsets of it by $`10000(i,(7-i)^2)`$ for $`1\le i\le6`$. In order take the first point, the last three points, the full template twice, the first three points and the first point. These layers rise internally and fall between layers. Exactly the eighteen points in the four inner layers belong to $`W`$.

Use the two anchor lifts above. All lifts lie in the open half-space $`500000z-x-y>0`$, so positive rescaling gives a finite configuration with the anchors adjacent on a supporting line. The [Python check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-szekeres-convex-polygon/weighted-middle.py) tests every triple determinant for nonvanishing and every selection of weight seven for convexity. It marks both endpoints of a pair when the remaining points are strictly on one side of its line. A selection is convex exactly when all its vertices are marked. Any heavier convex selection could be reduced to weight seven by deleting ordinary points.

The count of selections was 77,520 with no anchors, 31,008 with one and 1,140 with two. None of the 109,668 selections was convex. The upper bound uses only the argument above. Separate OpenAI Codex agents reviewed the argument and the final manuscript. OpenAI Codex ran the exact example check. There is no Lean formalization of the argument here.
