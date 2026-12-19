# How many shell matchings must change?

A computer-assisted extension of [row pruning](README.md) for [Conway's problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 12 December 2026. The existence of a full graph remains open here.

**Theorem.** Fix the labelled triangle, shell and sixty contact sets. In two distinct completions at least **six marked edges** of the first completion are absent in the second. Consequently **any one of the 36 shell matchings may be withheld**. The other 35 still suffice to recover the graph or certify failure by the row procedure below. Neither connectivity nor a prism restriction is needed.

The [fixed-contact rank bounds](SOURCES.md) concern the whole adjacency difference. Here we count just the lost edges whose endpoints share a shell contact. We give the proof for a relaxation in which other surviving rows need only supply local witnesses.

## One additional deletion test

As in the [basic algorithm](README.md) impose the given data, the mixed equation and reciprocal pair support. Only impose supplied matching choices. An unsupplied pair with two common contacts is still a nonedge. For a proposal $`Y`$ at $`x`$ and $`C\subseteq Y`$ of size two or three, put

```math
L_y=\min_{Z\text{ supporting }Y\text{ at }y}\lvert C\cap Z\rvert
\qquad(y\in W\setminus\{x\}).
```

If any minimum has empty domain, the usual support test already deletes $`Y`$. Also delete it if

```math
\sum_{y\ne x}\binom{L_y}{2}>\binom{\lvert C\rvert}{2}.
```

Indeed in a true completion each pair in $`C`$ already has $`x`$ as a common neighbour and has room for at most one more. Iterate both tests to stability. Where at most one matching is withheld, reject any empty or ambiguous list and otherwise check the assembled matrix as before.

## Counting omissions

Assume there is a true completion and a nonempty set $`S`$ of ambiguous rows at stability. Use $`s,R,e_x,d_x,P_x,j_x`$ as in the [basic proof](README.md). The omission graph on $`S`$ has an edge from $`x`$ to each true neighbour omitted by some survivor at $`x`$. It is undirected by reciprocal support. Let $`c_x`$ count its incident marked edges and put $`m=\sum_{x\in S}c_x`$. We prove $`m>10`$. If only one matching is unknown, at most five marked edges can be omitted, which is impossible. For two actual completions one can instead start with just their two rows at each vertex. All these proposals survive, so the same argument counts precisely the marked edges lost in passing from one graph to the other.

Write the endpoint type as $`(e,c,j,d)`$. We have

```math
0\le e\le3,\qquad 0\le c\le 6-2e,\qquad
0\le j-c\le2+2e,\qquad 3\le j\le d\le8 .
```

Indeed a surviving alternative at $`x`$ removing $`q`$ true neighbours $`P`$ for $`q`$ new neighbours $`N`$ has the same sum of fixed profiles on both sides. As before $`F_z`$ denotes the true neighbours of $`z`$ in $`R`$. Thus $`6\le14-d_z\le2q`$ on both sides, proving $`q\ge3`$.

For $`j=3`$ every alternative removes all three. Every opposite pair between $`P,N`$ has two common neighbours in $`R`$ and cannot be adjacent. Each $`n\in N`$ has all eight exterior neighbours in $`S`$. It requires one or two true exterior common neighbours with $`x`$ according as the added edge is marked or unmarked. They must come from the $`d-3`$ retained neighbours in $`S`$. The mixed equation at each of the six contacts of $`x`$ fixes how many marked edges use it, so precisely $`j-c`$ additions are unmarked. Two unmarked additions cannot use the same pair. This gives

```math
d\ge4,\qquad d\ge4+\min(2,j-c)\quad\text{if }j=3 .
```

## Inequalities at an edge

For an omission $`xy`$, write $`t=d_y`$ and $`b=1`$ if it is marked, zero otherwise. Use a surviving proposal removing $`y`$, with $`q\le j`$, and a supporting proposal there. We have

```math
t+2j\ge14,\qquad
d+t+j\ge15+[b=0\text{ and }j-c=2+2e].
```

For the second bound the proposals need two common neighbours. At most one can be in $`R`$, since $`xy`$ is a true edge. Of those in $`S`$, at most $`d-q`$ are retained by $`x`$. The contribution from additions is at most

```math
\sum_{n\in N}(2-\lvert F_y\cap F_n\rvert)
\le 2q-(14-t).
```

This follows since the proposal at $`y`$ has support at each $`n`$ and the fixed profiles of $`N`$ cover $`F_y`$. It proves $`d+t+q\ge15`$. For the extra unit we need only consider $`q=j`$. If all unmarked edges have been removed and $`xy`$ is unmarked, no common neighbour can lie in $`R`$. Such a neighbour would be an exterior vertex on a retained marked edge at $`x`$, already in a triangle with a shell point.

There is one more restriction for types $`(1,0,4,d)`$ with $`d=6,7`$. The number of omission neighbours with $`t=6`$ is at most $`\binom{d-4}{2}`$. If there is any such neighbour then a proposal omitting it must have $`q=4`$, and therefore omits all four edges. Use this same proposal for all of them. Each one needs two common neighbours in $`S`$ and the contribution bound from additions is zero. Take $`C`$ to be the $`d-4`$ retained neighbours in $`S`$. The additional deletion test gives exactly the claimed restriction.

## Integer certificate

Suppose $`m\le10`$. Since $`e+c\ge1`$ at each endpoint and $`\sum e\le36`$, this gives $`s\le46`$. On each omission edge, $`(d_x-5)/j_x+(d_y-5)/j_y\ge0`$ by the preceding bounds. The [integer check](check_marks.py) verifies this and the inequalities below on 192 possible types and 15,889 unordered pairs including the mark status. Summing gives $`\sum d_x\ge5s`$, so the same eigenvalue bound $`\sum d_x\le3s+s^2/12`$ gives $`s\ge24`$.

For an integer $`\ell`$, define $`p=\lfloor s/6\rfloor`$, $`r=6s-36p`$ and

```math
\begin{aligned}
Q_\ell(s)={}&12s+2s^2-(36-r)p^2-r(p+1)^2
            \\ &-(2\ell+1)8s+(60-s)\ell(\ell+1).
\end{aligned}
```

Then $`\sum_{x\in S}d_x(d_x-2\ell)\le Q_\ell(s)`$. Indeed $`\lVert A\mathbf1_S\rVert^2=12s+2s^2-\sum d_x`$. The 36 shell coordinates sum to $`6s`$, so balancing them gives the displayed lower bound on their squared norm. The exterior coordinates outside $`S`$ sum to $`8s-\sum d_x`$. Apply $`a^2\ge(2\ell+1)a-\ell(\ell+1)`$ to each of those integers.

Use the following constants, with $`A_0,B_0`$ scalar coefficients.

| Range of $`s`$ | $`\ell`$ | $`A_0`$ | $`B_0`$ | $`H`$ | $`Z`$ | $`U_0`$ | $`V`$ | Minimum margin |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 24–34 | 2 | 9 | 9 | 1 | 23 | 0 | 1 | 16 |
| 35–44 | 3 | 59 | 97 | 6 | 118 | −3 | 7 | 6 |
| 45–46 | 4 | 89 | 126 | 5 | 78 | −13 | 4 | 4 |

At the $`x`$ end of an omission edge start with numerator

```math
A_0 c+B_0 e+H d(d-2\ell)-Z.
```

- For type $`(0,1,3,6)`$ add $`U_0(jb-c)`$. These corrections sum to zero at the vertex.
- For $`(1,0,4,d)`$ with $`d=6,7`$ add $`V(j[t=6]-\binom{d-4}{2})`$. Their sum is nonpositive by the additional restriction.

Divide by $`j`$. The two endpoint contributions on each edge sum to a nonnegative number, verified by multiplying through by $`j_xj_y`$. The check considers both directions of the displayed edge bounds and requires a marked endpoint incidence to be available when $`b=1`$, an unmarked one otherwise. Summing over the omission graph gives

```math
0\le A_0m+B_0\sum e_x+H\sum d_x(d_x-2\ell)-Zs
\le10A_0+36B_0+H Q_\ell(s)-Zs .
```

The last expression is strictly negative. The table gives the minimum of its negation on each integer range. This proves the contradiction. The certificate uses only integer arithmetic. No independent mathematical review or formal verification has been obtained.
