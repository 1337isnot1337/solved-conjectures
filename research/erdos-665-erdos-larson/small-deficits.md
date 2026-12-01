# All successes at deficit at most one

Let $D(v,C)$ denote the strict condition $b(v)>\sqrt v-C$ in Erdős problem 665. For each fixed $0<C\le1$ and all sufficiently large $v$, this condition holds **if and only if** $v$ belongs to the following list for some order $q$ of an actual projective plane. There is no hypothesis on the plane, its symmetries or its arcs. Rows are cumulative.

| When to include | Sizes supplied by order $q$ |
| --- | --- |
| Every $C>0$ in this range | $q^2+q+1$, $q^2+1$, $q^2$ |
| $C\ge1/2$ | $q^2+q$, $q^2-q$ |
| $C>1/2$ | $q^2-q+1$, $q^2-q+2$ |
| $C=1$ | $q^2-1$, $q^2-2q$ |

In particular at most $9\sqrt X+O_C(1)$ sizes through $X$ work for any fixed $C\le1$. Each row is realized using only deletions from full lines. The unknown set of plane orders is retained in the classification.

## Necessity

Shrikhande and Singhi embed the design into a plane of order $q=\sqrt v+O(1)$, hence it has $H=q^2+q+1-v=O(q)$ holes. Call lines with at most one retained point exceptional. Only boundedly many are exceptional, since $a$ of them require at least $aq-\binom a2$ holes. Some retained point misses them all. Its pencil gives $v\ge1+(q+1)(k-1)$ for minimum block size $k$. Write $k=q-j$ with $j=O(1)$. Then $\sqrt v-k\ge j/2-O(1/q)$, so $-1\le j\le2$ at sufficiently large $q$. [Embedding theorem](https://doi.org/10.1007/BF02579251)

At minimum $q+1$, the pencil bound gives the whole plane.

At minimum $q$, the same bound gives $H\le q+1$. Any two holes lie on an exceptional line, and two exceptional lines would require $2q-1$ holes. Thus if $H\ge2$ all holes are on a single exceptional line, giving $H=q$ or $q+1$. With $H=1$ the size is $q^2+q$.

At minimum $q-1$, the strict inequality at $C\le1$ gives $v<q^2$ and hence $H\ge q+2$. The pencil bound gives $H\le2q+2$, allowing at most two exceptional lines. With none, lines carry at most two holes, so the pencil at one hole gives $H\le q+2$. With one exceptional line completely erased, any other two holes would create a second exceptional line. If the exceptional line retains a point $P$, any pair of off-line holes must join through $P$. There are at most two such holes since the joining line is ordinary. In either case $H\le q+2$.

With two exceptional lines one has $H\ge2q-1$, and every hole belongs to their union. Indeed from an off-union hole choose a line missing their intersection and any retained trace points on them. This creates a third exceptional line. Hence $`H\in\{2q-1,2q,2q+1\}`$. Altogether the sizes here are $q^2-1$ and $q^2-q+i$ for $0\le i\le2$, subject to the strict inequality.

A minimum of $q-2$ requires $C=1$ for large $q$. The pencil bound and the strict threshold give $q^2-2q-2\le v<(q-1)^2$. Thus $3q+1\le H\le3q+3$, and there are at most three exceptional lines. Any hole off them would have $q+1$ ordinary lines through it partitioning the retained points, forcing $v\ge(q+1)(q-2)$, which exceeds this size range. Three lines cover at most $3q+1$ points. Thus $H=3q+1$ and $v=q^2-2q$.

## Constructions and endpoints

Keep the full plane, delete one point, or delete $q$ or $q+1$ points of a single line. These give the first row and the size $q^2+q$ with the minimum block sizes just considered. For $q^2-1$ erase one full line and one further point. For $q^2-q+i$ erase two full lines, then restore $i=0,1,2$ private points, at most one on either line. For $q^2-2q$ erase three concurrent full lines. Every ordinary line in these last two constructions loses at most two or three points respectively, and the exceptional traces contain at most one point.

The deficit of $q^2+q$ at minimum $q$ tends to $1/2$ from below. At $q^2-q+i$ the comparison with $1/2$ at minimum $q-1$ follows by comparing $q^2-q+i$ with $(q-1/2)^2=q^2-q+1/4$. Of the three sizes only $i=0$ passes at equality. The deficits at $q^2-1$ and $q^2-2q$ tend to one from below. At $q^2+1$ the deficit tends to zero from above. These comparisons give exactly the cumulative rows of the table.
