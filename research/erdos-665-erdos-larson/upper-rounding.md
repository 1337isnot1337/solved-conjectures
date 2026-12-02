# Which near-full restrictions beat the pencil average?

Fix a projective plane of order $q$ and retain $v$ of its points. The blocks are the traces of size at least two. Write $H=q^2+q+1-v$ and let $k$ be the smallest block size. For every fixed $A>0$ and all sufficiently large $q$, among $0\le H\le Aq$ a restriction with $k>v/(q+1)$ exists exactly at $H=0$ and at the integers in the following intervals, intersected with the prescribed range:
```math
eq-\binom e2\ \le H\ \le eq+1,\qquad 1\le e\le \lfloor A\rfloor+1 .
```
Each such nonempty interval is realized in every plane of that order, with $k=q+1-e$. This determines the exceptional rounding within the specified plane. Different containing orders can give different optima.

Call a line exceptional when it retains at most one point. If some hole lies on no exceptional line, its pencil partitions the $v$ retained points into $q+1$ blocks, giving $k\le v/(q+1)$. Thus a strict improvement requires all holes to lie on exceptional lines. Their number $e$ is bounded: for any fixed $b$ of them their holes already have union at least $bq-\binom b2$. Taking $b=\lfloor A\rfloor+2$ excludes $e\ge b$ for large $q$. All holes are on their union, which has at most $eq+1$ points for $e\ge1$ since every further line meets the first. Counting holes on each selected line gives the lower bound $eq-\binom e2$. If $e=0$ the plane is full.

Conversely take $e$ distinct lines, delete their union, and put back one private point on each of any $j$ of them, for any $0\le j\le e$. Private points exist since $e$ is bounded. For a union of size $s$ this yields all hole counts from $s-e$ to $s$. All unselected lines lose at most $e$ points. There is an unselected line avoiding all pairwise intersection points of the selected lines and all the points put back: pencils through those $O(e^2)$ forbidden points and the selected lines exclude only $O(e^2q+e)$ lines. Such a line loses exactly $e$ points. Hence $k=q+1-e$.

A concurrent choice has union size $eq+1$. A choice with no three concurrent has size $e(q+1)-\binom e2$ and exists by successively avoiding pencils through earlier intersections. Connect these choices by replacing one line at a time. For $e\ge2$ each replaced line meets the other $e-1$ lines in between one and $e-1$ distinct points, so any swap changes the union size by at most $e-2$. The consecutive intervals from keeping private points overlap, covering all claimed integers. For $e=1$ the two possibilities are immediate. Throughout this range,
```math
(q+1)(q+1-e)-v=q-e(q+1)+H\ge q-e-\binom e2>0
```
for large $q$. The full plane also beats its pencil average. The same avoided-pencil argument determines $k$ for any restriction in which all holes lie on the bounded collection of exceptional lines: avoid every retained point on them and every pairwise intersection.

This gives the bounded-hole rounding criterion used in the [frequency estimate](linear-frequency.md) without any field assumption on the containing plane. It places no restriction on which plane orders exist.
