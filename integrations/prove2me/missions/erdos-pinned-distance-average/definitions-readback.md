**Plane.** The plane is the real Euclidean space with coordinates indexed by the two-element set $`\{0,1\}`$, with its usual Euclidean distance.

**Pinned count.** For every finite set $P$ in the real Euclidean plane and every point $p$ of that plane, the pinned count is the natural number $`|\{\mathop{\mathrm{dist}}(p,q): q\in P\setminus\{p\}\}|`$. Repeated distance values count once. The point $p$ may lie outside $P$, in which case removing it leaves $P$ intact. An empty set of points after removal gives count zero.

**No four cocircular.** A finite set $P$ in the real Euclidean plane has this property exactly when $`|\{p\in P:\mathop{\mathrm{dist}}(c,p)=r\}|\le 3`$ for every point $c$ of the plane and every real $r$. A negative $r$ gives an empty set and $r=0$ counts at most the center. The property holds whenever $|P|\le 3$.

**No three collinear.** A finite set $P$ in the real Euclidean plane has this property exactly when, for every $a,b,c\in P$, the three inequalities $a\ne b$, $a\ne c$, and $b\ne c$ together imply that the set $`\{a,b,c\}`$ is noncollinear over the reals. The implication is vacuous for repeated points and holds for all triples when $|P|\le 2$.
