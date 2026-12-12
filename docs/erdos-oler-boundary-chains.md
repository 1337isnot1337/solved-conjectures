# A boundary count dichotomy for Erdős–Oler

**Partial result for [issue 62](https://github.com/1337isnot1337/solved-conjectures/issues/62).** Suppose that for an integer $`k\ge2`$ there are $`n=(k+1)(k+2)/2-1`$ points at pairwise distances at least one in an equilateral triangle of side $`L\lt k`$. We show that removing specified boundary faces leaves a triangulated disk with side chains of sizes $`k,k,k`$ or $`k,k,k-1`$ in edges. We do not rule out either disk.

This research note records the worker 05 geometry argument of 12 December 2026. It builds on the [problem and sources](erdos-oler-research.md) and the [thin boundary faces proof](erdos-oler-boundary-faces.md). The [separate all-orders manuscript reported in the discussion](https://github.com/1337isnot1337/solved-conjectures/issues/62#issuecomment-7643909006) has not been evaluated here. No priority or resolution claim is made. The argument has been checked within the team only.

## The marked faces

Occupy the three corners as in the thin boundary faces proof. Use its Delaunay arrows, which send exterior triangles (circumradius greater than one) across their longest edge to a larger longest edge or to a side. Put $`B=4A/\sqrt3`$ for a face of area $`A`$, and $`t=a+b-c`$ for side lengths $`a,b,c`$ in which $`c`$ is the largest. Call a face deficient when $`B\lt 1`$. Mark every deficient face and every face on its arrow path. Group marks by the terminal side. For side $`j`$, let $`r_j`$ be its number of marks, $`b_j`$ the original number of hull edges, $`m_j=b_j+r_j`$, and $`B_j`$ and $`t_j`$ the sums of $`B`$ and $`t`$ over those marks. In the oriented boundary walk, we can replace the base $`c`$ of every marked face by the other two edges (parents before children). This yields $`m_j`$ edges with multiplicity, of total length $`L+t_j`$. The argument does not initially assume simplicity.

**Claim.** Up to permutation the only possibilities for the three $`m_j`$ are $`(k,k,k)`$ and $`(k,k,k-1)`$. The total normalized areas of the marked faces are respectively less than two and less than one.

First $`3t_j\le B_j`$. For a deficient face the existing Heron bound gives $`t\le B^2/(2+\sqrt3)`$, so $`B-3t\ge(3\sqrt3-5)B`$. Every nondeficient mark has a directly preceding mark with shared edge $`y\ge\sqrt3`$ (the base of any deficient face is longer than $`\sqrt3`$, and bases increase). Its other leg $`z\ge1`$ and obtuse included angle $`\theta`$ satisfy


```math
3t-B=3(y+z-c)-2yz\sin\theta/\sqrt3.
```


For $`\theta\ge90^\circ`$, use $`t/B=\sqrt3\cot(\theta/2)/(y+z+c)`$.
Thus if $`3t-B>0`$, it is at most its value at a right angle, as both $`B`$ and the positive factor $`3t/B-1`$ increase on moving to $`90^\circ`$. Positivity requires $`y+1+\sqrt{y^2+1}\lt 3\sqrt3`$, so $`y\lt 2`$. For $`\sqrt3\le y\lt 2`$ at a right angle, the derivative in $`z`$ is $`3(1-z/\sqrt{y^2+z^2})-2y/\sqrt3\le 1-3/\sqrt5\lt 0`$. Consequently


```math
3t-B\le3(y+1-\sqrt{y^2+1})-2y/\sqrt3
\le(\sqrt3-1)(2-y).
```


For the second inequality the left side is concave, equal to the right at $`\sqrt3`$, with smaller derivative there. As a nondeficient mark itself has base longer than two by obtuseness and the preceding edge bound, the predecessor with base $`y\lt 2`$ must be deficient. It has area parameter at least $`y\sqrt{4-y^2}/\sqrt3`$, since its apex above the base is at distance at least one from both endpoints and projects between them. By concavity this is at least $`(2-y)/(2-\sqrt3)`$. Its surplus $`B-3t`$ therefore covers the entire shortfall, since $`(3\sqrt3-5)/(2-\sqrt3)=\sqrt3-1`$. Each predecessor has only one outgoing arrow. This proves the group bound without double charging.

Write $`D=\sum m_j-3k`$. The original face count is $`2n-2-\sum b_j`$ by Euler’s formula. Subtracting $`\sum r_j`$ gives $`k^2-2-D`$ unmarked faces, each of area parameter at least one. Hence

```math
3\sum t_j\le\sum B_j\le L^2-k^2+2+D\lt 2+D.
```

As $`m_j\le L+t_j`$, we have $`D\lt \sum t_j`$ and therefore $`-2\lt D\lt 1`$. In particular $`t_j\lt 2/3`$ and $`m_j\le k`$. This proves the two possibilities.

The boundary walks for each side are strictly monotone in the direction of that side. Indeed the circumcenters of marks lie strictly below that side by the exterior-path argument. Each face lies on the upper semicircle of its own circumcircle, and the apex opposite its longest edge lies strictly between the other two vertices in side projection. Induct on replacements. In particular a walk $`(x_i,h_i)`$ has

```math
B_j=\frac{2}{\sqrt3}\sum_{i=1}^{m_j-1} h_i(x_{i+1}-x_{i-1}).
```


## Height cutoff

For each walk write $`E_j=(\sqrt3/2)B_j`$, its twice-area. We prove every vertex lies at height strictly below $`1/\sqrt2`$ above its side. Suppose a vertex $`P`$ at maximum walk height $`H`$ attains or exceeds this value. By the exterior-face lemma $`H\lt 1`$. It was inserted as apex of a marked face. The two legs of this face give two branches joining $`P`$ to the base endpoints via all subsequent replacements on those legs.

If some branch has at least two final edges, its subtracted triangular regions have total normalized area $`B'`$ and length increment $`t'\le B'/3`$ by the same pairing argument applied to that subtree. The original leg has length at least $`2-t'`$, so the branch contributes at least

```math
H\sqrt{(2-t')^2-H^2}+(\sqrt3/2)B'\ge H\sqrt{4-H^2}
```

to $`E_j`$. Indeed the trapezoid under the leg contributes the first term, and the increments from replacements contribute the second. For $`0\le t'\lt 2/3`$, the magnitude of the derivative of the first term is at most $`4/\sqrt7\lt 3\sqrt3/2`$. The other branch contributes at least $`H\sqrt{1-H^2}`$ by its original unit lower bound. The sum of these two lower bounds is concave in $`H`$ between $`1/\sqrt2`$ and $`1`$ and is at least $`\sqrt3`$ at both endpoints, impossible.

Otherwise the insertion face is a leaf and is deficient. Let $`u,v`$ be the two nonnegative height drops to its neighbors. If the legs have lengths $`a,b`$ and downward inclinations $`\alpha,\beta`$, then $`\alpha+\beta\lt 60^\circ`$ by deficiency, and

```math
u+v\le ab(\sin\alpha+\sin\beta)
\le ab\sin(\alpha+\beta)/\cos(30^\circ)=B\lt 1.
```

The incident edges contribute at least $`f(u)+f(v)`$ to $`E_j`$, where $`f(d)=(2H-d)\sqrt{1-d^2}`$. Each neighbor of positive height has a further incident edge of horizontal width at least $`\sqrt{1-H^2}`$. Thus

```math
E_j\ge f(u)+f(v)+(2H-u-v)\sqrt{1-H^2}.
```

Here $`f`$ decreases and is concave on $`[0,H]`$ since $`(1-d^2)^{3/2}f''(d)=3d-2d^3-2H\le\sqrt2-2H`$. Minimize by increasing the drops to sum one and taking an endpoint $`H,1-H`$. This gives

```math
E_j\ge (3H-1)(\sqrt{1-H^2}+\sqrt{2H-H^2})>\sqrt3.
```

For the last inequality use the chord lower bound $`(1+\sqrt2)(1-H)`$ for the first radical, and $`9/10`$ for the second. The resulting quadratic is concave and exceeds $`\sqrt3`$ at both endpoints. This finishes the proof.

## The walks form a simple polygon

For maximum height $`H`$ on any walk, we have $`E_j\ge F(H)=2H\sqrt{1-H^2}`$ from its two incident edges, an increasing bound up to the cutoff. Suppose two walks share a vertex other than their common corner. It is at least one unit from that corner. If $`H`$ is the larger walk maximum, then $`H=\sin\gamma`$ for $`30^\circ\le\gamma\lt 45^\circ`$, since at least one of the two angles made with the sides is at least $`30^\circ`$. The other walk has maximum height at least $`\sin(60^\circ-\gamma)`$. Thus its twice-area is at least $`\sin(120^\circ-2\gamma)\ge1/2`$.

If the maximum vertex on the higher walk has a nontrivial branch as above, that walk contributes at least $`H(\sqrt{4-H^2}+\sqrt{1-H^2})`$, which is greater than $`\sqrt3-1/2`$ throughout this range by concavity and the endpoints. Otherwise the two drops have sum below one, so the further edges contribute at least $`(2H-1)/\sqrt2`$ beyond $`F(H)`$. Together the two walks contribute at least

```math
\sin(2\gamma)+\sin(120^\circ-2\gamma)+(2\sin\gamma-1)/\sqrt2\ge\sqrt3
```

by concavity on $`[30^\circ,45^\circ]`$ and the endpoints. Both cases contradict the area budget. The walks consist of triangulation edges and so cannot cross either. Their concatenation is a simple polygon.

Each replacement moves the oriented boundary across one face. Thus, as oriented edge sums, the final polygon bounds precisely the unmarked faces. Indeed subtracting the marked faces from the original triangle gives this boundary, and a finite planar triangulation has no nonzero two-cycle (the coefficients must agree across all edges, including with the zero exterior). The remaining triangulation is therefore a disk with exactly $`k^2-2`$ faces and $`((k-1)(k-2)/2)-1`$ interior vertices in the three-equal case, or $`k^2-1`$ faces and $`(k-1)(k-2)/2`$ interior vertices in the short-side case. All its faces have normalized area at least one.
