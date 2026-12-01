# A two-cluster tradeoff between perpendicular projections

**Erdős #217, issue #1188. Partial obstruction.** In the two-cluster geometry of [the transverse-strip bound](two-cluster-transverse.md), the bound of two apices per base can be charged more precisely. A second apex consumes a distinct close-projection pair in the *other* cluster, in the perpendicular coordinate.

Keep the notation from the earlier note: $A,B$ partition a crescent, have sizes $a\le b$, lie in disks of radii $r_A,r_B$ with center distance $D$, and their cross distances are distinct from all internal distances. Let $u$ point along the line of centers, put $R=r_A+r_B$, and let $v$ be perpendicular to $u$. For a block $X$ and a direction $w$, write $P_X(w)$ for the number of unordered pairs in that block whose coordinate difference in direction $w$ is at most $2r_XR/D$. If $I_{AB}$ counts pinned isosceles triples with apex in $A$ and base in $B$, then
~~~math
I_{AB}\le P_B(u)+\min(P_B(u),P_A(v)).
~~~
The symmetric inequality exchanges the blocks. In particular, writing $q$ for the largest integer with $q(q+1)/2\le ab$, the rank lower bound gives
~~~math
P_B(u)+\min(P_B(u),P_A(v))
\ge \frac{(q-a)_+((q-a)_++1)}2.
~~~

## Proof

The argument in the earlier note bounds the longitudinal projection difference of any base with an apex by $2r_BR/D$. Thus the first apex per base costs at most $P_B(u)$ in total.

If $y,z\in B$ have two apices $x,x'\in A$, their difference $x-x'$ points along the perpendicular bisector of $y,z$. Consequently
~~~math
\frac{|(x-x')\cdot v|}{|x-x'|}
=\frac{|(y-z)\cdot u|}{|y-z|}\le R/D.
~~~
In particular $`\{x,x'\}`$ is counted by $P_A(v)$.

Distinct bases have different perpendicular bisectors. Indeed, if two pairs share a bisector they are both swapped by reflection in the same line. They cannot share an endpoint unless they are the same pair. Write the two distinct pairs in coordinates as $(t,\pm p)$ and $(s,\pm q)$ with the bisector horizontal. If $t=s$, all four points lie on a line. If $t\ne s$, there is a real $h$ solving $(h-t)^2+p^2=(h-s)^2+q^2$, so the four lie on a circle centered at $(h,0)$. Both are excluded. Therefore each doubly supported base uses a different apex pair. No base has a third apex by no-three-collinear, proving the count.

## Consequences for limit measures

Assume $a/n\to\alpha>0$, $b/n\to\beta>0$ and $R/D\to0$. Normalize each cluster by its own radius, use axes $u,v$ in each configuration, and take simultaneous subsequential weak limits of the resulting coordinate measures. For a limiting one-dimensional measure $\mu$ define its collision mass by $`C(\mu)=\sum_t \mu(\{t\})^2`$. Use subscripts for the block and direction. Then
~~~math
\beta^2 C_{B,u}+\min(\beta^2 C_{B,u},\alpha^2 C_{A,v})
\ge (\sqrt{2\alpha\beta}-\alpha)^2.
~~~
To justify passing to the limit, twice the close-pair count divided by the squared block size is bounded by the empirical product measure of the shrinking diagonal strip. For any fixed positive width, that strip is eventually contained in the closed strip of that width. Use the product weak convergence bound for the fixed closed strip, then shrink its width to zero. The same reasoning bounds the symmetric expression below by $(\sqrt{2\alpha\beta}-\beta)_+^2$.

For balanced blocks put $K=(\sqrt{2}-1)^2$. Both inequalities have the form $C_{B,u}+\min(C_{B,u},C_{A,v})\ge K$. If the transverse projection of $A$ has no atoms, then the longitudinal projection of $B$ has collision mass at least $K$, so has an atom of mass at least $K>0.1715$. This doubles the prior lower bound in that setting. More generally, a longitudinal collision mass near the earlier threshold forces a transverse collision mass in the opposite block.

This does not show that either collision mass is impossible. In particular, counting by bisectors alone does not exclude the possibility that a positive fraction of bases have **exactly one** apex. A point-line incidence bound localized to narrow strips still has a term proportional to the number of supporting lines, which can be quadratic even if there are no doubly supported bases. To get an actual contradiction in that regime requires a separate argument about which bisectors can hit even one point.

The finite tradeoff was checked on 199 general-position integer examples and a separate exact four-point test with a doubly supported base.

Background: [Erdős #217](https://www.erdosproblems.com/217); [Pach and Tardos](https://www.renyi.hu/~pach/publications/isosceles.pdf).
