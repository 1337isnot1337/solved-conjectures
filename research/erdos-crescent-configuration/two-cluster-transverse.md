# Two separated crescent clusters must concentrate transversely

**Erdős #217, issue #1188. Partial obstruction.** Two isolated distance bands are not contradictory by the earlier histogram and per-block isosceles budgets alone. In actual planar geometry they force a thin strip of many points inside the larger block.

Let $A$ and $B$ have sizes $a\le b$ and partition a crescent. Suppose no cross distance occurs within either block. Write $q$ for the largest integer with $q(q+1)/2\le ab$. Let the two blocks lie in disks of radii $r_A,r_B$ about centers a distance $D>0$ apart, put $R=r_A+r_B$, and let $u$ be the direction from the first center to the second. Then $B$ has a strip perpendicular to $u$ of width $4r_B R/D$ containing at least

~~~math
1+\frac{(q-a)_+((q-a)_++1)}{2b}
~~~
of its points. Likewise $A$ has a strip of width $4r_A R/D$ containing at least $`1+(q-b)_+((q-b)_++1)/(2a)`$ of its points. Width here is the span in the $u$ direction; each strip's long direction is perpendicular to the line of centers. The no-overlap hypothesis follows, for example, if $D>R+2\max(r_A,r_B)$.

## Rank budget with a geometric localization

Let $S$ be the set of multiplicities of cross distances. It consists of distinct positive integers with sum $ab$. For a rank $j\in S$ the degree sum on the $A$ side is $j$. The number of isosceles apex triples there is at least $(j-a)_+$, since every positive degree $d$ contributes $\binom{d}{2}\ge d-1$. Summing across $S$ gives at least

~~~math
\sum_{j\in S}(j-a)_+\ge \sum_{j=1}^q(j-a)_+
=\frac{(q-a)_+((q-a)_++1)}2.
~~~
To see the inequality, write each cost as $j$ times $(j-a)_+/j$, a nondecreasing function of rank. The total rank mass selected above $q$ is at least the mass missing below or at $q$, because the total selected mass is $ab\ge q(q+1)/2$. The cost of that mass above $q$ therefore covers the missing cost. The same argument applies with $a$ replaced by $b$ when the apex is in $B$.

For a base $y,z\in B$ with an apex $x\in A$, the chord $y-z$ is perpendicular to $x-(y+z)/2$. But $x-(y+z)/2=-Du+v$ with $|v|\le R$. It follows that

~~~math
|(y-z)\cdot u|\le (R/D)|y-z|\le 2r_B R/D.
~~~
The base has at most two apices since its perpendicular bisector is a line. Thus the number of unordered close-projection pairs in $B$ is at least half the apex count derived above. Average the number of close-projection neighbors over points of $B$; some point has degree at least twice the pair count divided by $b$. The strip centered at that point's projection, with half-width $2r_B R/D$, proves the claim.

As a consequence, suppose sizes tend to infinity with $a/n\to\alpha>0$, $b/n\to\beta=1-\alpha$, and $R/D\to0$. Normalize the longitudinal coordinates in $B$ by subtracting its center's projection and dividing by $r_B$ (which is positive once $b>1$). Some strip of normalized width tending to zero contains a fraction of $B$ with lower limit at least

~~~math
\frac{(\sqrt{2\alpha\beta}-\alpha)^2}{2\beta^2}.
~~~
Therefore every subsequential weak limit of the projected probability measures has an atom of at least that mass. More explicitly, along any such subsequence, pass to a further subsequence on which the strip centers converge in the normalized compact interval. Every closed interval about the limiting center contains the narrow strips eventually, so has at least the claimed limiting mass. Then shrink the interval to the center. For balanced blocks the fraction is $(\sqrt{2}-1)^2/2>0.085$, in **each** block. An atomless longitudinal shape in either block rules out this balanced two-cluster degeneration.

## Why the earlier counting relaxation alone does not exclude two blocks

Take the abstract sizes $a=b=m$, so $n=2m$. Assign all odd ranks to cross distances and split each even rank equally between the two internal blocks. The odd ranks sum to $m^2$ as required, and each block receives $m(m-1)/2$ internal edges. The degree caps are all satisfied. For a cross rank $j$ each side has degree sum $j$. For an internal rank $j$ the split also yields degree sum $j$ in each block. Thus the per-block lower bound on the number of isosceles bases is the sum of $H(j,m)=\max(0,j-m,2j-3m)$ over all ranks, exactly $m(m-1)/2$, below the available budget $m(m-1)$ in each block. This satisfies the scalar rank, degree and base budgets from the previous certificate, but does not realize any edge-coloring or geometry. The new obstruction uses the direction of the required bases, not just their total number.

The rank inequality was checked on all 15,110 eligible rank subsets for sizes 2 through 17. The odd/even rank construction was checked for the first 400 balanced sizes. These tests are independent of the proofs.

## Scope

The result does not prohibit projection atoms or force two-block clustering in a general crescent. Even a very thin transverse strip can still contain points with many short interpoint distances, so the earlier near-line bound cannot be invoked without a separate minimum-distance or scale argument.

References: [Erdős #217](https://www.erdosproblems.com/217); [Pach and Tardos, isosceles triangles](https://www.renyi.hu/~pach/publications/isosceles.pdf).
