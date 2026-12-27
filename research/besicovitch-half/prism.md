# Six points with two short triangles

This is a geometric exclusion for a possible pattern in the [one-stable problem](https://arxiv.org/pdf/2404.17536v2#page=8). It uses only the plane and the distance hypotheses.

**Claim.** Let $`p_i,q_i`$, for $`1\le i\le3`$, be six points such that all the distances inside either triple, and all three distances $`|p_i-q_i|`$, are at most one. Suppose $`|p_i-q_j|>1`$ for all $`i\ne j`$. Then for some $`i\ne j`$,

```math
\max(|p_i-q_j|,|p_j-q_i|)<\sqrt{13/8}.
```

Assume otherwise and put $`B=5/16`$. Write $`X_i=(p_i+q_i)/2`$ and $`a_i=p_i-q_i`$. For each pair define

```math
D=X_i-X_j,\quad b=(a_i+a_j)/2,\quad w=(a_i-a_j)/2,\qquad
z=|D|^2,\quad u=|b|^2,\quad v=|w|^2 .
```

The two cross distances are $`|D\pm b|`$ and the two distances within triples are $`|D\pm w|`$. Hence

```math
\begin{aligned}
z+u&>1+B,\qquad z+v\le1,\qquad u+v\le1,\\
2|D\cdot b|&<z+u-1,\qquad 2|D\cdot w|\le1-z-v .
\end{aligned}
```

In particular $`a_i\cdot a_j=u-v>B`$, so the vectors $`a_i`$ are all nonzero.

We show that the projection of $`D`$ onto the line perpendicular to $`a_i`$ has length greater than $`1/2`$. Write $`E=|D\cdot a_i|/|a_i|`$. The two dot product bounds give

```math
E<\frac{u-v}{2|a_i|}\le\frac12.
```

This suffices if $`z\ge 1/2`$. For $`B<z<1/2`$ we have $`u>1+B-z>13/16`$ and $`|a_i|^2\ge2(u+v)-1`$, since $`|a_j|\le1`$. Consequently

```math
E\le\frac{z+u-1+2\sqrt{zv}}{2\sqrt{2(u+v)-1}}
\le\frac{z-v+2\sqrt{zv}}{2}
\le B/2+\sqrt{z(z-B)} .
```

The middle inequality substitutes $`u=1-v`$. The expression is increasing in $`u`$ because the derivative has the sign of $`u+2v-z-2\sqrt{zv}\ge u-3z/2>0`$. The last inequality uses $`v<z-B<z`$.

To see that this last bound is less than $`t=\sqrt{z-1/4}`$, note that $`1/4<t<1/2`$. Since $`t>B/2`$, after squaring the desired comparison reduces to

```math
(1/2-t)^2\big((1/2+t)^2-B\big)<B^2/4 .
```

For $`t\le8/25`$ bound the two factors above by $`1/16`$ and $`(41/50)^2-B`$. For $`t\ge8/25`$ use $`(9/50)^2`$ and $`1-B`$. Both products are strictly below $`B^2/4`$. Thus $`z-E^2>1/4`$ in all cases.

It remains to see that we can order the three midpoints consistently. The three vectors $`a_i`$ lie in a cone of angle less than $`90^\circ`$ since their pairwise dot products are positive. Let $`h`$ be a unit vector bisecting this cone. For the planar determinant $`[\,\cdot\,,\,\cdot\,]`$ we have

```math
[D,b]^2=zu-(D\cdot b)^2\ge zu-z^2/4>zv\ge [D,w]^2.
```

Here $`u-v>B>z/4`$. Hence $`[D,a_i]`$ and $`[D,a_j]`$ have the same sign as $`[D,b]`$. Also $`|D\cdot b|<\sqrt{zu}/2`$ since $`z+u-1\le\min(z,u)`$. The angle of $`D`$ with $`b`$ lies between $`60^\circ`$ and $`120^\circ`$. The vector $`b`$ is less than $`45^\circ`$ from $`h`$, so $`[D,h]`$ has that same nonzero sign.

Order the midpoints by $`[X_i,h]`$. If $`X_j`$ is the middle one, the two consecutive differences in this order have projections of the same sign on the normal to $`a_j`$, both longer than $`1/2`$. The two outer midpoints are then more than one apart, whereas $`z\le1`$ for every pair. This proves the claim.

## Consequence for one-stability

Suppose a six-point set is one-stable at $`c/2`$ with $`c\ge\sqrt{13/8}`$, and every point has at least three other points within distance one. Then the configuration contains a four-cycle of sides at most one and diagonals at least $`c`$, or has a proper one-stable subset.

Indeed take the graph $`H`$ of distances greater than one and mark the edges of length at least $`c`$. Its maximum degree is two. If a vertex belongs to no marked edge, removing it preserves all required witness pairs at the other points. Otherwise every vertex lies on some marked edge. Two marked edges in different components give the required four-cycle. In a path on six vertices both end edges are marked, again giving a four-cycle. In a six-cycle a pair of opposite marked edges gives such a four-cycle. If there is no such pair, at most three edges can be marked. All vertices lie on marked edges, so these are exactly three alternate edges.

Label this last cycle in order $`0,1,\ldots,5`$, and group the even vertices $`0,2,4`$ with their respective opposite partners $`3,5,1`$. The triples and matching satisfy the hypotheses above. Each of the three other pairs of indices uses two cross edges of the cycle, exactly one of which is marked. This contradicts the claim.

The four-cycle in this conclusion need not include the distinguished origin. The obstruction does not settle the one-stable conjecture.
