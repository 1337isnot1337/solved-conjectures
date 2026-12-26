# The ratio of triangle areas

For three points $p,q,r$ in the real plane, write $p=(p_1,p_2)$ and likewise for $q$ and $r$. Their triangle has area
```math
A(p,q,r)=\frac12\left|(q_1-p_1)(r_2-p_2)-(q_2-p_2)(r_1-p_1)\right|.
```
This is the ordinary unsigned area. Permuting the points leaves it unchanged.

Let $S$ be any finite set of points in the plane. Choose $p,q,r$ independently from $S$ and collect all strictly positive values of $A(p,q,r)$ in a set $B$. Repeated points are allowed in a triple, but they give area zero, as do three collinear points. Each positive area occurs just once in $B$, however many triangles realize it.

A real number $x$ is an area ratio of $S$ exactly when $B$ has a least element $t$ and a greatest element $T$ and $x=T/t$. Both extrema must be attained. If $S$ contains no three noncollinear points, including when $S$ has fewer than three points, $B$ is empty and no real number qualifies. Otherwise $B$ is finite and nonempty, so the ratio exists, is unique and is at least one. It equals one exactly when there is just one distinct positive area.
