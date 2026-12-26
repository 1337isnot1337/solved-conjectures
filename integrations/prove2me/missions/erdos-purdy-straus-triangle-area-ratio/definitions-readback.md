For any three points $`p=(p_1,p_2)`$, $`q=(q_1,q_2)`$, and $`r=(r_1,r_2)`$ in the real plane $`\mathbb R^2`$, define their unsigned triangle area by
```math
 A(p,q,r)=\frac{\left|(q_1-p_1)(r_2-p_2)-(q_2-p_2)(r_1-p_1)\right|}{2}.
```

For every finite set $`S\subseteq\mathbb R^2`$, let
```math
 P(S)=\{a\in\mathbb R\mid a>0\ \text{and there exist }p,q,r\in S
                        \text{ with } A(p,q,r)=a\}.
```
The points are chosen independently. Repeated points and collinear triples give zero area, which is excluded. Equal positive areas count as one value.

For every such $`S`$ and every real $`x`$, say that $`S`$ has area ratio $`x`$ if and only if there exist real numbers $`t,T`$ such that
```math
 t,T\in P(S),\qquad
 t\le a\le T\ \text{for every }a\in P(S),\qquad
 x=\frac{T}{t}.
```
Thus the numerator is the greatest positive area and the denominator is the least positive area. If $`S`$ contains no noncollinear triple, including when it has fewer than three points, then $`P(S)`$ is empty and no real $`x`$ satisfies the relation. Otherwise $`P(S)`$ is finite and nonempty, so the ratio exists uniquely and is at least $`1`$. It equals $`1`$ exactly when there is just one distinct positive area.
