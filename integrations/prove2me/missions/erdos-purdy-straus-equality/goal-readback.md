# Point sets with a small ratio of triangle areas

Let $n$ be any integer with $n\ge 6$, let $S$ be any set of exactly $n$ distinct points in $\mathbb R^2$, and let $r$ be any real number. Put
```math
k=\left\lfloor\frac{n-1}{2}\right\rfloor.
```

For $p,q,s\in S$, define the unsigned triangle area by
```math
A(p,q,s)=\frac12\left|(q_1-p_1)(s_2-p_2)-(q_2-p_2)(s_1-p_1)\right|.
```
Let $B$ be the set of all strictly positive values of $A$ as $p,q,s$ range independently over $S$. Repetitions and collinear triples give zero and contribute nothing. If $B$ is nonempty, write $t=\min B$ and $T=\max B$. These are attained positive areas and may coincide. If $B$ is empty, the area ratio is undefined.

**The following two conditions are equivalent.**

1. The set $B$ is nonempty, $r=T/t$, and $r\le k$.
2. We have $r=k$, and there exist real numbers $a,b,c,d,u,v$ with $ad-bc\ne 0$ such that the affine map
   $`\displaystyle F(x,y)=(ax+by+u,\;cx+dy+v)`$
   sends $S$ onto one of the three sets described below.

**Two parallel rows.** For some finite set $X\subset\mathbb R$ of exactly $n-k-1$ elements,
```math
F(S)=\{(i,0): i=0,1,\ldots,k\}\;\cup\;\{(x,1): x\in X\}.
```
For every $x,y\in X$ with $x<y$, the difference satisfies $1\le y-x\le k$. Both bounds apply to every pair, including the two extremes. The upper row has no prescribed horizontal offset relative to the lower row.

**Seven points.** When $n=7$, a further possibility is
```math
F(S)=\{(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)\}.
```

**Nine points.** When $n=9$, a further possibility is
```math
F(S)=\{0,1,2\}\times\{0,1,2\}.
```
