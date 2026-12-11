# A sharp inequality for a cut with one independent side

For a finite graph, integrate with mass $`1/n`$ per vertex. All degrees, including degrees within a set, are divided by $`n`$. Let $`A`$ be independent, with mass $`a\gt 0`$ and mean degree $`D\ge 1/2`$. Its complement $`B`$ has mass $`k=1-a`$. For $`v\in B`$ put

```math
m(v)=a-d_A(v),\qquad q(v)=d_B(v),\qquad
M=\int_B m=a(k-D).
```

Thus $`d(v)=a+q(v)-m(v)`$. Suppose

```math
d(v)+d(w)\le 2t \quad(vw\in E(G[B])),\qquad
t=(y-D)/2,
```

where $`y`$ is defined in the [optimization](optimization.md). We prove $`2e(G)/n^2\le 1/2`$.

## The cost of high degrees

Set $`c=t-a`$. First suppose $`c\gt0`$. Use $`z(v)=d(v)-t`$ and $`s=\max(0,\max_B z)`$. We claim

```math
\int_B z\le \frac{s}{c+s}M-2s^2. \tag{1}
```

If $`s=0`$ this is immediate. Each vertex of positive excess $`z`$ has internal degree $`q=c+z+m\ge c+z`$. Give weight $`z/(c+z)`$ to each of its outgoing incidences in $`B`$, integrating over both endpoints. Its total outgoing weight per unit vertex mass is at least $`z`$.

Each recipient has deficit $`u=-z(v)\gt0`$ at least the excess of every sender reaching it. Put $`r=\min(u,s)`$. Since $`x/(c+x)`$ is increasing, the incoming weight per unit mass is at most

```math
(c-u+m(v))\frac{r}{c+r}.
```

To estimate total excess minus total deficit, subtract $`u`$ from this bound. The result is

```math
\frac{r}{c+r}m(v)-\frac{2r^2}{c+r}
   -(u-r)\left(1+\frac{r}{c+r}\right).
```

We can charge the first term against $`sM/(c+s)`$ after integration. All remaining terms are nonpositive. One vertex attaining $`s`$ has neighbors of mass at least $`c+s`$ in $`B`$, each with $`r=s`$. On these recipients alone the second term costs at least $`2s^2`$. This proves (1).

For $`c\le 0`$ use $`a`$ as threshold instead, since the endpoint sum is at most $`2a`$. Each vertex with $`d(v)\gt a`$ has internal degree at least $`d(v)-a`$, and all its internal neighbors have degree below $`a`$. Integrating over edges from these vertices shows

```math
\int_{d\gt a,\ v\in B}(d-a)
\le \int_{d\lt a,\ v\in B} q \le M.
```

Consequently $`\int_B d\le ak+M`$ and $`aD+\int_B d\le 2ak\le 1/2`$.

## Counting the edges

For $`c\gt0`$ set $`L=1+s/c`$. The total normalized degree satisfies

```math
\begin{aligned}
\frac{2e(G)}{n^2}
 &=aD+k(a+c)+\int_B z
 \\ &\le 2a(1-a)+(1-a)c-\frac{M}{L}-2(L-1)^2 c^2,
 \\ M&=a(1+a+2c-y).
\end{aligned}
```

[The scalar inequality](optimization.md) bounds this by $`1/2`$. This proves the contrapositive of the [claimed cut inequality](README.md).

All steps also hold with an atomless probability space and a symmetric measurable edge weight in $`[0,1]`$, interpreting the endpoint condition almost everywhere on positive-weight pairs. For the last deduction in (1), take vertices of excess tending to the essential supremum $`s`$ for which the incident condition holds almost everywhere. At excess $`x`$ their neighbors cost at least $`2x^2`$ by monotonicity of $`2r^2/(c+r)`$ and neighborhood mass at least $`c+x`$. Let $`x`$ increase to $`s`$.
