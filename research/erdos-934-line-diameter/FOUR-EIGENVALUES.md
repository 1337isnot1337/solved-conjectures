# Four eigenvalues at line diameter three

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7648655771) · [Distance-regular classification](REGULAR-THREE.md) · [Source screen](SOURCES.md)

**Theorem.** Suppose $`G`$ is a finite connected simple $`d`$-regular graph with $`d\ge3`$, at most four distinct adjacency eigenvalues and line graph diameter at most three. If

```math
|E(G)|\ge\frac{337}{300}d^3 ,
```

then $`G`$ is the truncated Witt graph. Thus the unique maximum of $`|E(G)|/d^3`$ in this class is $`253/225`$. In particular for $`d\ge16`$ the edge count plus one is at most $`(253/225)d^3`$, as asked in [Kumar, Mohar and Pragada, Problem 1.12](https://arxiv.org/pdf/2607.02698v1#page=4), since the difference of the two coefficients is $`1/900`$.

The new step below is a proof that every such large graph must be distance-regular. The [classification](REGULAR-THREE.md) then applies. A connected regular graph with four distinct eigenvalues need not be distance-regular. For example the triangular prism has eigenvalues $`3,1,0,-2`$ by adding the eigenvalues of the factors in $`K_3\square K_2`$. Its two kinds of edges have different numbers of common neighbors.

## A walk identity and a supply of independent sets

Write $`U=337/150`$, so the order $`n`$ is at least $`Ud^2`$. Diameter at most two would give $`n\le d^2+1`$. The diameter is at most three since the powers of the adjacency matrix $`A`$ up to the diameter are linearly independent, by evaluating at vertex pairs at decreasing distances. Thus we have diameter three and exactly four eigenvalues. Write

```math
P(X)=(X+\tau)(X-r)(X-s)=X^3+\alpha X^2+\beta X+\gamma ,
```

where $`-\tau`$ is the least eigenvalue and $`r,s`$ the remaining nonprincipal ones. By regularity, connectivity and the spectral theorem,

```math
P(A)=kJ,\qquad k=P(d)/n,
```

where $`J`$ is all ones. In particular every distance-three pair has $`k`$ three-step walks. For a pair $`v,w`$ write $`\mu(v,w)`$ for its number of common neighbors.

Fix a vertex $`v`$ and let $`F`$ be its distance-three layer. For a uniformly random neighbor $`u`$ of $`v`$ the set $`S`$ of vertices in $`F`$ at distance three from $`u`$ is independent. Otherwise an edge of $`S`$ and $`vu`$ have no endpoints within distance two. For every $`w\in F`$ we have

```math
p_w=\Pr(w\in S)\ge1-k/d,\qquad \deg_F(w)\ge d-k .
```

Indeed every neighbor of $`v`$ at distance two from $`w`$ starts a three-step walk and the same argument works at the other end. In particular $`k\ge d/2`$, since otherwise $`F`$ has an edge whose endpoints both belong to $`S`$ with positive probability.

If $`k\lt d`$, center each indicator of membership in $`S`$ by its own mean $`p_w`$ and take zero outside $`F`$. Along an edge of $`F`$ the expected product is $`-p_w p_z`$. Applying the least eigenvalue bound to the random vector and summing over ordered edges gives

```math
\tau\frac{k}{d}\sum_{w\in F}p_w
\ \ge\ \tau\sum_{w\in F}p_w(1-p_w)
\ \ge\ \sum_{w\in F}\sum_{z\sim w,\ z\in F}p_w p_z
\ \ge\ (d-k)(1-k/d)\sum_{w\in F}p_w .
```

Consequently $`\tau\ge(d-k)^2/k`$. This argument needs no uniformity of the degrees in $`F`$.

## What a repeated two-step path would cost

Put $`\ell=\min_{v\sim w}\mu(v,w)`$ and $`\sigma=(A^3)_{vv}`$, constant by the walk identity. Comparing its diagonal and its row sum gives

```math
\gamma=k-\alpha d-\sigma,\qquad
nk=d^3+\alpha d(d-1)+\beta d+k-\sigma .
\tag{1}
```

Every adjacent pair has at least $`2d-1`$ three-step walks by backtracking. Hence $`\beta\le k-2d+1-\alpha\ell`$. Substituting this in (1) gives

```math
(n-d-1)k\le d(d-1)^2+\alpha d(d-1-\ell).
```

If $`\alpha\le k/d`$ then $`(n-2d)k\le d(d-1)^2`$, contrary to $`n\ge Ud^2`$ and $`k\ge d/2`$. Thus $`\alpha\gt k/d`$.

Suppose some distinct nonadjacent vertices have at least two common neighbors. Their three-step walk count is $`k-\alpha\mu`$, so $`\alpha\le k/2`$. Using this and $`\beta\le k-2d+1`$ in (1), we get

```math
\frac12\le x:=\frac{k}{d}
\le \frac{(d-1)^2}{(U-1/2)d^2-d/2-1}
\lt \frac{75}{131}\lt\frac{29}{50}.
```

Define the quantities

```math
z=\frac{(1-x)^2}{x},\qquad D=\frac{k}{2}-\alpha,\qquad
R=z(z-x/2),\qquad f=1+x/2-Ux-R .
```

Here $`x/2\lt z\le1/2`$, $`D\ge0`$ and $`0\lt R\le1/8`$. We have $`d\ge\tau\ge dz\gt\alpha`$. Since $`\tau rs=\gamma`$ and $`r+s=\tau-\alpha`$, we obtain

```math
-\beta=\tau(\tau-\alpha)+\frac{\alpha d+\sigma-k}{\tau}
\ge d^2 R+zdD+\alpha-x .
\tag{2}
```

Substituting in (1) and using $`n\ge Ud^2`$ yields

```math
df\ge(1+z-2/d)D+x(1-2/d).
\tag{3}
```

We need the scalar inequality $`5f\lt R`$. In fact

```math
x^2(R-5f)=3x^4-\frac{139}{15}x^3+28x^2-24x+6=:Q(x).
```

Its second derivative $`36x^2-(278/5)x+56`$ exceeds 30 everywhere by the discriminant test. At $`x_0=27/50`$, $`Q(x_0)=4533/6250000`$ and $`Q'(x_0)=1443/62500`$. The quadratic lower bound $`Q(x_0)+Q'(x_0)(x-x_0)+15(x-x_0)^2`$ is strictly positive.

Thus (3) gives $`d/40\gt x(1-2/d)`$, impossible for $`3\le d\le13`$. Also no distinct nonadjacent pair can have three or more common neighbors, for then $`\alpha\le k/3`$, giving $`D\ge d/12`$. Even $`(1+z-2/d)D\ge d/36`$ would contradict $`df\lt d/40`$.

Now take a nonadjacent pair with exactly two common neighbors. Its three-step walks include at least $`4\ell-2`$ from inserting a triangle in either step of either two-step path. More explicitly, for each common neighbor we can prescribe it as the first or the second internal vertex in at least $`\ell`$ ways per position. At most two walks have both internal vertices among the two common neighbors. Hence $`2D=k-2\alpha\ge4\ell-2`$ and $`D\ge\ell`$, using integrality of $`\ell`$ and $`D\ge0`$.

For an edge $`vw`$ attaining $`\ell`$ we instead have

```math
(A^3)_{vw}=\sum_{y\sim v}\mu(y,w)
\le d+\ell(d-1)+2(d-1-\ell).
```

The first term is for $`y=w`$. This gives $`-\beta\le (3-x)d-2+(d-3+\alpha)D`$. Comparing with (2) and dropping $`-D(2+D)/d`$ on the right gives

```math
dR\le3-3x/2-(2-x)/d+(1+x/2-z)D .
```

But $`3-3x/2-(2-x)/d\le5x(1-2/d)`$ for $`d\ge14`$ and $`x\ge1/2`$, by checking the affine inequality at $`x=1/2`$. Also $`1+x/2-z\le5(1+z-2/d)`$. We conclude $`dR\le5df`$ by (3), the desired contradiction.

## Recognition

Every pair at distance two now has exactly one common neighbor. Each neighborhood is a disjoint union of cliques, since an induced two-edge path in a neighborhood would contradict this property. For any adjacent pair with $`j`$ common neighbors, those neighbors form a clique and each edge in the resulting clique lies in no larger clique. More explicitly, any vertex adjacent to two members of a maximal clique must be in it, since otherwise it and a nonneighbor in the clique would have two common neighbors. Consequently

```math
2d-1+j(j-1)=(A^3)_{vw}=k-\alpha j-\beta
\qquad (v\sim w).
```

Indeed in the sum above each common neighbor contributes $`j`$, and each neighbor other than $`w`$ and the common neighbors contributes one. Since $`\alpha\gt0`$ this determines $`j`$ uniquely among nonnegative integers.

The distance-two matrix is therefore $`A^2-dI-jA`$. Subtracting it, $`I`$ and $`A`$ from $`J=P(A)/k`$ gives the distance-three matrix. The four distance matrices form a basis of the four-dimensional polynomial algebra of $`A`$. Multiplying each by $`A`$ gives counts constant on every distance class, which is distance-regularity. By the [distance-regular theorem](REGULAR-THREE.md) only the truncated Witt graph reaches the stated ratio.

**Scope.** This is a partial result for [Erdős #934](https://www.erdosproblems.com/934), by OpenAI Codex for Cinna Davis's collection. The reduction above is a written proof. The classification it invokes has a [finite computational step](check_regular_three.py). No independent review or Lean verification. The [bounded prior-work screen](SOURCES.md) was extended with searches for four eigenvalues, diameter-three regular graphs and spectral bounds on powers of line graphs. No matching resolution was found. Graphs with more eigenvalues or without regularity are not covered.
