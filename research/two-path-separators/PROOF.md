# Two shortest paths do not give balanced separators in planar graphs

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3303)

Graphs are finite and simple, and a shortest path is a path with the least number of edges between its ends. A path may consist of one vertex.

**Theorem 1.** There are constants $`c>0`$ and $`n_0`$ such that for every $`n\ge n_0`$ there is a planar graph $`G`$ on $`n`$ vertices with the following property. Let $`P`$ be any shortest path of $`G`$, and let $`Q`$ be any path that is a shortest path of $`G`$ or a shortest path of $`G-V(P)`$. Then some component of $`G-V(P)-V(Q)`$ has more than $`(\tfrac12+c)n`$ vertices.

With the first option for $`Q`$, the theorem says that the union of two shortest paths need not be a balanced separator. This answers Problem 31 of the [2026 Barbados Graph Theory Workshop list](https://web.math.princeton.edu/~pds/barbados26/problems2.pdf), posed by Julien Codsi, in the negative.

The second option concerns the sequential separators of Abraham and Gavoille, in which the second path is shortest after the first has been removed. A graph with weights on vertices and edges is *2-path separable* in the sense of [Diot and Gavoille](https://dept-info.labri.fr/~gavoille/article/DG10.pdf) if every induced subgraph has a set of at most two such paths, of either kind, whose removal leaves components of at most half the weight. They asked in 2010 for a proof or disproof that planar graphs are 2-path separable, and Conjecture 1 of [Diot's thesis](https://theses.fr/api/v1/document/2011BOR14425) (2011) states that they are. Theorem 1 refutes this, even for unit weights. Three paths always suffice (Thorup; Diot and Gavoille, Proposition 1).

**Corollary 2.** Let $`\mathrm{PS}_2`$ be the class of graphs that are 2-path separable for all weights. There is an integer $`p`$ such that the $`p\times p`$ grid is not in $`\mathrm{PS}_2`$, and the graphs in $`\mathrm{PS}_2`$ have bounded treewidth.

*Proof.* Let $`G`$ be a graph from Theorem 1. If one shortest path of $`G`$ were enough, adding any second path would also do, so $`G\notin\mathrm{PS}_2`$. As a planar graph, $`G`$ is a minor of some $`p\times p`$ grid. The class $`\mathrm{PS}_2`$ is closed under minors by Theorem 2 of Diot and Gavoille, so it does not contain this grid. By the grid theorem of Robertson and Seymour, graphs of large treewidth have this grid as a minor. $`\square`$

In particular, the number asked for in Question 1 of Diot's thesis, the largest $`p`$ for which all $`p\times n`$ grids are in $`\mathrm{PS}_2`$, is finite.

**Idea.** On the round sphere two opposite half circles from $`r`$ to $`-r`$ are shortest and halve the area, and essentially nothing else made of two shortest paths does. Change the metric slightly by an odd function $`f`$. Then the first-order length of the half circle in direction $`-u`$ is minus that of the half circle in direction $`u`$. If one is the shortest of all half circles from $`r`$, the opposite one is the longest. Both can be shortest only if all are equal to first order, and a suitable $`f`$ excludes that. Fine triangulations carry the statement over to graphs.

## 1. The perturbed sphere

Let $`S^2\subset\mathbb R^3`$ be the unit sphere, $`\mathrm{dist}`$ its angular distance and $`L_0`$ the length of curves. All curves are rectifiable. An *arc* is a great-circle arc of length at most $`\pi`$, possibly a point; these are exactly the shortest curves of the round sphere. For $`r\in S^2`$ and a unit vector $`u\perp r`$ let $`C_u`$ be the half circle $`t\mapsto \cos t\,r+\sin t\,u`$, $`0\le t\le\pi`$. For a continuous function $`f`$ on $`S^2`$ put

```math
\psi_r(u)=\int_0^\pi f(\cos t\,r+\sin t\,u)\,dt .
```

**Lemma 1.** There is an odd polynomial $`f`$ with $`|f|\le1`$ on $`S^2`$ such that for no $`r\in S^2`$ is there a vector $`A`$ with $`\psi_r(u)=\langle A,u\rangle`$ for all unit $`u\perp r`$.

*Proof.* Let $`f=x_1x_2x_3+\eta(x_1^5+x_2^5+x_3^5)`$ with $`\eta>0`$ to be chosen; at the end multiply by a constant. Expand $`f(\cos t\,r+\sin t\,u)`$ by degree in $`u`$ and integrate. For a homogeneous part of odd degree $`d`$, the terms of even degree $`j`$ in $`u`$ carry $`\int_0^\pi\cos^{d-j}t\sin^jt\,dt=0`$. With $`c_d=\int_0^\pi\sin^dt\,dt>0`$ this gives

```math
\psi_r(u)=\eta c_5\sum_iu_i^5+c_3u_1u_2u_3+\eta\,T_r(u)+\ell_r(u),
```

where $`\ell_r`$ is linear and $`T_r`$ is a cubic form whose coefficients are bounded independently of $`r`$. Let $`e_1,e_2`$ be an orthonormal basis of $`r^\perp`$, let $`p=e_1+ie_2\in\mathbb C^3`$ and $`u=\cos\varphi\,e_1+\sin\varphi\,e_2=\tfrac12(e^{-i\varphi}p+e^{i\varphi}\bar p)`$. If $`\psi_r`$ is linear on the unit circle of $`r^\perp`$, then its Fourier coefficients at $`e^{-5i\varphi}`$ and $`e^{-3i\varphi}`$ vanish. They are

```math
\frac{\eta c_5}{32}\sum_ip_i^5\qquad\text{and}\qquad \frac{c_3}{8}p_1p_2p_3+\eta\,R(p),
```

with $`R`$ bounded on the compact set $`K`$ of all such $`p`$. Every $`p\in K`$ is nonzero with $`\sum p_i^2=0`$. Suppose $`\sum p_i^5=0`$. If $`p_3=0`$, then $`p_2=\pm ip_1`$ and $`\sum p_i^5=(1\pm i)p_1^5\neq0`$, a contradiction; the other coordinates are the same. So $`p_1p_2p_3`$ has no zero on the compact set $`\{p\in K:\sum p_i^5=0\}`$, and $`|p_1p_2p_3|\ge\mu>0`$ there. For $`\eta`$ small enough the second coefficient is nonzero on this set. $`\square`$

Fix this $`f`$. It is Lipschitz. Note that $`\psi_r(-u)=-\psi_r(u)`$, because $`\cos t\,r-\sin t\,u=-(\cos(\pi-t)\,r+\sin(\pi-t)\,u)`$. For $`0<\varepsilon<\tfrac12`$ let $`L_\varepsilon(\gamma)=\int_\gamma(1+\varepsilon f)\,ds`$ and let $`d_\varepsilon`$ be the corresponding distance on $`S^2`$. Then $`(1-\varepsilon)L_0\le L_\varepsilon\le(1+\varepsilon)L_0`$.

## 2. The graphs

Below, $`C`$ denotes absolute constants, which may change from line to line.

**Lemma 2.** Let $`0<\varepsilon<\tfrac12`$ and $`0<\delta<1`$. There is a triangulation $`\Gamma`$ of $`S^2`$ whose edges are arcs shorter than $`\delta`$ such that, with edge lengths $`L_\varepsilon(e)`$, all vertices $`x,y`$ satisfy $`d_\varepsilon(x,y)\le d_\Gamma(x,y)\le d_\varepsilon(x,y)+C\delta`$.

*Proof.* The first inequality holds because paths of $`\Gamma`$ are curves. Take a triangulation $`\Gamma_0`$ of $`S^2`$ by arcs shorter than $`\delta/2`$. For any two of its vertices $`y,z`$ choose a curve $`\gamma_{yz}`$ made of finitely many arcs with $`L_\varepsilon(\gamma_{yz})\le d_\varepsilon(y,z)+\delta`$. The union of $`\Gamma_0`$ and these curves is a connected plane graph with finitely many vertices, whose edges are arcs. Inside each closed triangle of $`\Gamma_0`$ central projection turns arcs into line segments, so this graph can be completed to a triangulation $`\Gamma`$ without new vertices. Let $`x`$ be a vertex of $`\Gamma`$. If $`x`$ lies on an edge of $`\Gamma_0`$, then a vertex $`x'`$ of $`\Gamma_0`$ is within $`\delta`$ of $`x`$ in $`\Gamma`$. Otherwise $`x`$ lies on some $`\gamma_{yz}`$ in the interior of a triangle $`\Delta`$ of $`\Gamma_0`$. Follow $`\gamma_{yz}`$ from $`x`$ to its next point on the boundary of $`\Delta`$. This piece has $`L_\varepsilon`$-length at most $`(1+\varepsilon)\delta/2+\delta\le2\delta`$, because $`\gamma_{yz}`$ is within $`\delta`$ of being shortest. So in all cases $`d_\Gamma(x,x')\le3\delta`$ for a vertex $`x'`$ of $`\Gamma_0`$. For two vertices, $`d_\Gamma(x,y)\le6\delta+d_\varepsilon(x',y')+\delta\le d_\varepsilon(x,y)+13\delta`$. $`\square`$

Give each vertex $`v`$ of $`\Gamma`$ a weight $`w(v)`$ by assigning the normalized area of each triangle to one of its corners. The total weight is 1.

For integers $`M`$ and $`N`$ let $`G`$ be obtained from $`\Gamma`$ as follows. Replace each edge $`e`$ by a path with $`\lceil ML_\varepsilon(e)\rceil`$ edges, drawn along $`e`$ so that each new edge has $`L_\varepsilon`$-length at most $`1/M`$ and $`L_0`$-length at most $`2/M`$. Attach to each vertex $`v`$ of $`\Gamma`$ either $`\lfloor Nw(v)\rfloor`$ or $`\lceil Nw(v)\rceil`$ leaves. The *position* of a vertex of $`G`$ is its point on $`S^2`$; a leaf has the position of its neighbor. Every path of $`G`$ gives a curve on $`S^2`$ (leaf edges are constant), and we identify a path with its curve when speaking of $`L_0`$, $`L_\varepsilon`$ and limits. For a path $`R`$ let $`|R|`$ be its number of edges divided by $`M`$, and let $`d_G`$ and $`d_{G-V(P)}`$ be distances divided by $`M`$. For $`M`$ large, depending on $`\varepsilon,\delta,\Gamma`$,

```math
L_\varepsilon(R)\le|R|,\qquad d_\varepsilon(x,y)\le d_G(x,y)\le d_\varepsilon(x,y)+C\delta \tag{1}
```

for all paths $`R`$ and all vertices $`x,y`$, where $`d_\varepsilon`$ is taken between positions. We fix such an $`M`$ with $`M\ge2/\delta`$. Then $`N`$ tends to infinity. The number of vertices other than leaves stays bounded, and every sufficiently large $`n`$ is the number of vertices of some such $`G`$.

**The sequence.** Suppose Theorem 1 is false. Take $`\varepsilon=\varepsilon_j\to0`$ and

```math
\delta=\varepsilon^4,\qquad \varrho=\varepsilon^{5/2},\qquad \omega=\varepsilon^{1/3}.
```

For each $`j`$ fix $`\Gamma`$ and $`M`$ as above. Since the theorem fails for $`c=1/j`$ and every $`n_0`$, we may take $`N`$ as large as we like and obtain a graph $`G=G_j`$ on $`n`$ vertices, a shortest path $`P=P_j`$ of $`G`$, and a path $`Q=Q_j`$ that is a shortest path of $`G`$ or of $`G-V(P)`$, such that every component of $`G-V(P)-V(Q)`$ has at most $`(\frac12+\frac1j)n`$ vertices. We derive a contradiction. Limits are for $`j\to\infty`$. We pass to subsequences freely and usually omit $`j`$. In both cases

```math
|Q[x,y]|\le d_{G-V(P)}(x,y)\qquad\text{for all vertices }x,y\text{ of }Q\text{ not on }P, \tag{2}
```

where $`Q[x,y]`$ is the subpath between $`x`$ and $`y`$.

**Lemma 3.** Let $`B\subset S^2`$ be compact and connected with normalized area $`\beta`$, and suppose that $`P`$ and $`Q`$ stay at distance at least some fixed $`\sigma>0`$ from $`B`$ for all $`j`$. For large $`j`$ the vertices of all triangles of $`\Gamma`$ meeting $`B`$ lie in one component of $`G-V(P)-V(Q)`$, and this component has at least $`(\beta-o(1))n`$ vertices. In particular $`\beta\le\frac12`$.

*Proof.* The closed triangles that meet $`B`$ cover $`B`$. Since $`B`$ is connected, any two of them are linked by a chain in which consecutive triangles intersect, hence share a vertex. So the union of their boundaries is connected. It lies within $`\delta<\sigma`$ of $`B`$ and avoids $`P`$ and $`Q`$. The weights of its vertices of $`\Gamma`$ sum to at least $`\beta`$, and all but at most two of the leaves at these vertices are in the component. $`\square`$

**Lemma 4 (following curves).** Let $`\gamma`$ be a curve with $`L_0(\gamma)\le10`$ between the positions of two vertices $`x,y`$ of $`G`$, and suppose that every point of $`\gamma`$ has distance at least $`4\varrho`$ from every vertex of $`P`$. For large $`j`$, $`d_{G-V(P)}(x,y)\le L_\varepsilon(\gamma)+C\varepsilon^{3/2}`$.

*Proof.* Divide $`\gamma`$ into at most $`20/\varrho+1`$ pieces of $`L_\varepsilon`$-length at most $`\varrho`$. Replace each interior division point by a vertex of $`\Gamma`$ within $`\delta`$ of it. By (1), consecutive points are joined in $`G`$ by a path whose length exceeds the $`L_\varepsilon`$-length of the piece by at most $`C\delta`$. Such a path has $`L_0`$-length at most $`2(\varrho+C\delta)`$, so it stays within $`3\varrho`$ of $`\gamma`$ and avoids $`P`$. The total error is at most $`C\delta/\varrho=C\varepsilon^{3/2}`$. $`\square`$

## 3. The limit of the two paths

**The path $`P`$.** By (1), $`|P|\le(1+\varepsilon)\pi+C\delta`$. Parametrize $`P`$ by scaled length. Since $`(1-\varepsilon)L_0\le L_\varepsilon\le|\cdot|`$, a subsequence converges uniformly to a 1-Lipschitz curve $`A`$, whose parameter interval has length $`\ell=\lim|P|\le\lim d_\varepsilon(a,b)`$, where $`a,b`$ are the ends of $`P`$. The last limit is the round distance between the ends of $`A`$. Hence $`A`$ is an arc of length $`\ell\le\pi`$ traversed at unit speed. Call its ends $`a_\infty,b_\infty`$.

**Distances around $`A`$.** For $`x,y\notin A`$ let $`d_A(x,y)`$ be the infimum of $`L_0`$ over curves from $`x`$ to $`y`$ in $`S^2\setminus A`$. Then

```math
d_A(x,y)\le\min\{\mathrm{dist}(x,a_\infty)+\mathrm{dist}(a_\infty,y),\ \mathrm{dist}(x,b_\infty)+\mathrm{dist}(b_\infty,y)\}. \tag{3}
```

Indeed, let $`E`$ be a shortest arc from $`x`$ to $`a_\infty`$. Either $`E\cap A=\{a_\infty\}`$, or $`E`$ and $`A`$ lie on one great circle and $`E\supset A`$. (If they share a point $`c\ne\pm a_\infty`$, both contain the unique shortest arc from $`a_\infty`$ to $`c`$. If they share $`-a_\infty`$, then $`x=-a_\infty\in A`$, which is excluded.) In the second case shift $`E`$ slightly to one side. In both cases we reach points arbitrarily close to $`a_\infty`$ in $`S^2\setminus A`$ at a cost arbitrarily close to $`\mathrm{dist}(x,a_\infty)`$, and small circles around $`a_\infty`$ allow us to go round the tip.

If vertices $`x_j,y_j`$ of $`Q`$ converge to $`x,y\notin A`$, then

```math
\limsup|Q[x_j,y_j]|\le d_A(x,y)\le2\pi, \tag{4}
```

by (2) and Lemma 4, applied to a curve in $`S^2\setminus A`$ with fixed positive distance from $`A`$.

**The path $`Q`$.** For $`\kappa>0`$ let $`x^\kappa`$ and $`y^\kappa`$ be the first and the last vertex of $`Q`$ at distance at least $`\kappa`$ from $`A`$, if there are any. By (4) the scaled length of $`Q[x^\kappa,y^\kappa]`$ is bounded by $`2\pi+o(1)`$. Pass to a subsequence such that for each $`\kappa=1,\frac12,\frac13,\dots`$ these paths, parametrized by scaled length, converge uniformly, and so do their relative offsets. The limits extend each other as $`\kappa`$ decreases, and together they give a 1-Lipschitz map $`R:[0,\lambda]\to S^2`$ with $`\lambda\le2\pi`$ and these properties.

* For $`s<t`$ with $`R(s),R(t)\notin A`$ we have $`t-s\le d_A(R(s),R(t))`$.
* For every $`\kappa>0`$ and all large $`j`$, every vertex of $`Q`$ is within $`2\kappa`$ of $`A`$ or within $`\kappa`$ of the image of $`R`$.

If no vertices $`x^\kappa`$ exist for any $`\kappa`$ and infinitely many $`j`$, let $`R`$ be empty.

The first property implies that $`R`$ takes each value outside $`A`$ only once. It also shows that on each component of $`\{t:R(t)\notin A\}`$ the curve $`R`$ is locally shortest with unit speed, so it runs along a great circle.

**Lemma 5.** After reversing $`P`$ and $`Q`$ if necessary, there are $`r\in S^2`$ and a unit vector $`u\perp r`$ such that $`A=C_u`$, traversed from $`r`$ to $`-r`$, and such that $`R`$ restricted to some interval $`[s_1,s_2]`$ of length $`\pi`$ is $`C_{-u}`$, traversed from $`r`$ to $`-r`$, while $`R(t)\in A`$ for all $`t\notin(s_1,s_2)`$.

*Proof.* Call a component $`(s_1,s_2)`$ of $`\{t:R(t)\notin A\}`$ an *excursion* if $`R(s_1),R(s_2)\in A`$.

Suppose there is no excursion. Then $`\{t:R(t)\notin A\}`$ has at most two components, each containing an end of $`[0,\lambda]`$. So $`A\cup R([0,\lambda])`$ is the union of $`A`$ and at most two simple curves $`E_1,E_2`$, each meeting $`A`$ in at most one point, with $`E_1\cap E_2\subset A`$. A point or simple curve does not separate $`S^2`$, and by Janiszewski's theorem the union of two compact sets that do not separate $`S^2`$ does not separate it if their intersection is connected or empty. So $`S^2\setminus(A\cup E_1\cup E_2)`$ is connected. It is open and has full area, so it contains a compact connected set of normalized area more than $`\frac34`$. For large $`j`$ this contradicts Lemma 3.

So there is an excursion $`(s_1,s_2)`$. Let $`x=R(s_1)`$, $`y=R(s_2)`$ and $`m=s_2-s_1>0`$. The first property of $`R`$ and (3) give, in the limit,

```math
m\le\min\{\mathrm{dist}(x,a_\infty)+\mathrm{dist}(a_\infty,y),\mathrm{dist}(x,b_\infty)+\mathrm{dist}(b_\infty,y)\}\le\ell\le\pi,
```

because the two terms add up to $`2\ell`$. So the excursion is an arc of length $`m\le\pi`$ whose interior misses $`A`$ and whose ends are in $`A`$. If $`m<\pi`$, it is the unique shortest arc between its ends and lies in $`A`$, a contradiction. So $`m=\ell=\pi`$, and $`x,y`$ are the two ends of $`A`$. After reversals $`A=C_u`$ and $`R|_{[s_1,s_2]}=C_v`$ for some $`r`$ and unit vectors $`v\ne u`$ orthogonal to $`r`$.

Suppose $`c=R(t)\notin A`$ for some $`t>s_2`$. Letting $`s\downarrow s_1`$ in $`t-s\le d_A(R(s),c)\le\mathrm{dist}(R(s),r)+\mathrm{dist}(r,c)`$ gives $`t-s_1\le\pi-\mathrm{dist}(-r,c)`$. But $`t-s_1=\pi+(t-s_2)\ge\pi+\mathrm{dist}(-r,c)`$. So $`c=-r\in A`$, a contradiction. The case $`t<s_1`$ is symmetric.

Now $`A\cup R([0,\lambda])=C_u\cup C_v`$. Its complement consists of two lunes. If $`v\neq-u`$, one of them has normalized area more than $`\frac12`$ and contains a compact connected set with the same property, contradicting Lemma 3. $`\square`$

From now on $`r`$ and $`u`$ are as in Lemma 5. The ends of $`P`$ satisfy $`a\to r`$ and $`b\to-r`$.

## 4. The shape of $`P`$ near its ends

Let $`m`$ be a vertex of $`P`$ with $`m\to u`$. Let $`u_a`$ be the direction at $`a`$ of the arc $`[a,m]`$ and $`u_b`$ the direction at $`b`$ of the arc $`[b,m]`$. As vectors of $`\mathbb R^3`$ both converge to $`u`$.

**Lemma 6.** For large $`j`$, every point $`x`$ of $`P[a,m]`$ with $`\mathrm{dist}(a,x)\ge\varepsilon^2`$ is seen from $`a`$ at an angle less than $`\omega`$ from $`u_a`$. The same holds for $`b`$, $`u_b`$ and $`P[b,m]`$.

*Proof.* First consider a spherical triangle with vertices $`a,x,x'`$, sides $`\rho=\mathrm{dist}(a,x)`$ and $`\rho'=\mathrm{dist}(a,x')`$ in $`(0,2\pi/3]`$, $`d=\mathrm{dist}(x,x')`$, and angle $`\varphi\in[0,\pi]`$ at $`a`$. Let $`e=\rho+d-\rho'\ge0`$. The law of cosines gives

```math
\sin\rho\sin\rho'(1-\cos\varphi)=\cos(\rho'-\rho)-\cos d=2\sin\frac{d+\rho'-\rho}2\sin\frac e2\le\rho'e,
```

since $`0\le d+\rho'-\rho\le2\rho'`$. Hence $`e\ge c_1\rho\varphi^2`$ with an absolute constant $`c_1>0`$.

Let $`x_0=x`$ and $`\rho_i=\mathrm{dist}(a,x_i)`$. If $`\mathrm{dist}(a,m)>2\rho_i`$, let $`x_{i+1}`$ be the first point of $`P[x_i,m]`$ with $`\rho_{i+1}=2\rho_i`$. Otherwise let $`x_{i+1}=m`$ and stop. Since $`P`$ is a shortest path of $`G`$, (1) gives $`L_\varepsilon(P[a,x_{i+1}])\le L_\varepsilon([a,x_{i+1}])+C\delta`$. Here $`\rho_{i+1}\ge\varepsilon^2`$, so for large $`j`$ the path $`P[a,x_{i+1}]`$ lies in the ball of radius $`4\rho_{i+1}`$ around $`a`$. On this ball $`f`$ differs from $`f(a)`$ by at most $`C\rho_{i+1}`$. Therefore

```math
\rho_i+\mathrm{dist}(x_i,x_{i+1})\le L_0(P[a,x_{i+1}])\le\rho_{i+1}+C\varepsilon\rho_{i+1}^2+C\delta .
```

By the first paragraph and $`\rho_{i+1}\le2\rho_i`$, the angle $`\varphi_i`$ at $`a`$ between $`x_i`$ and $`x_{i+1}`$ satisfies $`\varphi_i\le C(\varepsilon\rho_i)^{1/2}+C(\delta/\rho_i)^{1/2}`$. We have $`\rho_i=2^i\rho_0`$ with $`\rho_0\ge\varepsilon^2`$, and $`\rho_i\le L_0(P[a,m])\le2`$, so the sum of all $`\varphi_i`$ is at most $`C\varepsilon^{1/2}+C(\delta/\varepsilon^2)^{1/2}\le C\varepsilon^{1/2}<\omega`$. The argument at $`b`$ is the same. $`\square`$

**The region $`T`$.** Let $`\nu`$ be a unit vector orthogonal to $`r`$ and $`u`$. Choose $`\kappa_j\to0`$ so slowly that, for large $`j`$, $`\kappa_j\ge100\,\omega`$, all of $`|a-r|,|b+r|,|m-u|,|u_a-u|,|u_b-u|`$ are at most $`\kappa_j/100`$, and every vertex of $`P`$ is within $`\kappa_j/100`$ of $`C_u`$ and every vertex of $`Q`$ is within $`\kappa_j/100`$ of $`C_u\cup C_{-u}`$. This is possible by Lemma 5 and the properties of $`R`$. Put $`\tau_j=\kappa_j^{1/2}`$. Let $`T=T_a\cup T_b\cup T_0`$, where

* $`T_a`$ consists of the points $`x`$ with $`\mathrm{dist}(a,x)\le2\varepsilon^2`$ and of the points $`x`$ with $`\mathrm{dist}(a,x)\le\tau_j`$ that are seen from $`a`$ at an angle at most $`2\omega`$ from $`u_a`$, and $`T_b`$ is defined in the same way with $`b`$ and $`u_b`$;
* $`T_0`$ consists of the points $`x`$ with $`|\langle x,\nu\rangle|\le\kappa_j`$, $`\langle x,u\rangle\ge0`$, $`\mathrm{dist}(a,x)\ge\tau_j`$ and $`\mathrm{dist}(b,x)\ge\tau_j`$.

So $`T`$ is a thin neighborhood of $`P`$ that is much thinner near the ends. The sets $`T`$ converge to $`C_u`$.

**Lemma 7.** For large $`j`$ the following hold.

(a) Every point outside $`T`$ has distance at least $`4\varrho`$ from every vertex of $`P`$.

(b) If $`2\varepsilon^2<\rho\le\frac12`$, then the points of $`T`$ at distance $`\rho`$ from $`a`$ are those seen from $`a`$ at an angle in a certain interval $`I_\rho`$ around the direction $`u_a`$. The length of $`I_\rho`$ is at most $`4\omega`$ if $`\rho<\tau_j`$ and at most $`C\tau_j`$ if $`\rho\ge\tau_j`$. The same holds at $`b`$.

(c) Every vertex of $`Q`$ outside $`T`$ is within $`2\tau_j`$ of $`C_{-u}`$.

*Proof.* (a) Let $`p`$ be a vertex of $`P`$ and $`\mathrm{dist}(x,p)<4\varrho`$. If $`\mathrm{dist}(a,x)\ge\tau_j`$ and $`\mathrm{dist}(b,x)\ge\tau_j`$, then $`x\in T_0`$, since $`p`$ is within $`\kappa_j/100`$ of $`C_u`$ and $`\varrho=o(\kappa_j)`$, $`\kappa_j=o(\tau_j)`$. Let $`\mathrm{dist}(a,x)<\tau_j`$. Then $`p\in P[a,m]`$. If $`\mathrm{dist}(a,p)\le\varepsilon^2`$, then $`\mathrm{dist}(a,x)\le2\varepsilon^2`$. Otherwise the directions of $`x`$ and $`p`$ at $`a`$ differ by at most $`C\varrho/\varepsilon^2=C\varepsilon^{1/2}<\omega`$, and $`x\in T_a`$ by Lemma 6. The case $`\mathrm{dist}(b,x)<\tau_j`$ is the same.

(b) For $`\rho<\tau_j`$ this is the definition. Let $`\rho\ge\tau_j`$, and let $`u_a^\perp`$ be the unit vector at $`a`$ orthogonal to $`a`$ and $`u_a`$, so that $`u_a^\perp\to\pm\nu`$. The point at distance $`\rho`$ and angle $`\theta`$ has

```math
\langle x,\nu\rangle=\cos\rho\,\langle a,\nu\rangle+\sin\rho\,(\cos\theta\,\langle u_a,\nu\rangle+\sin\theta\,\langle u_a^\perp,\nu\rangle),
```

where the terms with $`\langle a,\nu\rangle`$ and $`\langle u_a,\nu\rangle`$ are at most $`\kappa_j/50`$ together. For $`|\theta|\le1`$ it is strictly monotone in $`\theta`$, and its absolute value is at least $`\rho|\theta|/4-\kappa_j/50`$, and at most $`\kappa_j/50`$ for $`\theta=0`$. Also $`\langle x,u\rangle>0`$ for these $`\theta`$. If $`|\theta|\ge1`$ and $`\langle x,u\rangle\ge0`$, then $`|\theta|\le\pi/2+o(1)`$ and $`|\langle x,\nu\rangle|\ge\rho/4>\kappa_j`$. So the points in $`T_0`$ are those with $`\theta`$ in an interval around 0 of length at most $`C\kappa_j/\tau_j=C\tau_j`$. If $`\rho=\tau_j`$, this interval contains $`[-2\omega,2\omega]`$, because $`\omega\le\kappa_j/100`$.

(c) A vertex of $`Q`$ outside $`T`$ that is not within $`\kappa_j/100`$ of $`C_{-u}`$ is within $`\kappa_j/100`$ of $`C_u`$. If $`\langle x,u\rangle<0`$, it is within $`\kappa_j`$ of $`\pm r`$. Otherwise it is within $`\tau_j`$ of $`a`$ or $`b`$, because it is not in $`T_0`$. $`\square`$

## 5. The part of $`Q`$ along $`C_{-u}`$

Let $`q`$ be a vertex of $`Q`$ with $`q\to-u`$. For fixed small $`\sigma>0`$ let $`g=g_\sigma`$ and $`h=h_\sigma`$ be vertices of $`Q`$ that converge to $`R(s_1+\sigma)`$ and $`R(s_2-\sigma)`$, such that the scaled length of $`Q[g,h]`$ tends to $`\pi-2\sigma`$. For large $`j`$ the order on $`Q`$ is $`g,q,h`$. Let $`E`$ be the longest subpath of $`Q`$ that contains $`q`$ and has no vertex in $`T`$. Let $`x`$ be its first and $`y`$ its last vertex.

**Lemma 8.** (a) Let $`c_j\notin T`$ be vertices of $`Q`$ such that for every $`\sigma>0`$ and all large $`j`$ the vertex $`c_j`$ comes after $`h_\sigma`$. Then $`c_j\to-r`$. If instead $`c_j`$ comes before $`g_\sigma`$ for every $`\sigma>0`$ and all large $`j`$, then $`c_j\to r`$.

(b) $`y\to-r`$ and $`x\to r`$.

(c) For large $`j`$, $`x`$ is not the first and $`y`$ is not the last vertex of $`Q`$.

*Proof.* (a) Pass to a subsequence with $`c_j\to c`$. By Lemma 7(c), $`c\in C_{-u}`$. We have

```math
|Q[g,c_j]|\ge\pi-2\sigma+\mathrm{dist}(R(s_2-\sigma),c)-o(1)\ge\pi-3\sigma+\mathrm{dist}(-r,c)-o(1).
```

On the other hand $`|Q[g,c_j]|\le\pi-\mathrm{dist}(-r,c)+\sigma+o(1)`$. To see this, first let $`c\ne\pm r`$. Then $`g`$ and $`c_j`$ are joined by a curve close to $`C_{-u}`$ and at a fixed positive distance from $`C_u`$, of length $`|\mathrm{dist}(r,c)-\sigma|+o(1)\le\mathrm{dist}(r,c)+\sigma+o(1)`$, and (2) and Lemma 4 apply. If $`c=r`$, turn from $`c_j`$ around $`a`$, at the constant distance $`\mathrm{dist}(a,c_j)\to0`$ and away from $`u_a`$, to the direction $`-u_a`$, and then follow an arc to $`g`$. By Lemma 7 this curve is outside $`T`$, and its length tends to $`\sigma`$, so (2) and Lemma 4 apply again. If $`c=-r`$, there is nothing to prove. The two bounds give $`\mathrm{dist}(-r,c)\le2\sigma`$ for every $`\sigma`$, so $`c=-r`$. The second statement is symmetric.

(b) If $`y`$ comes after $`h_\sigma`$ for every $`\sigma`$ and all large $`j`$, then $`y\to-r`$ by (a). In particular this holds if $`y`$ is the last vertex of $`Q`$. Otherwise, for a subsequence, $`y`$ is between $`q`$ and some $`h_\sigma`$, so it converges to a point of $`C_{-u}`$ other than $`\pm r`$. But the vertex after $`y`$ is in $`T`$, so the limit is on $`C_u`$, a contradiction. The argument for $`x`$ is the same.

(c) Suppose that $`y`$ is the last vertex of $`Q`$ for infinitely many $`j`$. Let $`\kappa>0`$ be small and fixed, and let $`B_\pm=\{z\in S^2:\pm\langle z,\nu\rangle\ge\sin\kappa\}`$. For large $`j`$ all vertices of $`P`$ and $`Q`$ are at distance at least $`\kappa/2`$ from $`B_+\cup B_-`$. Let $`Y_\pm`$ be the connected subgraphs of $`G-V(P)-V(Q)`$ given by Lemma 3 for $`B_\pm`$. If they were in one component, it would have at least $`(1-\sin\kappa-o(1))n>(\frac12+\frac1j)n`$ vertices. So they are in different components.

*A closed curve.* For this topological step draw the leaf edges as disjoint arcs of diameter less than $`\delta`$ inside the faces of the subdivided triangulation; in estimates a leaf keeps the position of its neighbor. Let $`X=V(P)\cup V(Q)`$ and let $`K`$ be the component of $`G-X`$ containing $`Y_+`$. Take a thin closed neighborhood of the union of $`K`$ and all edges from $`K`$ to $`X`$, the latter truncated just before their ends in $`X`$. Let $`J`$ be the boundary of the component of its complement that contains $`Y_-`$. Then $`J`$ is a simple closed curve separating $`Y_+`$ from $`Y_-`$. It crosses $`G`$ only in edges between $`K`$ and $`X`$, very close to their ends in $`X`$, and it does cross some edge because $`G`$ is connected. Let $`x_1,\dots,x_k`$ be the ends in $`X`$ of the crossed edges, in cyclic order along $`J`$. Between two crossings $`J`$ stays in one face, so $`x_i`$ and $`x_{i+1}`$ are equal or lie on a common face, and all of $`J`$ is within $`2\delta`$ of $`X`$. So $`J`$ lies in the annulus $`|\langle z,\nu\rangle|<\sin\kappa`$ and separates its two boundary circles. Let $`\theta`$ be the angular coordinate of this annulus with $`\theta(r)=0`$, $`\theta(u)=\pi/2`$, $`\theta(-r)=\pi`$ and $`\theta(-u)=-\pi/2`$ modulo $`2\pi`$. Then $`\theta`$ has degree $`\pm1`$ on $`J`$.

*Labels.* Give $`x_i`$ label 1 if it is a vertex of $`E`$, and label 2 otherwise. A vertex with label 2 is on $`P`$ or on $`Q`$ outside $`E`$. In the second case it comes before $`x`$, because $`y`$ is the last vertex of $`Q`$. By (b), $`x`$ comes before $`g_\sigma`$ for every $`\sigma`$ and large $`j`$. So the vertex is in $`T`$, or by (a) it is within $`o(1)`$ of $`r`$. Hence there is $`\kappa'\to0`$ such that vertices with label 2 have a value of $`\theta`$ in $`[-\kappa',\pi+\kappa']`$, and, by Lemma 7(c), those with label 1 have one in $`[-\pi-\kappa',\kappa']`$. Choose these values. If two consecutive vertices have the same label, their values differ by $`o(1)`$. If they have different labels, they are both close to $`r`$ or both close to $`-r`$, and in the first case their values also differ by $`o(1)`$. Were there no change of label near $`-r`$, then $`\theta`$ would have a continuous real-valued choice on $`J`$ and degree 0. So there are, near $`-r`$, a vertex $`e`$ with label 1 and a vertex $`t`$ with label 2 that are consecutive. They lie on a common face.

Since $`t`$ is near $`-r`$, it is in $`T`$. Since $`e\notin T`$, Lemma 7(a) shows that no vertex of $`P`$ is within $`4\varrho`$ of $`e`$. Faces have diameter less than $`\delta<4\varrho`$, so the boundary of the common face avoids $`P`$. It follows that $`t`$ is a vertex of $`Q`$ before $`x`$ and that $`d_{G-V(P)}(t,e)\le C\delta`$. But $`Q[t,e]`$ contains $`E[x,e]`$, whose scaled length is at least $`\pi-o(1)`$. This contradicts (2). The argument for $`x`$ is the same. $`\square`$

By (c), $`x`$ and $`y`$ are outside $`T`$ and have neighbors on $`Q`$ in $`T`$.

## 6. The first-order comparison

Put

```math
z=-(a+b)\in\mathbb R^3,\qquad s'=\mathrm{dist}(a,x),\qquad s=\mathrm{dist}(b,y).
```

All three tend to 0. An error term $`o(\cdot)`$ below may depend on fixed vectors. We use the following expansion.

**Lemma 9.** Let $`x_j\to r`$, $`y_j\to-r`$ and $`m_j\to v`$ be points of $`S^2`$, where $`v\perp r`$ is a unit vector, and let $`z_j=-(x_j+y_j)`$. Then

```math
\mathrm{dist}(x_j,m_j)+\mathrm{dist}(m_j,y_j)=\pi+\langle z_j,v\rangle+o(|z_j|).
```

If curves $`\gamma_j`$ from $`x_j`$ to $`y_j`$ converge to $`C_v`$ and $`L_0(\gamma_j)\to\pi`$, then $`L_\varepsilon(\gamma_j)\ge\pi+\langle z_j,v\rangle+\varepsilon\psi_r(v)-o(\varepsilon+|z_j|)`$. For $`\gamma_j=[x_j,v]\cup[v,y_j]`$ equality holds up to $`o(\varepsilon+|z_j|)`$.

*Proof.* We have $`\mathrm{dist}(m_j,y_j)=\pi-\mathrm{dist}(m_j,-y_j)`$ and $`-y_j=x_j+z_j`$. Since $`\mathrm{dist}(p,m)=\arccos\langle p,m\rangle`$ and $`\langle x_j,m_j\rangle\to0`$, we get $`\mathrm{dist}(x_j,m_j)-\mathrm{dist}(x_j+z_j,m_j)=\langle z_j,m_j\rangle(1+o(1))`$. This proves the first claim. Curves as in the second claim, parametrized with constant speed, converge uniformly to $`C_v`$ with constant speed, so $`\int_{\gamma_j}f\,ds\to\psi_r(v)`$. They contain points $`m_j\to v`$, and $`L_0(\gamma_j)`$ is at least the left side of the first formula, with equality for the broken arc through $`v`$. $`\square`$

**The path $`P`$.** By Lemma 9, (1) and $`\delta=o(\varepsilon)`$, for every fixed unit vector $`v\perp r`$

```math
\langle z,u\rangle+\varepsilon\psi_r(u)\le\langle z,v\rangle+\varepsilon\psi_r(v)+o(\varepsilon+|z|). \tag{5}
```

Indeed the left side plus $`\pi`$ is at most $`L_\varepsilon(P)+o(\varepsilon+|z|)`$, and $`L_\varepsilon(P)\le|P|\le d_\varepsilon(a,b)+C\delta`$ is at most $`L_\varepsilon([a,v]\cup[v,b])+C\delta`$.

**The position of $`x`$ and $`y`$.** Let $`x'\in T`$ be the neighbor of $`x`$ on $`Q`$. It is within $`\delta`$ of $`x`$. Since $`x\notin T`$, we have $`s'>2\varepsilon^2`$. If $`s'>3\varepsilon^2`$, then by Lemma 7(b) the point $`x'`$, and hence $`x`$, is seen from $`a`$ at an angle $`o(1)`$ from $`u_a`$. Hence in all cases $`x=a+s'u+o(s')+O(\varepsilon^2)`$. In the same way $`y=b+su+o(s)+O(\varepsilon^2)`$. (Recall that $`u_b\to u`$.) Therefore

```math
-(x+y)=z-(s+s')u+o(s+s')+O(\varepsilon^2). \tag{6}
```

**Upper bound for $`E`$.** Fix a small $`\kappa>0`$, and let $`u^+,u^-`$ be the unit vectors in $`r^\perp`$ at angle $`\kappa`$ from $`u`$ on the two sides of $`C_u`$, called left and right. For $`w\in\{u^+,u^-\}`$ consider the arcs $`[a,w]`$ and $`[b,w]`$. At $`a`$ and at $`b`$ they leave at angles $`\kappa+o(1)`$ from $`u_a`$ and $`u_b`$, to the same side of $`C_u`$. For large $`j`$ they meet $`T`$ only within $`2\varepsilon^2`$ of $`a`$ and $`b`$. Within distance $`\frac12`$ of $`a`$ or $`b`$ this follows from Lemma 7(b), and elsewhere because $`T\to C_u`$ and the arcs converge to $`C_w`$.

Say that $`x`$ is on the left if it is seen from $`a`$ on the left of $`u_a`$, and similarly for $`y`$ and $`b`$. If $`x`$ is seen exactly in the direction $`-u_a`$, assign it to either side; then $`s'\le3\varepsilon^2`$, as shown above. The same applies to $`y`$. The direction $`u_a`$ itself does not occur, because $`x\notin T`$. We construct a curve $`\gamma`$ from $`x`$ to $`y`$ outside $`T`$.

* *Same side*, say left. Let $`w=u^+`$. Turn from $`x`$ around $`a`$, at distance $`s'`$ and without crossing the direction $`u_a`$ or $`-u_a`$, to the arc $`[a,w]`$. Follow it to $`w`$, follow $`[w,b]`$ to distance $`s`$ from $`b`$, and turn around $`b`$ to $`y`$ in the same way.
* *Different sides*, say $`x`$ left and $`y`$ right. If $`s'\le s`$, let $`w=u^-`$. Turn from $`x`$ to the arc $`[a,u^+]`$ and follow it toward $`a`$ to distance $`\min(s',3\varepsilon^2)`$. Turn around $`a`$ at this distance through the direction $`-u_a`$ to the arc $`[a,w]`$. Follow it to $`w`$, and continue to $`y`$ as before. If $`s'>s`$, let $`w=u^+`$ and go round the tip $`b`$ in the same way.

By Lemma 7(b) these curves are outside $`T`$. Each turn costs at most $`2\kappa s'+C\varepsilon^2`$ or $`2\kappa s+C\varepsilon^2`$, because its angle is at most $`2\kappa`$ or its distance from $`a`$ or $`b`$ is at most $`3\varepsilon^2`$. So

```math
L_0(\gamma)\le\mathrm{dist}(a,w)+\mathrm{dist}(w,b)-|s-s'|+2\kappa(s+s')+C\varepsilon^2 ,
```

since the arcs contribute $`-s-s'`$ on the same side and $`s'-s`$ or $`s-s'`$, whichever is not positive, on different sides. The curves $`\gamma`$ converge to $`C_w`$ with $`L_0(\gamma)\to\pi`$, so $`\int_\gamma f\,ds\to\psi_r(w)`$. By (2), Lemma 7(a), Lemma 4 and Lemma 9,

```math
|E|\le\pi+\langle z,w\rangle+\varepsilon\psi_r(w)+2\kappa(s+s')+o(\varepsilon+|z|).
```

Here $`|\langle z,w\rangle-\langle z,u\rangle|\le\kappa|z|`$ and $`|\psi_r(w)-\psi_r(u)|\le C\kappa`$. The number $`\kappa`$ was arbitrary, so

```math
|E|\le\pi+\langle z,u\rangle+\varepsilon\psi_r(u)+o(\varepsilon+|z|+s+s'). \tag{7}
```

**Lower bound for $`E`$.** By (7), $`L_0(E)\le\pi+o(1)`$. By Lemma 8(b), $`E`$ runs from $`x\to r`$ to $`y\to-r`$, and it contains $`q\to-u`$. So $`E`$ converges to $`C_{-u}`$ and $`L_0(E)\to\pi`$. Lemma 9 with $`v=-u`$, together with (6), gives

```math
|E|\ge L_\varepsilon(E)\ge\pi-\langle z,u\rangle+(s+s')+\varepsilon\psi_r(-u)-o(\varepsilon+|z|+s+s'). \tag{8}
```

**Conclusion.** From (7) and (8),

```math
(s+s')+\varepsilon\psi_r(-u)\le2\langle z,u\rangle+\varepsilon\psi_r(u)+o(\varepsilon+|z|+s+s'). \tag{9}
```

First, $`|z|+s+s'=O(\varepsilon)`$. This follows from (9) if $`z=0`$. Otherwise pass to a subsequence with $`z/|z|\to\zeta`$. The vector $`z=-(a+b)`$ is orthogonal to $`a-b`$, which converges to $`2r`$, so $`\zeta\perp r`$. For $`v=-\zeta`$ we have $`\langle z,v\rangle=-|z|+o(|z|)`$, and (5) gives $`\langle z,u\rangle\le-|z|+O(\varepsilon)+o(|z|)`$, and (9) gives $`(s+s')+2|z|\le O(\varepsilon)+o(|z|+s+s')`$.

So, for a subsequence, $`z/\varepsilon\to Z`$ with $`Z\perp r`$, and $`(s+s')/\varepsilon\to\Sigma\ge0`$. Let $`h(v)=\psi_r(v)+\langle Z,v\rangle`$ for unit vectors $`v\perp r`$. Dividing (5) and (9) by $`\varepsilon`$ and passing to the limit,

```math
h(u)\le h(v)\ \text{ for all }v,\qquad \Sigma+h(-u)\le h(u).
```

For the second inequality note that (9) says $`\Sigma+\psi_r(-u)\le2\langle Z,u\rangle+\psi_r(u)`$. The function $`h`$ is odd. So $`-h(u)=h(-u)\le h(u)\le h(-u)`$, hence $`h(u)=0`$ and $`h\ge0`$. Since $`h`$ is odd, $`h=0`$. Thus $`\psi_r(v)=-\langle Z,v\rangle`$ for all unit $`v\perp r`$, which contradicts Lemma 1. This proves Theorem 1. $`\square`$

## 7. Remarks

1. Theorem 1 gives no explicit $`c`$ or $`n_0`$, since the proof is by contradiction and compactness. The constant $`c`$ cannot exceed $`\frac16`$, because two shortest paths always suffice for components with at most $`\frac23n`$ vertices (Lipton and Tarjan).
2. With real edge lengths and vertex weights the construction needs no subdivision and no leaves: the triangulation $`\Gamma`$ with lengths $`L_\varepsilon(e)`$ and weights $`w`$ already has the property.
