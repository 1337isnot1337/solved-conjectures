# Endpoint-resolved pin transport on a circle

**Erdős #217, issue #1188. Partial obstruction.** The scalar circular rank cap and the doubled-angle pin budget both ignore the positions of the endpoints on the circle. Keeping those positions yields a joint necessary transport system and a density inequality that compares the two possible apex positions of each base. This is a relaxation, not a claim to exclude all surviving circle profiles.

## Joint limiting measures

Let $`\mu`$ be the atomless angular law with circumference one. Use the [circular directed matching reduction](circular-period-rigidity.md), keeping one incoming and one outgoing edge per vertex at every retained color. Discard $`o(n)`$ colors that lose more than $`\eta_n n`$ edges, with $`\eta_n\to0`$ slowly enough; the total edge loss is $`o(n^2)`$. Label a color by $`(t_j,r_j)`$ where $`r_j=j/n`$ is its original rank and $`t_j\in[0,1/2]`$ is the inverse-circle-chord label (clamp lengths to the circle diameter). Every retained edge of that color has projected folded displacement $`t_j+o(1)`$ uniformly.

Take a joint subsequential weak limit of the following counting measures. Let $`\Theta(dt,dr)`$ count colors with weight $`1/n`$. Let $`E^+(dx,dt,dr)`$ and $`E^-(dx,dt,dr)`$ count outgoing and incoming edge incidences respectively at apex angle $`x`$ with weight $`1/n^2`$. Let $`P(dx,dt,dr)`$ count the vertices with both an outgoing and an incoming edge of that color, with the same weight. Then
```math
 \begin{gathered}
 \Theta_r=dr,\qquad E^+_{t,r}=E^-_{t,r}=r\,\Theta, \qquad
 r\le C(t)\quad\Theta\text{-a.e.},
 \\ E^-\text{ is the pushforward of }E^+\text{ by }(x,t,r)\mapsto(x+t,t,r),
 \\ E^\pm\le\mu\otimes\Theta,\qquad
 E^++E^-\le\mu\otimes\Theta+P,\qquad P\le E^+,\ E^- .
 \end{gathered}                                                    \tag{1}
```
Indeed every original color has $`j`$ edges and the aggregate losses after division by $`n^2`$ vanish. The marginal caps follow by comparing with the entire product of vertices and colors. At each vertex and color the sum of the incoming and outgoing indicators is at most one plus their product. The transport for $`E^-`$ follows from the edge orientation and uniform angle approximation. The rank support follows from the directed matching cap along any surviving sequence of colors (a retained color with positive limiting rank has that rank as its limiting normalized edge count). Rank zero has zero $`\Theta`$-mass.

In addition, the $`(x,t)`$-marginal of $`E^+`$ is the restriction of the independent signed-angle pair law to $`0<t<1/2`$, with the first endpoint at $`x`$. The corresponding $`E^-`$ marginal is its shift to the second endpoint. The boundary carries no mass by atomlessness, and discarding $`o(n^2)`$ edges does not change these marginals.

Define $`\mathcal B(x,t,r)=(x-t,x+t)`$ modulo one, and let $`S`$ swap the two entries of an angular base pair. The [one-apex budget](circular-one-apex-budget.md) gives
```math
           \frac{\mathcal B_*P+S_*\mathcal B_*P}{2}
                              \ \le\ \frac12\,\mu\otimes\mu .        \tag{2}
```
In the finite sets only $`o(n^2)`$ bases can have two retained apices. Count each pin as one half in each base order. Each distinct base thus contributes at most the mass of the ordered vertex-pair product (with the factor $`1/2`$) up to a vanishing error. The pin's two endpoints project at signed offsets $`+t_j+o(1)`$ and $`-t_j+o(1)`$; this follows from the direction and incoming/outgoing roles, also in the degenerate angular limit. The finite inequalities against continuous nonnegative tests pass to (2).

In particular the smallest possible $`P`$ with fixed $`E^\pm,\Theta`$ in the inequalities is the positive part $`(E^++E^--\mu\otimes\Theta)_+`$. Its symmetrized base pushforward must satisfy (2) too. This keeps simultaneous localization in both base endpoints, unlike a test against base angle alone.

## A necessary density inequality

By [circle density rigidity](circular-no-singular-limits.md) we can write $`\mu=f(x)\,dx`$ with $`f`$ bounded. Write $`q(t)\,dt`$ for the angle marginal of $`\Theta`$. This density exists: $`r\Theta`$ has absolutely continuous angular marginal from the product law of edges, $`\Theta`$ gives no mass to $`r=0`$, and every positive-rank portion of $`\Theta`$ over an angular null set is zero. Clearly $`\int_0^{1/2}q(t)\,dt=1`$.

The two $`(x,t)`$ edge densities are $`f(x)f(x+t)`$ and $`f(x)f(x-t)`$. By (1), the pin projection to $`(x,t)`$ therefore dominates the density
```math
                    L(x,t)=f(x)[f(x-t)+f(x+t)-q(t)]_+ .
```
For a given ordered base $`(y,z)`$ with $`y\ne z`$, there is one preimage under $`\mathcal B`$ with $`0<t<1/2`$, since $`2t=z-y\bmod1`$ determines $`t`$ and $`x=y+t`$. The other base order is represented by $`(x+1/2,1/2-t)`$. The Jacobian of $`(x,t)\mapsto(x-t,x+t)`$ has absolute determinant two. Thus (2) requires
```math
 L(x,t)+L(x+1/2,1/2-t)\le 2f(x-t)f(x+t)
                       \quad\text{a.e. in }(x,t).                 \tag{3}
```
It also requires (1)'s single-edge bound $`f(x)f(x\pm t)\le f(x)q(t)`$ and rank-cap bound $`\int f(x)f(x+t)\,dx\le C(t)q(t)`$. For an angular density with positive floor the single-edge bound implies $`q(t)\ge \mathop{\mathrm{ess\,sup}} f`$ almost everywhere, irrespective of how ranks are assigned.

The system still admits the uniform profile: put $`\Theta=2\,dt\,dr`$, $`E^\pm=r\,dx\,\Theta`$ and $`P=(2r-1)_+\,dx\,\Theta`$. Then the angular endpoints of the edge and base measures are uniform, all inequalities hold, and $`\|P\|=1/4`$. No finite configuration is supplied. The remaining work is to turn joint constraints like (1)–(3) or exact finite geometry into a contradiction for these and unrestricted planar limits.
