# High-multiplicity distances commute in thin strips and annuli with separated projections

Partial result for [Erdős #217](https://www.erdosproblems.com/217), [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). Neither theorem below assumes an underlying grid, equal spacing, or uniform projected density.

* **Strip.** For any fixed $`c>0`$, after any similarities, all but $`o(n)`$ points of a crescent sequence cannot lie in $`[0,1]\times[-h_n,h_n]`$ with $`h_n=o(n^{-1/2})`$ and their horizontal coordinates pairwise separated by at least $`c/n`$.
* **Annulus.** After any similarities, all but $`o(n)`$ points cannot be at radial distance at most $`h_n=o(n^{-1})`$ from the unit circle, with pairwise circular angular separation at least $`c/n`$.

The strip result allows thickness far larger than the point spacing because the error in a macroscopic projected distance is quadratic in thickness. The annulus result allows angles completely unrelated to any regular polygon.

## Dense injective maps give many diamonds

Write $`S`$ for the retained $`m=n-o(n)`$ points. A rank-$`j`$ distance still has at least $`j-o(n)`$ retained edges, uniformly in $`j`$: every deleted vertex is incident to at most three edges of each fixed distance. Call a distance high if $`j\ge 9n/10`$.

We orient the edges of a given macroscopic distance in one preferred direction, to be specified for each geometry. The separation assumptions will make those edges the graph of a partial injection $`f_d:S\to S`$. Suppose two such injections have domains of sizes $`a,b`$. If $`f_d(x)`$ is defined, at most $`m-b`$ inputs can have $`f_d(x)`$ outside the domain of $`f_e`$, by injectivity. Thus each composition $`f_e f_d`$ and $`f_d f_e`$ has domain size at least $`a+b-m`$. Their common domain contains at least
```math
                    2a+2b-3m
```
starts, in particular at least $`n/2`$ for all sufficiently large $`n`$ when both colors are high. If their endpoints have equal projections or fall closer than the minimum separation, they coincide. For distinct $`d,e>0`$, this gives $`A=x,\ B=f_d(x),\ C=f_e(x),\ D=f_e f_d(x)=f_d f_e(x)`$, with $`AB=CD=d`$ and $`AC=BD=e`$. In the cases below the four points are distinct. The [four-point identity](thin-grid-parallelogram-obstruction.md#a-four-point-identity) shows they are either concyclic or $`B+C=A+D`$.

## Strip: diamonds force excessive exact additive energy

Orient each edge along increasing horizontal coordinate. For any fixed $`\delta>0`$ and $`d\ge\delta`$, the horizontal displacement of such an edge is
```math
 d-\frac{(\Delta y)^2}{d+\sqrt{d^2-(\Delta y)^2}}
 \in[d-4h_n^2/\delta,d].
```
The interval has width $`o(1/n)`$. At a given start there is at most one possible endpoint by separation, and the same holds at a given endpoint for possible starts. Hence the oriented color is a partial injection. At any start of both compositions their terminal horizontal displacements both belong to $`[d+e-8h_n^2/\delta,d+e]`$. By separation they end at the same point. Both moves strictly increase $`x`$, so $`D`$ differs from $`A,B,C`$; the outgoing colors differ, so $`B\ne C`$.

There are linearly many high colors of $`d\ge\delta`$ for $`\delta`$ sufficiently small depending on $`c`$. Indeed, by separation the total number of retained edges at length below $`\delta`$ is at most $`m(2\delta n/c+2)/2`$. Every high color uses at least $`9n/10-o(n)`$ edges, and there are $`n/10+O(1)`$ such colors; choosing $`\delta`$ small leaves a positive linear number outside this short reservoir.

Each ordered pair of these distinct colors gives at least $`n/2`$ diamonds. They yield different ordered quadruples $`(A,B,C,D)`$ across all choices of $`d,e,A`$, since the quadruple recovers $`d,e,A`$. No four points are concyclic, so these are $`\Omega(n^3)`$ exact solutions of $`A+D=B+C`$. This contradicts the translation-energy bound $`o(n^3)`$ for planar sets with no three collinear, as in the [earlier campaign note](README.md#exact-energy-and-a-superlinear-number-of-rotation-centers). Briefly, Balog–Szemerédi–Gowers and Freiman give from cubic energy a subset of size $`\gg n`$ contained in a proper bounded-rank progression of size $`O(n)`$. Pull back to its integer box. A box of bounded rank and growing volume has a longest side tending to infinity; averaging over fibers in that direction gives a positive-density line fiber. Roth produces a three-term progression along that fiber and hence three distinct collinear original points. The mathematical ingredients are also discussed in [Green and Sisask's additive-energy setting](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/large-values-of-the-additive-energy-in-mathbbrd-and-mathbbzd/F866DCAF48440493A6CDCDCA2981478B), where the large-energy structural implication is reviewed. The argument uses no fixed progression rank for the input set.

## Annulus: a separated pair of shifts forces a cyclic quartet

For a fixed $`\delta>0`$ call a color $`d`$ interior when
```math
              d=\lambda(t),\qquad \lambda(t)=2\sin(t/2),
              \quad \delta\le t\le\pi-\delta .
```
The angular positions of an edge have minor separation $`u\in[0,\pi]`$, and $`|\lambda(u)-d|\le 2h_n`$ by projection onto the circle. For an interior color this implies $`u=t+O_\delta(h_n)`$, since $`\lambda'`$ is positive on $`[\delta/2,\pi-\delta/2]`$, and $`u`$ lies in that interval for large $`n`$. Orient each edge in the direction of a counterclockwise advance of $`u<\pi`$. At a given start the endpoints are in an angular interval of length $`O_\delta(h_n)=o(1/n)`$; the same holds for the possible starts at a given end. Thus these are partial injections. Both compositions from one start end within $`O_\delta(h_n)`$ of its angle plus $`t_d+t_e`$, so their endpoints coincide.

By separation, a circular arc of length $`L`$ contains at most $`Ln/c+1`$ projected angles. Edges outside the interior colors lie, for large $`n`$, within minor angular distance $`2\delta`$ of coincidence or the antipode, including edges with physical length above 2. By the arc counting bound at each start, such edges total $`O(\delta n^2/c+n)`$ with an absolute constant. Choose $`\delta`$ small depending on $`c`$, so that there remain $`\gg n`$ high interior colors. Their edges total $`\gg n^2`$. For any interval of length $`\epsilon`$ of nominal interior shifts, the union of its colors uses $`O((\epsilon+O_\delta(h_n))n^2/c+n)`$ edges, by the same arc bound applied to the two orientations. Thus for some fixed $`\epsilon>0`$ two high interior shifts satisfy $`t_e-t_d\ge\epsilon`$, after ordering them. This selection does not require any uniformity beyond the minimum separation.

Choose a common composition start. Its four projected angles, up to rotation and errors $`o(1)`$, are $`0,t_d,t_e,t_d+t_e`$. They occur in this order with all four cyclic gaps uniformly bounded below by $`\min(\delta,\epsilon)`$. In particular all points are distinct. The actual points are a vanishing perturbation of separated unit-circle points with this cyclic order, so they retain this convex boundary order, by strict oriented-area signs. The concyclic branch of the four-point identity is forbidden. The affine branch $`A+D=B+C`$ is incompatible with that order, since the disjoint boundary edges $`AD`$ and $`BC`$ cannot have the same midpoint.

## Scope and next gap

These conclusions exclude considerable microscopic neighborhoods of line and circle models, but weak convergence to an atomless interval or circle neither gives these thickness rates nor bounds the minimum separation after removing a negligible set. In particular the proof does not identify close but distinct composition endpoints: such twins could evade exact commutation in a thicker or locally clustered configuration. No claim is made for the unrestricted conjecture.
