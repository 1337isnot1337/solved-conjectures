# Thin analytic perturbations of angular grids have only similarity directions

**Erdős #217, issue #1188. Partial geometric obstruction.** Suppose crescents of unbounded size lie near distinct labeled directions of a regular $`N`$-direction grid with $`N=O(n)`$. Suppose the first nonzero radial and angular perturbation has a fixed real-analytic periodic profile at a scale $`h_n=o(1/N)`$. Then that profile must be an infinitesimal Euclidean similarity. In particular a first-order perturbation not induced by translation, rotation or scaling cannot occur. This allows angular jitter but requires a common analytic profile.

Use angular coordinates in radians. Let $`x_i=2\pi i/N`$ be the nominal direction of an occupied grid label, with at most one vertex per label. Write the actual radius and angle in the form
```math
 R_i=1+h_n u(x_i)+o(h_n),\qquad
 \phi_i=x_i+h_n v(x_i)+o(h_n),
```
where $`u,v`$ are fixed $`2\pi`$-periodic real-analytic functions, $`h_n>0`$, and both errors are uniform. One can allow $`o(n)`$ exceptional vertices not obeying these formulas. In fact every vertex contributes at most $`n-1`$ pins as apex, since every single-color degree $`d`$ is at most three and $`\binom d2\le d`$. As base endpoint it contributes at most $`2(n-1)`$ pins, since each edge from it can be paired with at most two other equal legs at its neighboring apex. Removing the exceptions thus costs $`o(n^2)`$ pins.

## Isolate gap bands and expand the equal-leg identity

As in [the exact radial-grid obstruction](regular-angular-grid-radial-obstruction.md), fix a small constant $`\delta>0`$ and call an edge good if its folded nominal angular gap in turns lies in $`[\delta,1/2-\delta]`$. A good projected chord is separated from every other gap index's projected chord by at least $`c_\delta/N`$ for large $`N`$. The radial and angle changes alter actual lengths by $`O(h_n)=o(1/N)`$, so a retained edge of the same color as a good edge has that same grid gap. Since there is at most one vertex at each label, the two good legs of an isosceles pin at $`x`$ must lead to the grid labels $`x-t,x+t`$, for $`t=2\pi k/N\in(0,\pi)`$.

The color ranks give at least $`n^2/4-O(n)`$ pins before removing the exceptions, by summing $`(2j-n)_+`$. There are at most $`2\delta Nn+O(n)`$ unordered bad edges among retained vertices (at most $`4\delta N+O(1)`$ possible bad labels per vertex). Each edge is a leg of at most four pins. Taking $`\delta`$ sufficiently small in terms of the bound on $`N/n`$ leaves $`\Omega(n^2)`$ good pins.

For a forward leg at $`(x,t)`$, expand the squared distance using the cosine rule. The coefficient of $`2h_n`$ beyond the common projected squared length is
```math
 (1-\cos t)[u(x)+u(x+t)]+\sin t[v(x+t)-v(x)] .
```
For the backward leg the corresponding expression is
```math
 (1-\cos t)[u(x-t)+u(x)]+\sin t[v(x)-v(x-t)] .
```
All errors are $`o(h_n)`$ uniformly on the retained grid. Therefore at each good pin
```math
 F(x,t):=(1-\cos t)[u(x+t)-u(x-t)]
          +\sin t[v(x+t)+v(x-t)-2v(x)] = o(1).
```

## Positive pin count forces an analytic identity

A grid pair $`(i,k)`$ supports at most one such pin, since its base labels and apex label are fixed. If $`F`$ is not identically zero, its zero set has two-dimensional measure zero. For a direct proof, choose one $`t_*`$ with $`F(\cdot,t_*)`$ not identically zero. Any $`x`$ at which $`F(x,\cdot)`$ vanishes identically lies in the zero set of $`F(\cdot,t_*)`$, a null set by the isolated zeros of a nonzero real-analytic function. For other $`x`$ the $`t`$-section of the zero set is null by the same fact, and Fubini proves the claim.

Uniform grid counting then gives $`o(N^2)=o(n^2)`$ pairs in a shrinking neighborhood $`|F|\le o(1)`$, contrary to the pin lower bound. Explicitly, the normalized full grid measure converges to uniform area and for each fixed $`\eta>0`$ the set $`|F|\le\eta`$ is closed; first bound the upper fraction by the area of that fixed set, then let $`\eta\downarrow0`$. Hence $`F`$ vanishes identically.

## The only solutions are infinitesimal similarities

Taylor expand $`F(x,t)=0`$ as $`t\to0`$. The coefficient of $`t^3`$ is $`u'(x)+v''(x)`$, so $`u+v'`$ is constant. The coefficient of $`t^5`$ is
```math
                 u'''/6-u'/12+v''''/12-v''/6 .
```
Substituting $`u'=-v''`$ reduces it to $`-(v''''+v'')/12`$. Periodicity forces $`v`$ to be a constant plus first harmonics. Equivalently, for constants $`a,b,c,d`$,
```math
           u(x)=c+a\cos x+b\sin x,\qquad
           v(x)=d-a\sin x+b\cos x .
```
These are the radial and tangential components of the infinitesimal similarity $`z\mapsto z+h_n(a+ib+(c+id)z)`$ about the unit circle. One can remove this leading profile by a similarity, since $`1+h_n(c+id)\ne0`$ for large $`n`$.

The result does not control the remaining $`o(h_n)`$ error. After removing the leading similarity, the next normalized profile need not be analytic or even exist. Nor does the argument force arbitrary circle limits to approach labeled angular grids at the required rate. Those are gaps, not solved cases of the unrestricted conjecture.
