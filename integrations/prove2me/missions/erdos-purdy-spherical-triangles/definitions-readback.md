# D1 — Definitions in English

A site is a point of real Euclidean three-space. Distance is the ordinary Euclidean distance between two points.

For a finite set $`P`$ of sites and real numbers $`a,b,c`$, $`\mathop{\mathrm{triangleCount}}(P,a,b,c)`$ is the number of three-element subsets $`T`$ of $`P`$ whose elements can be labeled $`x,y,z`$ in some order so that for a single real $`t>0`$,
```math
  \|x-y\|=ta,\qquad \|y-z\|=tb,\qquad \|z-x\|=tc.
```
The three points must be pairwise distinct. The labeling and scale may be chosen separately for each subset. Each qualifying subset contributes one to the count, however many labelings work.

The definition accepts any real triple and any finite point set. It imposes no sphere condition or separate noncollinearity test. A nonpositive entry precludes a match, while collinear triples can qualify when their distances satisfy the displayed equations.
