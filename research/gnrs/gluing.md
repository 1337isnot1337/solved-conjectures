# Gluing along edges

Use a finite tree decomposition of a connected graph. Each node has a bag of vertices. Every vertex occurs on a nonempty connected subtree and every edge has its endpoints in some bag. Assume nonempty bags, so every intersection across a tree edge is nonempty. Call these intersections adhesions. Add the missing edges inside each adhesion to each adjacent bag. The resulting graph of a bag, including its original edges, is its torso. Assume each torso is contained in a piece of the class in the [prescribed-distance claim](height.md), and each adhesion has at most two vertices.

This setup includes the sums in the [statement](README.md). Use one bag per original piece. An edge later used for a join has both endpoints together in a piece on each side, so the two trees can be linked at those pieces. Any later deletion of edges leaves the bags valid. For a bag, any original edge induced from elsewhere has both ends in an incident adhesion. Each two-point adhesion was an edge in the corresponding pieces.

Write $`d`$ for the global metric. Use length $`d(u,v)`$ on every torso edge $`uv`$. This gives exactly $`d`$ within each bag. Indeed each excursion outside that bag has endpoints in the same incident adhesion and can be shortcut without extra length. The reverse bound follows by the triangle inequality. This also shows each torso is connected.

All these graphs exclude a common complete minor depending only on the genus bound. Euler's inequality bounds the size of a complete minor in a graph on the surface, and deleting the branch set containing the extra vertex loses at most one vertex of a clique minor. Across a separation of order at most two, branch sets avoiding the separator in a clique model must all be on one side. Keep that side and the separator, completing the separator to a clique. Truncating the other branch sets preserves connectivity and adjacencies by the completion. Equivalently, successively discard leaves if the model can be kept on the remaining side, and stop if it can be kept in the leaf. This proves the assertion for the sums and permits uniform padding in $`d`$.

## A metric for pairs away from the incoming edge

Root the decomposition arbitrarily. On the root use the prescribed-distance claim with any prescribed pair. Orient cuts symmetrically by splitting their mass equally between each labeling and its complement. Suppose a child inherits a separation mass $`w`$ on the adhesion $`S=\{s,t\}`$. It is no greater than $`d(s,t)`$. Shorten that edge in the child torso to length $`w`$. All other lengths are unchanged. The new metric $`d'`$ has $`d'(s,t)=w`$ since any alternative path already cost at least $`d(s,t)`$. Apply the claim prescribing this pair. For $`w=0`$ pass to a limit from positive lengths. Each nonconstant cut has mass bounded by a distance across it, so a convergent subsequence exists and all comparisons pass to the limit. At a singleton adhesion no change or prescription is necessary.

The resulting bag metrics are at most $`d`$ and at least $`c_g d'`$. Make all symmetric cut laws have the same total mass by adding constant assignments symmetrically. On at most two vertices total mass and separation mass determine the symmetric law. Thus these laws agree on every adhesion. Sample from the root downwards, using the conditional law in each child given its intersection with the parent and sampling branches independently, after normalizing total mass. Multiply back by that mass. This gives a global cut metric $`D_0\le d`$ by the edge bound. All bag marginals are exact.

In the child,

```math
d'(x,y)\ge\min\{d(x,y),d(x,S)+d(y,S)\}.
```

Indeed a shortest simple path using the shortened edge must first reach it and then leave it. We therefore have a lower bound of $`c_g d(x,y)/8`$ unless both vertices lie within $`d(x,y)/8`$ of the adhesion. The next estimate handles that possibility without repeating a loss at every new piece.

## A metric for pairs near the incoming edge

Use the particles of [OpenAI's treewidth manuscript](audit.md), Sections 3–4. The [transport note](transport.md) describes the update and its uniform upper bound. Make updates only on the incoming adhesion of a bag, using a private copy from the parent. Initially all particles are zero. Record the sum of the symmetric threshold sweeps on the whole bag **after** the updates. The only trace an update has to preserve is on that incoming adhesion. Thus no sorting bound for an entire bag is needed.

At a non-root bag a dyadic scale $`s`$ is active if its incoming adhesion contains a distance in $`[s/2,4s]`$. At most four scales are active. The root has none. Release the reservations for scales no longer active, keep those that persist, and launch a fresh pair at each newly active scale on the current incoming adhesion $`A`$. Its two scalar functions are $`f\pm u`$ where $`f`$ is their old average. Set $`r=s/16`$. Take a fresh padded partition at scale $`r`$, with independent uniform coefficients $`U_C\in[0,1]`$ on its parts, and put

```math
u(z)=U_C\min\{d(z,A),d(z,V\setminus C),r\},\qquad z\in C .
```

This is 1-Lipschitz, vanishes on $`A`$, and is bounded by the diameter. The particle bound, conditional gluing and averaging give a cut metric $`D_1\le C d`$ for an absolute constant $`C`$.

Consider a still untreated pair in a bag and take $`s\le d(x,y)\lt2s`$. Both endpoints are within $`d(x,y)/8`$ of the incoming adhesion, so the scale is active. Let $`A`$ be the first incoming adhesion of the current consecutive run of activity. The two frozen sweeps at the current bag contribute at least $`2|u(x)-u(y)|`$. Fix $`\epsilon=c_g/100`$ with $`c_g\le1`$.

* If either point is at distance at least $`\epsilon s`$ from $`A`$, its partition part misses the other point. With probability at least $`\pi`$ the amplitude there is at least $`s\min(\epsilon,\alpha/16)`$. Integrating the independent coefficient as in the height argument gives the required lower bound for $`D_1`$.
* Otherwise pick nearest vertices $`a,b`$ of $`A`$. Their distance is between $`(1-2\epsilon)s`$ and $`(2+2\epsilon)s`$. Use the **preceding bag**, which contains $`a,b`$. It is the root or its incoming adhesion is inactive. In the latter case $`a,b`$ cannot both lie within $`s/8`$ of that preceding adhesion, since the triangle inequality would make it active. In either case $`D_0(a,b)\ge c_g s/8`$. Hence $`D_0(x,y)\ge(c_g/8-2\epsilon)s`$.

The second case matters because the perturbation on the first active adhesion vanishes there. Starting an update in a parent after recording its law would generally change that law.

We have a uniform lower bound on all co-bag pairs for $`D_0+D_1`$. Apply [transport](transport.md) with adhesion bound two. This proves the claimed edge-sum result. The same proof works whenever the pieces admit the prescribed-distance claim under all positive reweightings and the sums admit uniform padding.
