# Frugal red reserve classes for dense blue buffers

**Status:** Written structural partial for the ordinary Bollobás–Eldridge–Catlin conjecture. This stays on research pending integration and review. No unrestricted proof, independent review, Lean verification, or priority claim.

Let red and blue be graphs on $n=Ls$ vertices. Use the assumptions of the [dense-interior buffer theorem](https://github.com/1337isnot1337/solved-conjectures/blob/8b3e8c14a62753aca2d12159acdb1f18ff274d49/research/bec-clustered-blue-buffer-dense-interiors.md) on the smooth core, with $s+2\le L\le4s$, red maximum degree at most $s$, and a buffer of size $N=Lh$. As there, $T$ bounds the number of reserve neighbors of **every** red vertex, including those assigned to the core. Write $W_1,\ldots,W_M$ for the balanced blue buffer clusters of minimum size $q$. Let $b$ be the largest blue degree from a buffer vertex to the core, and $d$ its largest degree to other buffer clusters, maximized over all buffer vertices. Define $`d_*`$ as the maximum number of blue neighbors a buffer vertex has in any **one other** buffer cluster. Let $`a_*`$ bound the number of blue neighbors of a single core slot in any single buffer cluster; let $`\alpha_*`$ bound the mean of this number over every core cluster, separately for each target buffer cluster.

Partition the indices of the blue buffer clusters into nonempty groups $I_1,\ldots,I_K$. Let $r_\ell$ be the number of indices in $I_\ell$ and $N_\ell$ the sum of the sizes of its blue clusters. Suppose an integer $t\ge0$ satisfies
~~~math
r_\ell\ge t+1,\qquad (e-1)T N_\ell/N+6\log s\le t
\qquad(1\le\ell\le K).
~~~
Then a sufficient condition for packing is
~~~math
2s\alpha_*+6a_*\log s+T d_*+t(b+d)\lt q.
~~~
The blue degree inside each buffer cluster is unrestricted by this condition. Compared with the previous bound, $Td$ changes to $`Td_*`$ in the forward count and $T(b+d)$ to $t(b+d)$ in the reverse count. The price is more buffer classes than the minimum needed to guarantee an equitable red coloring.

## Uniform partition and equitable refinement

First use the preceding theorem's construction up through its fixed core packing. In particular choose the red reserve $Z$ of size $N$ with at most $T$ reserve neighbors at every red vertex, and a core packing $f$ such that for every $z\in Z$ and every buffer block $W_j$,
~~~math
\sum_{v\in N_R(z)\setminus Z}\lvert N_B(f(v))\cap W_j\rvert
\le 2s\alpha_*+6a_*\log s.
~~~
This simultaneous bound is available before any allocation of reserve vertices to buffer clusters.

Uniformly partition $Z$ into ordered subsets $Y_\ell$ of sizes $N_\ell$. For any red vertex $v$, inside or outside $Z$, put $S=N_R(v)\cap Z$. For every $J\subseteq S$, the probability $J\subseteq Y_\ell$ is at most $(N_\ell/N)^{|J|}$, by sampling without replacement (and zero if $|J|>N_\ell$). Expand $`\prod_{u\in S}(1+(e-1)\mathbf 1_{\{u\in Y_\ell\}})`$ to obtain
~~~math
\mathbb E\exp(\lvert S\cap Y_\ell\rvert)
\le (1+(e-1)N_\ell/N)^{\lvert S\rvert}
\le \exp((e-1)TN_\ell/N).
~~~
Thus the probability that this neighborhood has more than $t$ members in a specified $Y_\ell$ is at most $s^{-6}$. The union bound applies to all $nK\le n^2\le16s^4$ pairs; for sufficiently large $s$ choose a partition where all pass. No independence of different pairs is needed. The maximum degree inside each $Y_\ell$ is then at most $t$. Apply [Hajnal–Szemerédi](https://doi.org/10.1017/S0963548307008619) inside each $Y_\ell$ using $r_\ell$ colors. Its balanced class sizes match those of the corresponding $W_j$, since each is $q$ or $q+1$ and their sum is $N_\ell$. Denote the corresponding independent red classes by $Z_j$. Every red vertex has at most $t$ neighbors in any $Z_j$, since $Z_j$ is a subset of one $Y_\ell$. This also controls red vertices already assigned to core slots.

## Reverse-walk improvement

Use an arbitrary initial bijection from each $Z_j$ onto $W_j$ and keep the core fixed. Each collision has a buffer endpoint since the core packs, and no collision lies wholly within a buffer block since red classes are independent. Fix a red endpoint $z\in Z_j$ of a collision at blue slot $x$ in $W_j$. Swapping $z$ with another member of $Z_j$ can create a collision only in one of two ways:

- The new slot for $z$ has a blue edge to the image of a red neighbor of $z$. Core images exclude at most $`2s\alpha_*+6a_*\log s`$ slots. At most $T$ reserve neighbors lie in other blocks, and each excludes at most $`d_*`$ slots of $W_j$.
- The new preimage of $x$ has a red edge to the preimage of a blue neighbor of $x$. Blue neighbors inside $W_j$ create no restriction by independence of $Z_j$; each of the at most $b+d$ other blue neighbors excludes at most $t$ red sources in $Z_j$.

The pair being exchanged is not a red edge. These counts include the identity (the original collision makes it forbidden), so a strict sum below $q$ gives a genuine swap. It removes at least the incident collision and adds none. All bounds persist because class membership, core images, and the blue graph are unchanged. Repeating decreases the number of collisions to zero.

## Regime where the change matters

Suppose $h$ is on the small-width scale of the uniform-reserve theorem, so $T/h\to1$, $T/\log s\to\infty$, and $T/s\to0$. For example take $h$ to be a sufficiently large constant times $\sqrt{s}\log s$, with fixed interface cap in that theorem. Take $4T\le M\le5T$, divide the indices into $K=\lfloor T/(12\log s)\rfloor$ groups with counts differing by at most one, and put $t=\lceil3T/K\rceil$. For large $s$, $q\ge s/6$ by $L\ge s+2$ and $T/h\to1$. Also $r_\ell\ge4T/K-1\ge t+1$. Since $N\ge Mq$ and $N_\ell\le(M/K+1)(q+1)$, the ratio $KN_\ell/N$ is at most $(1+K/M)(1+1/q)\le 1.1$ for large $s$. Hence $(e-1)TN_\ell/N+6\log s\le(1.1(e-1)+1/2)T/K\lt 3T/K$. Finally $t\le72\log s+1$.

Thus, for example, the new bound applies when $`\alpha_*\le1/100`$, $`a_*\le s/(1000\log s)`$, $`d_*`$ is fixed, and $b+d\le s/(1000\log s)$. These give a sum of at most $(0.098+o(1))s$, below $q$. The previous certificate could charge a quantity much larger than $s$ when $b$ has order $s/\log s$ and $T$ has order $\sqrt{s}\log s$. This gain is in a structural regime of the ordinary problem, permitting blue buffer cliques of order $s$ even with heavier attachment. It does not supply the requisite smooth core for arbitrary blue graphs.

## Attribution and checks

Frugal coloring is established terminology from Hind–Molloy–Reed; see [Molloy–Reed, *Asymptotically optimal frugal colouring*](https://www.sciencedirect.com/science/article/pii/S0095895609000628). That result concerns frugality and the number of colors in a single graph, not the prescribed balanced buffer blocks and control of neighbors of vertices outside the reserve used here. The two-stage sampling and equitable refinement reuse the method of the [earlier equitable-frugal palette bridge](https://github.com/1337isnot1337/solved-conjectures/blob/b3dcf662746d13ab8b2255107199ef7dfd29af55/research/bec-equitable-frugal-palette-bridge.md#palette-from-sublinear-red-slack). That bridge requires global red degree slack for general red graphs and colors the whole graph. Here the method colors only the smaller reserve, takes compatible balanced block sizes, and feeds its logarithmic per-class bound into the reverse swap count. No new general equitable-coloring theorem is claimed. The two-walk gluing and conditioned core bound are inherited from the preceding repository notes. The author-side audit checked that the core constraint is simultaneous, the random partition is valid for outside as well as inside vertices, the exact size multisets agree, and the swaps preserve all hypotheses. No originality of the general partition trick is claimed.

Rechecked [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1), which proves the fixed-slack asymptotic result and exactness when one maximum degree is fixed, and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1), which also establishes the bounded-degree exact range. Kim–Liu note Kun's earlier large-order exact announcement, for which no written proof was identified in the campaign's search. Neither cited paper's stated theorems gives this structural certificate with both degrees growing at exact threshold. No exclusion of unpublished or differently formulated prior work is claimed.
