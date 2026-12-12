# BEC packing at linear blue external degree with one unbalanced red color

**Status.** Proved structural partial, author-audited here, not independent review or Lean verification. Not a resolution of the Bollobás–Eldridge–Catlin conjecture and no priority claim.

**Theorem.** Fix $\gamma>0$. For sufficiently large $s$ and $L\ge s+2$, let $R,B$ have order $Ls$. Assume $\Delta(R)\le s$, and assume $R$ has a proper coloring in which all but at most one nonempty color class have size at least $\gamma s^2$. Assume $B$ has a partition into $s$-vertex clusters with at most $\eta s$ external neighbors per vertex for some sufficiently small fixed $\eta=\eta(\gamma)>0$. Then $R$ and $B$ pack. In particular this holds for **every bipartite red graph of maximum degree at most $s$**, since its larger shore has size at least $Ls/2$. This does not impose a quotient restriction, blue interface size restriction, or any divisibility or parity condition beyond the cluster partition. At $L=s+2$ and both actual maxima $s$, the BEC product is exactly $Ls+1$.

This extends the [all-macroscopic-pools theorem](LINEAR-EXTERNAL-DEGREE.md) and its block-scale local-lemma method. The key change is to keep a potentially much smaller pure color as **one unbounded-size block** rather than insist that all small blocks have size exactly $s$.

## An independent block partition with a sparse small-block subgraph

As in the predecessor, take $0<\gamma\le1$, $\eta\le1/4$ and, by [Sauer–Spencer](https://doi.org/10.1016/0095-8956(78)90006-0), assume $L\le3s$. There are at most $k_0=\lceil3/\gamma\rceil+1$ original nonempty colors. If all are macroscopic, use the predecessor theorem. Otherwise let $C$ be the exceptional color and process its remainder first. The other colors are called large.

- If $|C|$ is divisible by $s$, reserve all of $C$ as a pure small block and choose any large color as a reserve.
- If $0<r=|C|<s$, take $X=C$. Across the large colors the number of vertices avoiding every vertex of $X$ is at least $Ls-r-rs$. Writing $t=s-r$, this is at least $(t+2)s-r\ge ts$. One of at most $k_0$ large colors contains at least $ts/k_0$ such vertices, enough to choose $t$ independent padding vertices $Y$ for large $s$. Use this same large color as reserve for later steps. The exceptional group $X\cup Y$ is an independent $s$-set; no pure small block remains.
- Otherwise, $|C|\ge s$ and $0<r=|C|\bmod s<s$. From an arbitrary large reserve $A$ and a uniform $r$-subset $X$ of $C$, we obtain a safe subset of $A$ of size $\Omega_\gamma(s^2)$ avoiding $X$. To see this, the sum of degrees from $A$ into $C$ is at most $|C|s$, so at least half of $A$ has degree $a\le 2|C|/(\gamma s)$ into $C$. For each such vertex the avoidance probability is
```math
\frac{(\lvert C\rvert-r)_a}{(\lvert C\rvert)_a}.
```
The falling factorial for $a=0$ is one. For large $s$, $a\le |C|/4$ and $r\le |C|/2$. Each factor is at least $1-r/(|C|-a+1)$. The ratio inside is at most $2/3$, and its product with $a$ is bounded solely in terms of $\gamma$. Since $\log(1-x)\ge-3x$ for $0\le x\le2/3$, each avoidance probability has a positive lower bound depending only on $\gamma$. Averaging proves the safe-set claim. Keep $C\setminus X$ as a pure small block of size $m$ divisible by $s$. A uniform padding set $Y$ of size $s-r$ from the safe set has expected $O_\gamma(m)$ red edges to that pure block: its inclusion fraction is $O_\gamma(1/s)$ and the whole safe set sends at most $sm$ edges there. Fix a $Y$ meeting this bound. The padded group $X\cup Y$ is independent and sends only those edges of $Y$ to the pure block.

After the first step at most $s$ reserve vertices were used. Now apply the predecessor's greedy padding construction to every nonreserve large color. Use the already fixed exceptional padded group, if any, and the pure small block, if any, as additional targets in its Markov bounds. More explicitly, a target of size $m_J$ sends at most $sm_J$ total edges into any pool. When sampling a remainder from a large color, inclusion probability is at most $1/(\gamma s)$, so the expected edge count to a target is at most $m_J/\gamma$. When sampling padding from a fixed positive-fraction safe set in the reserve, inclusion probability is also $O_\gamma(1/s)$, so its expectation to that target is $O_\gamma(m_J)$. There are at most $k_0+1$ simultaneous targets. The same truncated-expectation argument as in the predecessor (choose the Markov constant large compared with the lower bound on the safe-reserve fraction) gives a first sample with large safe reserve and a second sample meeting every target bound. The reserve still has size at least $(\gamma/2)s^2$ throughout.

All remaining large colors have size at least $(\gamma/2)s^2$ and are divisible by $s$; the reserve is divisible by subtracting all other block sizes from $Ls$. The only other blocks are the one possible pure small block and the padded groups. There exists $K=K(\gamma)$ such that for any distinct pair of these small blocks of sizes $m_I,m_J$,
```math
e_R(I,J)\le K m_I m_J/s.
```
In fact the two-group bound is $O_\gamma(s)$ for two padded groups, or $O_\gamma(m)$ for the pure block of size $m$ and a padded group. There are never two pure small blocks.

## Choose blue blocks and lift

Assign the small red blocks disjoint, uniformly random sets of blue clusters of the matching size in clusters. Assign all other clusters arbitrarily in unions matching the large red blocks. Write $d$ for the maximum blue external degree. If $m_I=sa_I$ and $m_J=sa_J$, then each blue external edge has probability $2a_Ia_J/[L(L-1)]$ to go between the two specified blocks. Since there are at most $Lsd/2$ such blue edges,
```math
\mathbb E e_B(I,J)\le \frac{sd a_I a_J}{L-1}\le \frac{d m_I m_J}{s^2}.
```
The number of small block pairs is bounded in terms of $\gamma$. Markov and a union bound give some assignment with $e_B(I,J)\le K' d m_I m_J/s^2$ for every small pair, for a constant $K'(\gamma)$. If $d=0$, all such inequalities hold automatically.

Use independent uniform block bijections and the predecessor's asymmetric permutation local lemma. For a red vertex in block $I$, the weighted incidence sum is the sum over $J$ of its red degree into $J$ times $e_B(I,J)/(m_I m_J)$. If either block is large, the blue ratio is at most $d/\max(m_I,m_J)\le 2d/(\gamma s^2)$ because every blue vertex has at most $d$ edges outside its own block. If both are small, use $K'd/s^2$. The red degree cap $s$ bounds the total by $\max(2/\gamma,K')d/s$.

For a blue slot in block $I$, sum $e_R(I,J)/(m_I m_J)$ over its blue edges to other blocks. The ratio is at most $2/(\gamma s)$ if at least one block is large, by $e_R(I,J)\le s\min(m_I,m_J)$; otherwise it is at most $K/s$. There are at most $d$ such slot edges, so its total is at most $\max(2/\gamma,K)d/s$. Choosing $\eta$ sufficiently small that each of these two constants times $\eta$ is at most $1/16$ gives total neighbor probability at most $1/4$ for every canonical event, since it has four endpoints. The identical choice $x_E=2p_E$ in the predecessor's [lopsided local-lemma argument](https://doi.org/10.37236/981) applies. There are no internal red edges in the blocks, proving the packing.

## Audit and source boundaries

The exceptional class of size below $s$ is processed before any large remainder is drawn: it needs the entire red order minus its own closed neighborhood for the reserve choice. The large-but-unbalanced class does not require a maximum per-vertex bound into the exceptional color: the mean bound gives a positive safe fraction. Markov uses total red edge weights into each target, and all blue sets chosen for small blocks are disjoint. Large blocks are unions of clusters, so their external degree cannot increase. This is a written author audit only.

The [Csaba theorem](https://doi.org/10.1017/S0963548307008395) is for bounded actual bipartite degree. [Allen–Böttcher–Skokan–Sudakov v2, Theorem 1](https://arxiv.org/html/2607.17808v2) has degree at most $0.001 n^{1/5}$; the exact equal-cap regime here has order about $s^2$ and permits a bipartite graph of degree $s$. [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) and [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) are exact for a bounded actual graph maximum degree and Kim–Liu are asymptotic in general. The forthcoming Kang–Kim bounded-chromatic manuscript cited there was not located, so no claim about its eventual scope is made. The full exact conjecture remains unresolved by the material examined; the qualifier concerning Kun's announcement in the predecessor applies here.
