# Exact clustered BEC with a sublinear separated blue buffer

**Status.** Proved restricted structural partial of the Bollobás–Eldridge–Catlin conjecture. Direct written author audit only. No independent review, Lean verification, or priority claim.

**Theorem.** Fix an integer $k\ge1$. For sufficiently large $s$ and $L\ge s+2$, let $R,B$ have order $Ls$ with $\Delta(R)\le s$. Write $V(B)=U\sqcup W$ with **no blue edges between $U,W$**. Suppose $U$ has $L$ clusters of the same size $w=s-h$, with
```math
1000\sqrt{s}\,(\log s)^{3/2}\le h\le s/4.
```
Thus $|W|=Lh$. Suppose the external degree in the cluster partition of $B[U]$ is at most $\eta s$ for a sufficiently small fixed positive $\eta$, and a vertex of $U$ has at most $k$ neighbors in any particular other cluster. Suppose further that $2s\Delta(B[W])<Lh$. Then $R,B$ pack. In particular $W$ may consist of isolated blue vertices, of a vanishing fraction of the total order when $h=o(s)$. There is **no slack on the red degree cap $s$**, no red chromatic assumption, and no red components condition. For $L=s+2$ one can have actual red and blue maxima both $s$, attaining the exact product. The smoothness condition is required only on the clustered part, not within $W$.

This is a different use of the random grouping in the [equitable-frugal palette bridge](https://github.com/1337isnot1337/solved-conjectures/blob/f8f59ed076e1ada6e9d2217a47477c16490838c1/research/bec-equitable-frugal-palette-bridge.md). Instead of requiring sublinear red degree slack, produce slightly more colors in each temporary group and send the remaining vertices to a blue part separated from the core.

## Find a nearly full independent red core

Write $d$ for the external degree of $B[U]$. Take $\eta\le1/4$. If $L>3s$, then $2s\Delta(B[U])\le 2s(s-1+d)<Ls$ and $2s\Delta(B[W])<Lh\le Ls$; the full graph packs by [Sauer–Spencer](https://doi.org/10.1016/0095-8956(78)90006-0). Assume $L\le3s$.

Let $p=\lceil(\log s)^2\rceil$ and choose $q_1,\ldots,q_p$ summing to $L$, differing by at most one. They lie between $s/(2p)$ and $4s/p$ for large $s$. Partition the red vertex set uniformly into corresponding groups of orders $sq_i$. For a red vertex $u$ and group $i$, its number of neighbors in that group has mean at most $sq_i/L\le q_i$. Let $b=\lceil100\sqrt{s\log s/p}\rceil$. The hypergeometric upper tail at $q_i+b$ is at most $\exp(-b^2/(2(q_i+b)))$ by the moment calculation in the [palette proof](https://github.com/1337isnot1337/solved-conjectures/blob/f8f59ed076e1ada6e9d2217a47477c16490838c1/research/bec-equitable-frugal-palette-bridge.md#palette-from-sublinear-red-slack). It is at most $s^{-10}$ for large $s$. A union bound over all red vertices and groups gives a partition in which every red vertex has at most $q_i+b$ neighbors in each group $i$, whether or not the vertex lies there.

Apply [Hajnal–Szemerédi](https://doi.org/10.1017/S0963548307008619) inside group $i$ with $q_i+b+1$ colors. Every color has at least $\lfloor s q_i/(q_i+b+1)\rfloor$ vertices. Its deficit below $s$ is at most $s(b+1)/q_i+1\le2p(b+1)+1\le h$ for large $s$. Keep any $q_i$ of these independent color classes and trim each to size exactly $w=s-h$. Do not use the other labels. Altogether there are $L$ independent retained sets, each of size $w$. The remaining red set $Z$ has exactly $Lh$ vertices, regardless of rounding. Since each retained set lies in one temporary group, every red vertex has at most $\max_i(q_i+b)=O(s/(\log s)^2)$ neighbors in any retained set. Denote this frugality bound by $t$.

## Pack the clustered core

Randomly assign the independent red sets of size $w$ to the blue clusters of $U$. Then use independent uniform slot bijections inside the pairs. The [weighted sampling lemma](https://github.com/1337isnot1337/solved-conjectures/blob/1a768d00054bc3cf251bc7225f0c8ce83147790d/research/bec-mesoscopic-red-colors-smooth-blue-interfaces.md#a-weighted-sampling-bound) applies to the layout exactly as in the all-small-block palette bridge, with a normalization factor $s/w$ because the actual red degree cap is $s$ rather than $w$. Here are the counts to make that factor explicit.

For a fixed blue slot $a$ and candidate red source class $I$, the coefficients for other classes $J$ are $e_R(I,J)/(ws)$. They sum to at most one, since the red core class has $w$ vertices of red degree at most $s$, and their individual maximum is at most $t/s$. The blue weights are the numbers of external blue neighbors of $a$ in the blue clusters, each at most $k$ and with mean at most $d/L\le\eta$. The weighted sum times $s/w$ is exactly the canonical event-probability sum at $a$ if paired to $I$.

For a fixed red vertex $u$ in core class $I$, condition on the blue cluster $C$ paired to it. Use coefficients $\deg_R(u,J)/s$ (sum at most one and each at most $t/s$) and weights $e_B(C,D)/w$ on the other blue clusters $D$. These weights are at most $k$ with mean at most $d/(L-1)\le\eta$. The weighted sum times $s/w$ is the event-probability sum at $u$. The estimates are uniform in the conditioned cluster.

Take the target weighted-sum threshold $\rho=1/128$ and take $(e-1)\eta<\rho/2$. The weighted sampling bound gives tail $\exp(-\Omega((\log s)^2))$ in each of the $O(s^3)$ tests. Thus all hold in some fixed layout. Since $s/w\le4/3$, every endpoint weight is at most $1/96$. An event has at most four endpoints in the [canonical lopsided dependency graph](https://doi.org/10.37236/981), so its neighbor probability sum is less than $1/4$; the asymmetric local lemma with parameters $x_E=2p_E$ yields a packing of $R-Z$ with $B[U]$.

## Pack the separated buffer

The pair $R[Z],B[W]$ has the same order $Lh$, and $2\Delta(R[Z])\Delta(B[W])\le 2s\Delta(B[W])<Lh$. Pack it by Sauer–Spencer, independently of the core. Combining the two bijections yields a packing because all red edges between the two regions map to blue nonedges. No restriction on which red edges are sent across this cut is needed.

## Direct audit and source boundaries

The discarded excess color classes are not themselves required to be independent as a union and are not forced into specific clusters. The separate Sauer–Spencer application handles their induced red edges. Conversely the frugality control is maintained while trimming because every retained class is a subset of one temporary group. All exact sizes use the original order $Ls$; the actual core normalization is $w$ and the overall red bound stays $s$. The absence of blue edges across the buffer cut is essential to the last gluing step.

[Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) and [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) state exact results with one fixed actual maximum-degree cap; Kim–Liu also give general asymptotic packing with fixed slack. The present buffer can occupy a vanishing fraction of the order. Neither theorem implies its exact zero-slack growing-degree scope. Earlier source qualifications on Kun's announcement and Ishihara's strict inequality appear in [issue #156](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044). No priority claim.

## Extension: the blue buffer can be sparsely attached

The complete separation can be replaced by the following condition. Keep the hypotheses on $B[U]$, the sizes and the red cap, and let $a$ be the maximum number of neighbors a blue core vertex has in $W$, $b$ the maximum number of neighbors a blue buffer vertex has in $U$, and $D=\Delta(B[W])$. It suffices that
```math
s\bigl(\max(a,b)+D\bigr)\le (Lh-1)/16.
```
Thus for $L$ comparable to $s$, buffer vertices and core vertices may have cross degrees of order $h$. This permits the entire blue graph to be connected.

For $L>3s$, this load condition gives $D+b\le Lh/(16s)\le L/64$ in $W$, while $U$ has degree at most $s-1+\eta s+L/64$. In either case $2s\Delta(B)<Ls$ for $\eta\le1/4$, so Sauer–Spencer applies as before. Otherwise first build and pack the core exactly as above, ignoring all edges to the unplaced buffer region. Let $N=Lh$ and fix the resulting core bijection.

For each unplaced red vertex $z$, forbid a blue buffer slot $w$ if some red core neighbor of $z$ is already mapped to a blue core neighbor of $w$. There are at most $sa$ forbidden slots in any red row and at most $sb$ forbidden red vertices in any blue column. The row count follows by summing the at most $a$ buffer neighbors of the images of the at most $s$ red core neighbors. For the column count, each of the at most $b$ blue core neighbors has a fixed red preimage with at most $s$ red neighbors. This accounts for all cross conflicts, even if the core packing depended on the red grouping.

Choose a uniform bijection on the buffer. Include forbidden single-assignment bad events of probability $1/N$ and double-assignment collision events inside the buffer of probability $1/(N(N-1))$. Their lopsided dependency graph joins events sharing an unfixed red vertex or a blue slot, by the same [canonical-injection lemma](https://doi.org/10.37236/981) (equivalently by releasing the specified partial matching). For a given red vertex the number of double events is at most $s(2|E(B[W])|)\le sND$, and for a blue slot it is at most $D(2|E(R[Z])|)\le DN s$. Thus every endpoint probability weight is bounded by $s\max(a,b)/N+sD/(N-1)\le1/16$. An event has at most four endpoints, so its adjacent probability weight is at most $1/4$. The same asymmetric local lemma with $x_E=2p_E$ gives a bijection that avoids all forbidden assignments and all internal collisions. Combine with the fixed core bijection. There is no probabilistic independence assumption between the forbidden-list construction and core packing.

The load condition for this attached extension is stronger than the disconnected-buffer degree criterion of the parent theorem; both statements are retained.

See [frugal leftover selection](FRUGAL-BUFFER.md) and [a uniform reserve with linear buffer degree](UNIFORM-RED-RESERVE.md) for stronger attachment regimes.
