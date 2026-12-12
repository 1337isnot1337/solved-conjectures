# Exact clustered BEC with dense interfaces in bounded zones

**Status:** proved structural partial of the Bollobás–Eldridge–Catlin packing conjecture. Direct written audit, with no independent review or Lean certification. No priority claim or full resolution.

## Statement

Fix positive integers $Q,k$. For sufficiently large integer $s$ let $s+2\le L\le3s$ and let $R,B$ have order $Ls$ with $\Delta(R)\le s$. Write $V(B)=U\sqcup W$; the core $U$ has $L$ clusters of size $w=s-h$, where
```math
1000s^{2/3}\log s\le h\le s/4.
```
Partition the core clusters into zones containing at most $Q$ clusters, with no condition on the zone sizes or their frequencies. Each core vertex has at most $\eta s$ blue neighbors in other zones, and at most $k$ in any particular cluster of another zone. Here $\eta>0$ is sufficiently small in terms of $Q$.

In each core cluster, at most $\gamma w$ vertices have a blue neighbor in another cluster **of their own zone**, where $\gamma>0$ is sufficiently small in terms of $Q$. The blue edges between such active portions of clusters within a zone are arbitrary. In particular no row-degree bound, density bound between active portions, or restriction on their internal pattern is needed. Put $a=\max_{u\in U}\deg_B(u,W)$, $b=\max_{v\in W}\deg_B(v,U)$ and $D=\Delta(B[W])$. If
```math
sa+4hb+8hD+1\lt Lh,
```
then $R,B$ pack. This includes separated dense buffers with $D\le s/16$. For $L=s+2$ and actual red and blue maximum degrees both $s$, the BEC degree product is exactly $Ls+1$.

The proof also gives a reserve-free version. Use $h=0$, $w=s$, $W=\varnothing$, and replace the buffer inequality by the requirement that $R$ admit a proper equitable partition into $L$ independent classes with every red vertex having at most $5s^{2/3}$ neighbors in each class. For example the [component construction in the palette bridge](https://github.com/1337isnot1337/solved-conjectures/blob/f8f59ed076e1ada6e9d2217a47477c16490838c1/research/bec-equitable-frugal-palette-bridge.md) gives this hypothesis when all red components have order $O(s)$.

## The red reserve and the allowed layouts

When $h>0$, the [random reserve lemma](https://github.com/1337isnot1337/solved-conjectures/blob/4216c5f3ec934983599fbdef9057860a40a05e8c/research/bec-dense-sublinear-blue-buffer.md#reserve-selection) gives a red reserve $Z$ of order $Lh$ and $L$ independent core classes of size $w$. Every red vertex has at most $4h$ red neighbors in $Z$ and at most $M=5s^{2/3}$ red neighbors in any one core class. In the reserve-free case use the given classes and the same $M$.

For a pair of distinct red core classes $I,J$, call the pair costly when $e_R(I,J)>Aw$, where $A=16Q$. Every class meets at most $s/A$ costly pairs, since its total incident edge count is at most $ws$. A layout is a bijection of red classes onto blue core clusters; it is allowed if no costly pair is sent within a single zone. Such layouts exist: pack the costly-pair graph with the union of the blue zone cliques by [Sauer–Spencer](https://doi.org/10.1016/0095-8956(78)90006-0), since $2(s/A)(Q-1)<L$. Take a uniform allowed layout for the next step.

### Conditional switching bound

Suppose at most $\lfloor L/4\rfloor$ layout assignments have been fixed, and that at least one allowed layout extends them. For any particular unused class $x$ and unassigned cluster $C$, the conditional probability that $x$ goes to $C$ is at most $2/L$.

Indeed, from an allowed layout with $x$ at $C$, swap the occupant of $C$ with that of a candidate cluster $C'$. Ignore fixed clusters. At most $Q(s/A)$ choices of $C'$ belong to a zone containing a costly neighbor of $x$. At most $Q(s/A)$ choices of $C'$ have occupants that are costly neighbors of any class in the old zone of $C$. Every remaining swap is valid, including the identity if counted, since a changed within-zone pair must involve a moved class. Thus at least $L-\lfloor L/4\rfloor-2Qs/A\ge L/2$ swaps are valid and preserve the fixed assignments. From an output one recovers the input and $C'$ by swapping the occupant of $C$ with $x$; in the identity case $C'=C$. This is injective across all inputs with $x$ at $C$ and all counted choices of $C'$. Dividing by the number of layouts extending the fixed assignments proves the bound. The same assertion describes the inverse layout, since testing the inverse is testing the same class–cluster assignment.

### Weighted concentration in an allowed layout

Fix at most one initial assignment, with positive conditional probability. Consider a weighted sum $S=\sum_i u_i z_{\pi(i)}$ for the remaining layout or its inverse. Assume $0\le u_i\le\delta=M/s$, $\sum_i u_i\le1$, and $0\le z_j\le k$ with mean at most $\eta$. For any fixed $\rho>0$, if $\eta\le\rho/[8(e-1)]$, then for large $s$,
```math
\mathbb P(S\ge\rho)\le 2\exp[-\rho/(2k\delta)].
```

Set $t=1/(k\delta)$ and $F_i(j)=e^{tu_i z_j}-1$. The secant bound on the exponential over $[0,1]$ gives $F_i(j)\le(e-1)tu_i z_j$. Expand $\mathbb E e^{tS}$ as a sum over subsets of indices. For a subset of size at most $\lfloor L/4\rfloor$, every injection of its indices into weights has conditional probability at most $(2/L)^{|J|}$, by sequentially exposing its pairs. The last exposure has at most $\lfloor L/4\rfloor$ assignments already fixed, even with the initial assignment. An incompatible partial exposure has probability zero. Allowing noninjective terms in the upper bound, the contribution of each subset $J$ is at most
```math
\prod_{i\in J}\!\left(\frac2L\sum_j F_i(j)\right).
```
The sum over these subsets is at most $\exp(2(e-1)t\eta)$: bound it by the full product and use $\sum_i u_i\le1$ and at most $L$ weights. For larger subsets, use $F_i(j)\le (e-1)u_i/\delta$ pointwise. The sum over subsets of size $r$ is at most $[(e-1)/\delta]^r/r!$, by expanding the power of order $r$ of the sum of the coefficient bounds. Since $1/\delta=s^{1/3}/5$ and $r>L/4$, the sum of these terms is at most $1$ for large $s$ (use $r!\ge (r/e)^r$ and a geometric bound). Thus Markov's inequality gives the displayed tail. This proof does not assume unrestricted random layouts after forcing the costly-pair avoidance.

## Fit the dense portions inside each zone

Set $K=\lceil4QA\rceil$, $\beta=1/(16QK)$ and $\ell=\lfloor\beta w\rfloor$. Take $\gamma=\beta/2$, so the entire active blue support of a cluster can be included in an arbitrary designated subset of size $\ell$ once $s$ is large. The other slots of that cluster are not active towards other clusters of its zone.

In an allowed layout, a red class $I$ has at most $(Q-1)Aw$ incident red edges to other classes in its zone. Reject the vertices of $I$ with more than $K$ such neighbors. This rejects at most $w/4$ vertices. Walk through the classes of that zone and mark $\ell$ of the unrejected vertices in each class, avoiding all neighbors of previously marked vertices from that zone. Each previously marked vertex has at most $K$ neighbors across the zone, so at most $Q\ell K\le w/16$ vertices can be blocked in a class this way. There are more than $\ell$ eligible vertices, and the union of marked sets in a zone is independent because each class was already independent internally. Use independent uniform bijections from marked vertices to designated slots and from the unmarked vertices to the other slots, separately in each cluster. A red edge cannot collide with a blue edge inside a cluster. Nor can it collide with a blue edge between clusters in the same zone, because both blue endpoints in that case are designated slots.

## Control the edges between zones

The random choice of allowed layout can make all the usual endpoint loads small before the marked sets are chosen. Set $\rho=\beta^2/1024$ and take $\eta\le\rho/[8(e-1)]$. For a blue slot $y$ in cluster $C$, condition on red class $I$ being paired with $C$. Use coefficients $e_R(I,J)/(ws)$ on other red classes and weights $\deg_B(y,D')$ on other clusters $D'$, counting blue edges only to different zones. Their coefficient sum is at most one, each coefficient is at most $M/s$, and the blue weights are at most $k$ with mean at most $\eta s/(L-1)\le\eta$. For a red vertex $x$ in class $I$, condition on the paired cluster $C$. Use coefficients $\deg_R(x,J)/s$ and weights $e_B(C,D')/w$, again zeroing out same-zone blue edges. They obey the same bounds. These are precisely the tests in the preceding concentration lemma. Tests with impossible initial assignments need not be considered. There are at most $2L^2w=O(s^3)$ tests; the uniform exponential tail and union bound give one allowed layout with all weighted sums at most $\rho$.

For the edge-collision events, first count all possible assignments at those endpoints as if the cluster bijections were unsplit, with event weight $1/w^2$. The resulting total weight is the tested sum times $s/w$. Splitting the clusters only deletes some potential canonical events; any that survive have probability at most $1/\ell^2$ since $\ell$ is the smaller block size. Thus every endpoint probability sum is at most $(s/w)(w/\ell)^2\rho\le (16/(3\beta^2))\rho=1/192$. This bound is valid for every way of choosing the marked sets with the proved independence property. A surviving event spans two clusters in different zones, so its two specified assignments do use independent block permutations. By the [Lu–Székely canonical lopsided dependency graph](https://doi.org/10.37236/981), at most four endpoint contributions bound its neighborhood probability sum. Taking $x_E=2\mathbb P(E)$ gives the asymmetric local lemma: $\prod_F(1-x_F)\ge 1-\sum_F x_F\ge1-8/192>1/2$. This packs the core. If there is a reserve, the [two-row list switch](https://github.com/1337isnot1337/solved-conjectures/blob/4216c5f3ec934983599fbdef9057860a40a05e8c/research/bec-dense-sublinear-blue-buffer.md#buffer-packing) then extends the fixed core packing under the stated inequality. No smoothness was required inside the reserve or in the attached cut.

## Two extensions: a heavy quotient graph and an average buffer cut

**Replace zones by a heavy quotient graph.** Instead of partitioning the clusters into zones, let $H$ be any graph on the $L$ cluster labels with maximum degree at most $Q$. For each core cluster, require that at most $\gamma w$ vertices have a blue neighbor in any cluster joined to it by an edge of $H$, counted over the union of those neighbors' supports. Interfaces on edges of $H$ are otherwise arbitrary. Off $H$, keep the earlier interzone assumptions: at most $\eta s$ such blue neighbors per vertex in total, and at most $k$ in any one other cluster. Both the reserve and reserve-free conclusions still hold. In particular the heavy quotient itself can be connected or have large treewidth. The zone statement is the union-of-cliques instance.

To see this, pack the costly-pair graph with $H$ rather than with the zone cliques; $2(s/A)Q<L$. In the conditional switch, a cluster $C'$ is excluded if it has an $H$-neighbor whose assigned red class is costly to $x$, or if its own class is costly to a class assigned to an $H$-neighbor of $C$. The counts are at most $Q(s/A)$ in either direction. If $C,C'$ are adjacent in $H$, their unordered red pair is unchanged under the swap; counting it among the exclusions causes no problem. For the marked sets, each class has at most $QAw$ red edges to classes at its neighboring labels in $H$. Reject vertices with more than $K$ neighbors in those classes and choose marked vertices in any cluster order, avoiding only previously marked sets at neighboring labels. At most $Q$ previously marked sets matter; each marked vertex has at most $K$ neighbors over *all* of its own neighboring labels, so the same $Q\ell K$ bound holds. Finally put zero weight on every interface in $H$ when performing the core endpoint tests. No other change is needed.

**Replace the pointwise attachment-width bound by an average bound.** In either version with $h>0$, put $\alpha=\beta/65536$. One may replace the switch inequality by
```math
e_B(U,W)\le\alpha |U|h,\qquad \max(a,b,D)\le\alpha s.
```
In particular the maximum core attachment can be proportional to $s$, even when $h=o(s)$. As in the [dense-buffer joint argument](https://github.com/1337isnot1337/solved-conjectures/blob/4216c5f3ec934983599fbdef9057860a40a05e8c/research/bec-dense-sublinear-blue-buffer.md#extension-average-attachment-instead-of-a-maximum-core-side-bound), add a layout test for every red buffer vertex $z$. Put $c(C)=e_B(C,W)/w$ and test coefficients $\deg_R(z,I)/s$ against blue weights $c(C)/(\alpha s)$. Those weights lie in $[0,1]$ and have mean at most $h/s$, so the conditioned concentration proof applies with $k=1$ and threshold $`\rho_*=\beta h/(512\alpha s)=128h/s`$. Its failure probability is at most $2\exp[-64h/M]$, small enough for a union bound over these tests and the preceding core tests. This gives
```math
\frac{1}{Lh}\sum_I\deg_R(z,I)c(C(I))\le\frac{\beta s}{512L}.
```
Now choose the split core bijections and the buffer bijection jointly, independently before any conditioning. A cross collision uses one assignment in the core rather than two; its probability increases by at most $w/\ell\le2/\beta$ relative to the unsplit count, and some candidate events may disappear. The displayed bound thus caps the cross load at a red buffer vertex by $1/256$. At either core endpoint it is at most $(2/\beta)4ha/(Lh)\le8\alpha/\beta$; at a blue buffer slot replace $a$ by $b$ and obtain the same cap. Internal reserve load is at most $4hD/(Lh-1)\le5\alpha$, while internal core load is at most $1/192$. Their sums stay below $1/16$ at every endpoint. The canonical local lemma therefore packs everything simultaneously; the two-row switch is not used in this version.

## Direct audit and source limits

The shape of the heavy interfaces was used only to bound the number of active slots in each class, not the blue degrees on those slots. The allowed-layout condition is based on red **edge totals**, not maximum pair degrees. It is precisely what gives the low-degree red vertices needed for the marked sets. Cross-zone load control comes from switching within the set of allowed bijections, so the proof does not need red classes to be reallocated uniformly after the within-zone grouping. The proof allows a single exceptional zone size or arbitrary mixtures of sizes. The earlier [macroscopic dense-zone theorem](https://github.com/1337isnot1337/solved-conjectures/blob/9e42e2b68/research/bec-dense-blue-zones-growing-red-chromatic.md) used designated large independent red colors for dense zones; that is not required here, although the present zones have bounded size and their active supports are small.

The official arXiv records for [Kim–Liu](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang](https://arxiv.org/abs/2612.05794v1) were refreshed on 12 December 2026. Their bounded-degree exact theorems concern an actual graph maximum degree, not zone size; Kim–Liu's general theorem is asymptotic with slack. The exact growing-degree statement here is not a consequence of those theorems. See the [prior source review](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044) for Kun's announced large-order general statement, which would subsume this case if established. Priority remains unclaimed.
