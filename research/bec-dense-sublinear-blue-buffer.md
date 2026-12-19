# Exact clustered BEC with a dense sublinear buffer

**Status:** proved structural partial of the Bollobás–Eldridge–Catlin (BEC) packing conjecture. Direct written audit only. No independent review, Lean certification, or priority claim. This is not a resolution of BEC.

**Theorem.** Fix a positive integer $k$. For sufficiently large $s$ let $s+2\le L\le 3s$ and let $R,B$ be graphs on $Ls$ vertices with $\Delta(R)\le s$. Write the blue vertex set as $U\sqcup W$, with $U$ partitioned into $L$ clusters of size $w=s-h$, where
```math
1000s^{2/3}\log s\le h\le s/4.
```
The maximum blue degree *from a core vertex to other core clusters* is at most $\eta s$, for a sufficiently small fixed $\eta>0$. A core vertex has at most $k$ blue neighbors in any particular other core cluster. Let $a$ be the maximum blue degree from $U$ to $W$, $b$ the maximum blue degree from $W$ to $U$, and $D=\Delta(B[W])$. Then a sufficient condition for packing is
```math
sa+4hb+8hD+1\lt Lh.
```
For instance, $a\le h/4$, $b\le s/32$ and $D\le s/16$ suffice. For $h$ of order $s^{2/3}\log s$ the buffer is a vanishing fraction of the order, but its internal maximum degree can grow linearly in $s$, or it can contain cliques of order linear in $s$. The [previous buffer argument](https://github.com/1337isnot1337/solved-conjectures/blob/592d72c8cd27e86cc048d18f64b3eeb1e642bd03/research/bec-separated-sublinear-blue-buffer.md) only permits $D=O(h)$ at comparable $L,s$. Neither proof needs red degree slack or a red chromatic bound. When $L=s+2$ and both actual maxima are $s$, the BEC product is $(s+1)^2=Ls+1$.

## Reserve selection

Let $p=\lceil s^{1/3}\rceil$. Choose integers $q_1,\ldots,q_p$ summing to $L$ and differing by at most one. For large $s$ each lies between $s/(2p)$ and $4s/p$. Take a uniformly random ordered partition of the red vertices into groups of size $s q_i$. For every red vertex $v$ and group $i$, the number of its neighbors in the group is hypergeometric of mean at most $q_i$. Put $c=\lceil100\sqrt{(s/p)\log s}\rceil$. At threshold $q_i+c$, the probability of an excess is at most $\exp[-c^2/(2(q_i+c))]$, by the [same hypergeometric moment bound](https://github.com/1337isnot1337/solved-conjectures/blob/f8f59ed076e1ada6e9d2217a47477c16490838c1/research/bec-equitable-frugal-palette-bridge.md#palette-from-sublinear-red-slack). This is below $s^{-10}$ for sufficiently large $s$; there are at most $3s^2p$ tests. Fix a partition with no excess. For every vertex and every group the corresponding neighbor count is at most $M=5s^{2/3}$.

Apply [Hajnal–Szemerédi](https://doi.org/10.1017/S0963548307008619) inside group $i$ with $r_i=q_i+c+1$ colors. A color class has size $m$ with
```math
\frac{s q_i}{r_i}-1 \le m \le \frac{s q_i}{r_i}+1.
```
Its deficit below $s$ is at most $2p(c+1)+1\le h$ for sufficiently large $s$, so each can be trimmed to size $w$. Independently for each group, select $q_i$ of its colors uniformly without replacement and trim each selected color uniformly to $w$ vertices. The union of the discarded vertices is denoted $Z$. Its size is exactly $Lh$; the kept vertices form $L$ independent classes of size $w$.

For a vertex in a color class of size $m$ in group $i$, the probability it is kept is
```math
\frac{q_i}{r_i}\frac{s-h}{m}\ge\frac{s-h}{s+r_i/q_i}\ge\frac{s-h}{s+2},
```
since $r_i/q_i\le2$ for large $s$. Fix any red vertex $v$, and let $X_i$ count its neighbors that are discarded from group $i$. The variables $X_i$ are independent over groups even though individual discards within a group need not be. Each lies in $[0,M]$, and $\sum_i\mathbb E X_i\le h+2$. By convexity,
```math
\mathbb E e^{X_i/M}\le 1+(e-1)\mathbb E X_i/M.
```
Multiplying and using Markov's inequality gives
```math
\mathbb P\!\left(\sum_iX_i\ge 4h\right)
\le \exp\!\left(-\frac{4h-(e-1)(h+2)}{M}\right).
```
The lower bound on $h$ makes this less than $s^{-10}$ for large $s$. Taking the union bound over all vertices gives one choice of the reserve for which **every** vertex, including those outside $Z$, has at most $4h$ red neighbors in $Z$. Every kept class lies in one group, so every vertex has at most $M$ red neighbors in any one kept class.

## Core packing

Use the [weighted random layout and slot packing](https://github.com/1337isnot1337/solved-conjectures/blob/592d72c8cd27e86cc048d18f64b3eeb1e642bd03/research/bec-separated-sublinear-blue-buffer.md#pack-the-clustered-core) unchanged, with class frugality bound $M$ in place of its earlier $t$. In detail, pair the kept red classes with the blue clusters uniformly. For each blue slot and candidate red class $I$, condition on that pair. Use coefficients $e_R(I,J)/(ws)$ over the other red classes and blue weights equal to the slot's neighbor counts in the other blue clusters. For each red vertex and candidate blue cluster $C$, condition on that pair. Use coefficients $\deg_R(v,J)/s$ and blue weights $e_B(C,C')/w$ over the other blue clusters. Both sets of coefficients sum to at most one and are at most $M/s$. Both sets of weights are in $[0,k]$ with mean at most $\eta s/(L-1)\le\eta$. In either case the weighted sum times $s/w$ is the sum of probabilities of canonical edge collision events incident to the tested endpoint.

At threshold $\rho=1/128$ and with $(e-1)\eta<\rho/2$, the weighted tail is at most $\exp[-(\rho/2)/(kM/s)]=\exp(-\Omega_k(s^{1/3}))$. The conditional bounds are uniform in the pair; there are $O(s^3)$ tests. In a layout where all bounds hold, every endpoint has sum of event probabilities at most $(s/w)\rho\le1/96$. Under independent random permutations within the paired classes, the [Lu–Székely canonical lopsided dependency graph](https://doi.org/10.37236/981) of double assignments has at most four endpoint contributions per event. With parameters $x_E=2\mathbb P(E)$, the product of $(1-x_F)$ over neighbors is at least $1-\sum_F x_F\ge1-8/96>1/2$. This gives a core packing by the asymmetric local lemma. Fix it before extending to the buffer.

## Buffer packing

A red vertex $z\in Z$ is forbidden from a slot $u\in W$ if a red neighbor of $z$ in the core is already mapped to a blue neighbor of $u$. There are at most $sa$ forbidden slots in a row, since $z$ has at most $s$ core neighbors. There are at most $4hb$ forbidden rows in a column, because each of at most $b$ blue core neighbors has a red preimage with at most $4h$ red neighbors in $Z$. This second estimate requires the reserve bound for core vertices as well as reserve vertices.

For clarity, the two-row switch below is the list analogue of the [Sauer–Spencer degree-product argument](https://doi.org/10.1016/0095-8956(78)90006-0); see [Győri, Kostochka, McConvey and Yager](https://real.mtak.hu/44188/) for the list-packing framework. Choose a buffer bijection minimizing the total number of forbidden assignments and edge collisions. If the number is positive, pick a row $x$ of a forbidden assignment or an endpoint $x$ of a collision $xy$. Swap the images of $x,z$. Exclude $z=x$, and in the collision case exclude $z=y$ so that the witness collision cannot survive the swap unchanged. The forbidden lists exclude at most $sa+4hb$ additional choices of $z$. For a newly created edge collision incident to $x$ (other than the possible edge $xz$, whose collision status does not change), the new image of $x$ must lie in the blue buffer neighborhood of the old image of some red buffer neighbor of $x$. This excludes at most $4hD$ choices. For a newly created collision incident to $z$ other than $xz$, a red buffer neighbor of $z$ must have its old image in the blue buffer neighborhood of the old image of $x$. There are at most $D$ such preimages, and their red buffer degrees are at most $4h$, so this excludes at most $4hD$ further choices. In the forbidden-assignment case there is just one explicitly excluded row. In the collision case the count for the first set of edge exclusions includes $x$ itself: the old image of $x$ is adjacent to the old image of its red neighbor $y$. Thus the explicit exclusion of $x$ in that case adds nothing. The resulting upper bound $1+sa+4hb+8hD$ is strictly below $Lh$. Thus a switch fixing the witness without introducing a conflict exists, a contradiction.

## Extension: average attachment instead of a maximum core-side bound

The same setting packs if, with $\alpha=1/2048$, the entire core–buffer cut satisfies
```math
e_B(U,W)\le \alpha|U|h,\qquad \max(a,b,D)\le\alpha s.
```
The average blue attachment load is thus of order $h$ while individual core vertices can have blue attachment degree of order $s$. The bound is on the entire cut, not on each cluster separately.

Use the same reserve but choose both core and buffer slot bijections jointly, using an extra constraint in the random layout. For each blue core cluster $C$ write $c(C)=e_B(C,W)/w$. Fix a red reserve vertex $z$ and let its coefficient on each kept red class $I$ be $\deg_R(z,I)/s$. The coefficients sum to at most one and each is at most $M/s$. Under the uniform layout, their blue weights are $c(C)/s$, at most $\alpha$ with mean at most $\alpha h/s$. With threshold $h/(128s)$ the weighted sampling lemma gives failure probability at most $\exp[-h/(256\alpha M)]$, since $(e-1)\alpha<1/256$. From the lower bound on $h$ and $M=5s^{2/3}$ this is less than $s^{-10}$ for large $s$. Include all $Lh$ of these tests and the previous core endpoint tests in the union bound, and fix a layout satisfying them all.

Choose independent uniform permutations of slots in each paired core class and one independent uniform bijection for the reserves. Count the cross events in the same canonical graph as internal collisions; every cross event has probability $1/(w Lh)$. At a red reserve vertex $z$ the sum of cross event probabilities is precisely
```math
\frac{1}{Lh}\sum_I \deg_R(z,I)c(C(I)),
```
which the extra layout test bounds by $s/(128L)\le1/128$. At a red core vertex the sum is at most $4ha/(Lh)$, by at most $4h$ reserve neighbors and at most $wa$ blue cut edges from the assigned cluster. At a blue core slot the same bound comes from at most $a$ blue cut neighbors and at most $4hw$ red cut edges from its paired class. At a blue reserve slot the bound is at most $4hb/(Lh)$, by at most $b$ cut neighbors, each with at most $4hw$ red cut edges from the paired class. The last three bounds are at most $4\alpha$.

For internal reserve collisions the endpoint budget is at most $4hD/(Lh-1)\le 5\alpha$: one counts at most $4h$ red neighbors per red reserve vertex and at most $D$ blue neighbors per blue reserve slot, and each double event has probability $1/(Lh(Lh-1))$. Internal core collisions retain the endpoint bound $1/96$. All combined endpoint bounds are below $1/16$ (the largest types are bounded by $1/96+4\alpha$ and $1/128+5\alpha$). With at most four endpoint contributions per event, the asymmetric local lemma with $x_E=2\mathbb P(E)$ again gives a collision-free bijection. This argument does not condition on a successful core or reserve packing and so uses only independent unconditioned permutations.

## Scope and audit

The proof gains a different regime, not a better coefficient in the old $D=O(h)$ range. The key quadratic-looking list cost uses the red degree *into the randomly formed reserve*, not red degree in the whole graph. No blue sparsity assumption is imposed inside $W$ other than maximum degree, and the argument does not enforce independence across the core–buffer cut. No claim is made for general blue graphs, or for reserve width at the smaller scale in the preceding theorem.

Official arXiv records for [Kim–Liu](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang](https://arxiv.org/abs/2612.05794v1) were checked on 12 December 2026. Their exact results require that one actual degree cap stays fixed. Kim–Liu's general theorem allows fixed relative slack and does not yield the degree-product equality above. Their text also reports Kun's announcement of a general large-order exact result, for which the earlier [source review](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044) did not locate a proof; such a theorem, if established, would subsume this scope. This note claims no priority.
