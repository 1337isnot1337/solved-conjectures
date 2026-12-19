# Booking full-size blue cliques before drawing the BEC reserve

**Status:** Exact-threshold structural partial for Bollobás–Eldridge–Catlin. Direct written audit only. No unrestricted resolution, independent review, Lean formalization, or priority claim.

Fix positive constants $k\ge1$ and $\eta$ with $(e-1)\eta\le1/256$, and put $p=\lceil10000k\log s\rceil$. Let the red and blue graphs have order $Ls$, with $s+2\le L\le4s$ and red maximum degree at most $s$. Assume the blue vertex set splits into $U$, $E$, and $W$ as follows:
- The core $U$ has $L$ clusters of a common integer size $w$ with $3s/4\le w\le s$. Every core slot sees at most $\eta s$ neighbors in other core clusters, and at most $k$ in any one other core cluster.
- The region $E$ is a union of at most $s$ mutually anticomplete blue cliques, each of order at most $s+1$. There are no edges from $E$ to $U$.
- The unbooked buffer $W$ has order $Q$. Write $a$ for the maximum degree from a slot of $U\cup E$ into $W$, $b$ for the maximum degree from a slot of $W$ into $U\cup E$, and $D$ for the maximum degree of the induced blue graph on $W$.

Define the effective reserve width $\mu=sQ/(Lw+Q)$ and $`T=\min\{s,\lceil\mu+10\sqrt{\mu\log s}\rceil\}`$. For sufficiently large $s$, it suffices that

~~~math
\mu\ge100\sqrt{sp\log s}
~~~
and

~~~math
\max(sa,Tb)/Q+TD/(Q-1)\le1/16.
~~~

The reserve is sampled from the remaining red vertices **after** booking the cliques. Thus the condition for equitable coloring charges only the post-booking effective reserve width, and does not require the designated clique orders to fall below a fixed fraction of $s$.

## 1. Book the cliques from global red color classes

Use [Hajnal–Szemerédi](https://doi.org/10.1017/S0963548307008619) to equitably color the original red graph with $s+1$ colors. Since $Ls\ge(s+1)^2-1$, at least $s$ of its color classes have at least $s+1$ vertices. Indeed, the only possible order below $(s+1)^2$ in this range is $(s+1)^2-1$, where precisely one class has size $s$. Assign a separate class to each clique of $E$, take an exact-size subset from it, and fix any bijection onto that clique. No red edge maps to a blue edge inside $E$. There are no edges from $E$ to the core, so the booking places no constraints on the core bijection.

## 2. Rebuild the core on the residual red graph

The unbooked red graph has order $Lw+Q$ and maximum degree at most $s$. Partition its vertices uniformly into a reserve $Z$ of size $Q$ and $p$ groups of sizes $wq_i$, where the positive integers $q_i$ sum to $L$ and differ by at most one. For large $s$, each $q_i$ lies between $s/(2p)$ and $5s/p$.

For each red vertex, **including the previously booked vertices**, its number of neighbors in $Z$ is a hypergeometric variable with mean at most $\mu$: only its neighbors among the unbooked population enter the sample, and their number is at most $s$. The upper-tail estimate in the [uniform-red-reserve proof](https://github.com/1337isnot1337/solved-conjectures/blob/718fd0fada0f42aeee43e19b6404a37a74e71c23/research/bec-uniform-red-buffer-reserve.md) bounds failure of the cap $T$ by $s^{-25}$ for large $s$, or trivially zero if $T=s$.

The mean neighbor count into group $i$ is at most

~~~math
\frac{swq_i}{Lw+Q}=(1-\mu/s)q_i.
~~~
The probability the count is at least $q_i$ is at most $\exp(-\mu^2/(4sp))\le s^{-2500}$ by the same tail calculation. A union bound over all vertex-group tests and all reserve tests supplies a common good partition. Equitably color each group with $q_i$ colors, obtaining exactly $L$ independent red sets of size $w$ with at most $5s/p$ red neighbors of any vertex in any one set.

Apply the core packing lemma in the [separated-buffer proof](https://github.com/1337isnot1337/solved-conjectures/blob/592d72c8cd27e86cc048d18f64b3eeb1e642bd03/research/bec-separated-sublinear-blue-buffer.md#pack-the-clustered-core), using the logarithmic choice of $p$ from the uniform-reserve proof. Its class-layout bounds use only the red degree cap $s$, the individual bound $5s/p$, the smoothness data $(k,\eta)$, the number $L$ of classes, and $s/w\le4/3$. More explicitly, its source coefficients sum to at most one and have individual bound $5/p$, and the blue weights lie in $[0,k]$ with mean at most $\eta$. The weighted sampling tail at $1/128$ is at most $\exp(-p/(1280k))$ per test; the at most $O(s^3)$ tests have simultaneous success. The canonical endpoint probability sums are then at most $(s/w)/128\le1/96$, so the permutation local lemma packs the core. No use is made here of the original reserve width before the booking.

## 3. Pack the residual buffer

Hold both fixed parts fixed. In a uniform random bijection from $Z$ onto $W$, each forbidden one-assignment event has probability $1/Q$. A red row has at most $sa$ forbidden slots by summing over its at most $s$ already mapped red neighbors. A blue column has at most $Tb$ forbidden red preimages because each fixed red preimage, even one from the initial booking, has at most $T$ neighbors in $Z$.

An internal red edge and internal blue edge forbid each of their two orientations, at probability $1/[Q(Q-1)]$ apiece. Each red row or blue slot is in at most $QTD$ of these events, by counting its incident edges on its own side and both orientations of all edges on the other side. The total probability sum at every endpoint is at most $1/16$ by hypothesis. In the [Lu–Székely lopsided dependency graph](https://doi.org/10.37236/981), take weights twice the event probabilities and use the endpoint-sharing supergraph. Each event names at most four endpoints, so the sum of neighboring weights is at most $1/2$ and the product of their complements is at least $1/2$. The local lemma avoids all collisions. The three bijections give a packing of the original order.

## Full-size equality example

Take $L=s+2$, $w=s-h$, and $h$ a sufficiently large fixed multiple of $\sqrt{s}\log s$. Let $E$ contain $\lfloor Lh/(2s)\rfloor$ cliques of size exactly $s$. Give each of their vertices one edge to a distinct slot of $W$, whose order is at least $Lh/2$. There are no other cross-region edges. Use a cycle power for $W$ of maximum degree at most $s/1000$, and let the core clusters be full cliques (their smooth external edges may be absent). Then $\mu/h\to1/2$, $T/Q\sim 1/s$, $a=b=1$, and the residual load is below $1/16$. The maximum blue degree is $s$, attained in $E$. For red maximum degree $s$ the degree product is exactly $(s+1)^2=Ls+1$.

The [previous mixed-interior certificate](https://github.com/1337isnot1337/solved-conjectures/blob/94e9611234855969dadc045f07fe9a2251bc5b09/research/bec-mixed-buffer-interiors.md) illustrated clique orders that were any fixed fraction strictly below $s$; this family reaches $s$ with one extra incident edge at each clique slot. The uniform switch test on the entire original buffer is not applicable because its internal maximum degree is $s$ and its load $2T_0s/(Lh)$ tends to two, where $T_0$ is the cap drawn from the original unbooked population. This comparison is between sufficient tests, not an assertion of nonpackability or priority.

## Audit and attribution

The audit checked global equitable capacities at $L=s+2$, the changed population and mean in the two hypergeometric estimates, the inclusion of booked red vertices in the reserve-neighbor tests, and the separate row and column loads. The core lemma and the final permutation local lemma are inherited. The new step is booking the large clique classes first and rerunning the core argument with the corrected effective reserve width. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) give the fixed-degree comparisons, and Kim–Liu give the fixed-slack asymptotic result. The project found Kun's large-order announcement, not a checkable written proof. The externally specified smooth core and the missing blue edges between booked cliques and the core remain restrictions.
