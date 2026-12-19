# A sublogarithmic order bound for the cut problem

Use the [two-edge graph of each triple](README.md) and the notation $H,H_x$. For this estimate the triples $(a,b,c)$ need only have distinct entries. No order is needed. Write $L_1(z)=\ln z$ and $L_{i+1}(z)=\ln L_i(z)$ where defined.

**Theorem.** Fix $r\ge2$. If $H$ has $n$ vertices and every binary map $x$ has $\chi(H_x)\le r$, then, for all sufficiently large $n$,

```math
\chi(H)\le C_r\frac{\ln n}{L_r(n)}.
```

Thus a counterexample to the [induced shift conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1864) in the three-coordinate test with bounded cut parameter $r$ needs $\exp(\Omega_r(sL_{r-1}(s)))$ ground points at chromatic number $s$ of $H$. In terms of the digraph, if its largest induced shift or symmetrized shift has bounded chromatic number, its own chromatic number is $O(\log\log m)$ for $m$ triples. Indeed the [cut comparison](README.md) bounds $r$ in terms of the witness bound. Remove unused ground points so $n\le 3m$. Fix a proper $s$-colouring of $H$.

Choose a family of subsets of the $s$ colours such that for every colour $i$ and any two other colours $j,k$, possibly equal, some set contains $i$ and misses both $j,k$. Independent fair subsets have probability at least $1/8$ per request, so $\lceil 32\ln(2s)\rceil$ trials suffice by a union bound. Give a triple the index of such a set for the colours at $a,b,c$. If two triples are adjacent then the set for one must contain a colour the other must miss. This proves the digraph bound. It leaves the order-independent question open.

## Recording the constraints separately for the two bits

For a subfamily $\mathcal T$ on a vertex set $V$, write $H(\mathcal T)$ for the graph of its pairs $ab,ac$. Throughout we require that every $H_x$ has chromatic number at most $r$. This property is inherited by restrictions. For $U\subseteq V$, write $\mathcal T[U]$ for the triples entirely in $U$.

One distinction will matter. The graph $H(\mathcal T)[U]$ can have more edges than $H(\mathcal T[U])$. All these extra edges are covered by $H_x$ for the indicator of $U$. Indeed the centre $a$ and one endpoint lie in $U$ and the other endpoint is outside. Hence any proper colouring of the internal triple graph can be refined by a factor $r$ to handle all edges on $U$, even if several earlier restrictions were made.

Let $X$ be a vector of independent fair bits on $V$. For each $j\ge1$ let $p_j(\mathcal T)$ be the probability that the following graph is $j$-colourable. In each triple with $X_b\ne X_c$ keep **only** the edge joining $a$ to the endpoint whose bit equals $X_a$. Put $u_j=-\ln p_j$, which is finite by the constant bit assignment. The point is that the two bit classes have no edges between them in this experiment. We have $u_r=0$. Success restricts to every subfamily. For disjoint vertex sets $V_i$, the independent restricted experiments give

```math
\sum_i u_j(\mathcal T[V_i])\le u_j(\mathcal T).
```

Let $\tau_k(H)$ denote the least number of vertices that must be deleted to leave a properly $k$-colourable graph. We prove by induction on $j$ that, for $2\le j\le r$ and sufficiently large $k$ depending only on $r,j$,

```math
\tau_k(H(\mathcal T)) \le n\exp(-c_j kL_{j-1}(k))+ k^{C_j}u_j(\mathcal T),
\qquad n=|V|,
```

with positive constants that may depend on $r$. The initial bound at $j=1$ is $\tau_1\le 2u_1/\ln2$. In fact success means that all pairs $bc$ have equal bits. A component of size $h\ge2$ of the graph of these pairs costs $(h-1)\ln 2$ in negative log probability. Deleting the vertices of all these components kills every edge of $H$.

The proof adapts the [recording argument for the ordinary orientation problem](../erdos-761-orientations/fixed-palette-order-bound.md). Here one bit may control arbitrarily many triples. We have to handle its dependencies and record a forbidden colour without recording the bit at every vertex.

## Vertices with short matchings

The link of $v$ is the graph of pairs of other vertices in triples containing $v$, regardless of the position of $v$. Fix a positive integer $D$. At any time we can set aside a vertex whose link in the current internal family has matching number less than $D$. Repeat while possible. Across the whole proof at this induction level, collect the set-aside vertices, in removal order, into one set $A$. There may be other vertices removed between these steps, always permanently for this invocation of the bound.

The endpoints of a maximal matching at each such removal give fewer than $2D$ later vertices meeting every pair in that link. Join the removed vertex to these endpoints that belong to $A$. The resulting auxiliary graph on $A$ is $(2D-1)$-degenerate. A proper colouring $\lambda$ using at most $2D$ colours gives at least two distinct colours on every triple entirely in $A$, as is seen at the first removal among its vertices.

Encode these colours by $\lceil\log_2(2D)\rceil$ bits. For each bit use a proper $r$-colouring of the corresponding cut graph, extending that bit arbitrarily outside $A$. Combine these colours with $\lambda$. On each triple where $b,c$ have different $\lambda$ colours one cut handles both edges. If they have the same colour then $\lambda(a)$ differs and both edges are already handled. Refine once more by the indicator cut of $A$. This entire set costs at most

```math
2Dr^{1+\lceil\log_2(2D)\rceil}
```

colours, independently of the number of rounds.

## A high-link step, including the cost of conditioning

Start one round with a current internal family on at most $n_i$ remaining vertices. Condition the bit vector on success at palette size $j$, and let $u$ be the negative log probability of that event before conditioning. It is at most $u_j(\mathcal T)$ for the original family. The conditional distribution is uniform on the successful vectors. Consequently its entropy in nats falls short of the full uniform entropy by exactly $u$.

Set $\eta=D^{-1/8}$. Delete disjoint sets whose marginal entropy deficits exceed $\eta$ times their sizes, as long as such sets exist among remaining coordinates. Subadditivity of entropy shows that their total size is at most $u/\eta$. In this argument we take marginals of the same conditional distribution throughout. No further conditioning is done. Every subset of the remaining coordinates now has deficit at most $\eta$ per coordinate. These deletions will count in $\tau_k$. Set aside low-link vertices as above until all surviving links have matchings of size at least $D$, or nothing remains.

At each surviving vertex $v$ fix $D$ triples disjoint outside $v$ using such a matching. For a hypothetical value $`b_0\in\{0,1\}`$ at $v$, call a triple useful if its two other bits, together with that hypothetical value, cause the experiment to retain an edge incident to $v$. If $v$ is the centre the two endpoint bits must differ. If $v$ is an endpoint the centre must have bit $b_0$ and the other endpoint the opposite bit. Under the uniform law on these $2D$ other bits the trials are independent, with probabilities at least $1/4$. Fewer than $D/8$ useful triples has probability at most $\exp(-D/32)$ by the Chernoff bound.

For an event of uniform probability at most $e^{-a}$ and conditional probability $p$, the entropy deficit of the marginal on which it depends is at least $pa-\ln 2$. This follows by recording the event indicator first and using the log of each support size as the conditional entropy bound. The marginal here has deficit at most $2D\eta$. Thus under the actual law, for either hypothetical bit, the probability of fewer than $D/8$ useful triples is at most

```math
(2D\eta+\ln 2)\frac{32}{D}=O(D^{-1/8}).
```

Independently sample a vertex set $S$ of the survivors with inclusion probability $D^{-1/4}$. Whenever there are at least $D/8$ useful triples for $v$ and the specified bit, the chance of not sampling both other vertices in at least one of them is at most $\exp(-\sqrt D/8)$, by the matching. Mark a vertex exceptional if either hypothetical bit lacks a sampled useful triple. Include $S$ itself among the exceptions. By expectation and Markov's inequality, for at least half the mass of the successful vectors there exists a sample for which the total number of exceptions is at most $C D^{-1/8}n_i$ for an absolute $C$.

For each such vector take any successful proper colouring. Record $S$, its bits and colours, and the exception set. In a fixed ordering, for every other vertex and for **each** hypothetical bit choose the first sampled useful triple. The corresponding retained neighbour is in $S$, has that same bit and supplies one forbidden colour. These two forbidden colours are determined by the record, without knowing the actual bit of the vertex. Partition nonexceptional vertices into at most $j^2$ groups by the ordered pair of forbidden colours.

Inside each group, the actual colouring avoids its first forbidden colour on bit-zero vertices and its second on bit-one vertices. The experiment keeps edges only within each bit class. We may therefore relabel the two remaining palettes separately to get a $(j-1)$-colouring for the internal experiment on each group.

There are at most $\exp(O_j(n_i D^{-1/8}\ln D))$ possible records for sufficiently large $D$, by the usual binomial sum bound on sets of size at most $C D^{-1/8} n_i$. For example, for $0<z\le1/2$ the number of subsets of size at most $zn$ is at most $(e/z)^{zn}$ by the binomial theorem. Each sampled vertex also uses one of at most $2j$ symbols. Deletions and set-asides were fixed before picking a bit vector.

Under the original independent law, a union over the records has probability at least $e^{-u}/2$ of simultaneous success at $j-1$ in all groups of some record. Choose a fixed record maximizing this success probability. Independence now applies to its disjoint groups $U_h$ under the original law. We are not conditioning on the record. Hence

```math
\sum_h u_{j-1}(\mathcal T[U_h])
\le u+O_j(n_i D^{-1/8}\ln D).
```

The term $\ln2$ from halving the probability is absorbed since a nonempty high-link part requires $n_i\ge2D+1$.

## Finishing the induction

Fix a small constant $\alpha>0$ with $\alpha(1+\log_2 r)<1/2$ and take $D=\lfloor k^\alpha\rfloor$. The single palette for all set-aside vertices then costs at most $k/2$ for $k$ sufficiently large. At $j=2$ take $\ell=1$. For $j\ge3$ let

```math
\ell=\left\lceil A_j\frac{\ln k}{L_{j-1}(k)}\right\rceil
```

with $A_j$ a sufficiently large constant. Since $L_{j-2}(\ell)/L_{j-1}(k)\to1$, the first term in the induction hypothesis with budget $\ell$ in a group is at most $|U_h|/k$. At $j=2$ there is no first term. In either case the coefficient on the probability cost is at most $B_j(1+\ell)^{B_j}$ for a constant $B_j$.

In each round and each fixed group, keep the $\ell$-colourable part given by the induction hypothesis and pass the other vertices to the next round. The exception set of the record also goes to the next round. Refine every kept part by its indicator cut to include all original edges on that part. Use separate palettes across parts and rounds, for a cost of at most $rj^2\ell$ per round.

Combining the bounds, for large $k$ the number of vertices passed to the next round satisfies

```math
n_{i+1}\le k^{-\alpha/16} n_i+B_j(1+\ell)^{B_j} u_j(\mathcal T).
```

Indeed the coefficient on $n_i$ before simplification is at most $1/k+O_j((1+\ell)^{B_j}D^{-1/8}\ln D)$. The entropy deletions are separate, at most $D^{1/8}u_j(\mathcal T)$ per round. Exhaustion at any step ends the procedure.

Run $\lfloor k/(2rj^2\ell)\rfloor$ rounds, then delete the entire remainder. The set-aside palette and all kept parts fit within $k$ colours. The coefficient of the original $n$ in the final remainder is at most

```math
\exp(-c'_j k\ln(k)/\ell)
\le \exp(-c_j k L_{j-1}(k))
```

for suitably small constants. The geometric sum of the error terms and the separate entropy deletions cost at most $k^{C_j}u_j(\mathcal T)$ after increasing $C_j$. This proves the induction.

At $j=r$ the probability term vanishes. Taking $k$ a sufficiently large constant times $\ln n/L_r(n)$, rounded up, makes the deletion bound less than one, since $L_{r-1}(k)/L_r(n)\to1$. Equivalently, at $k=s-1$ at least one deletion is necessary, giving the stated lower bound on $n$ for large $s$.

The [finite palette check](records.py) tests the two hypothetical bits at each of the three positions and 287,616 bit, colour and forbidden-pair records with palette sizes two to eight.

This argument is order-dependent. It neither establishes a uniform bound on $s$ in terms of $r$ nor constructs a counterexample. [Tracking issue and source screen](https://github.com/1337isnot1337/solved-conjectures/issues/1864)
