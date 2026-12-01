# Testing whole partitions along an edge ordering

**Partial reduction for Erdős 761.** In any prescribed ordering of the edges one orientation can simultaneously test every prefix for a dense monochromatic subgraph. This gives a sufficient condition involving a whole partition. The second result below gives high-chromatic examples where a common bipartition defeats every prefix of any fixed number of orderings, even though a suitable orientation attains the full chromatic number.

## An orientation for all prefixes

Fix an integer $q\ge1$, a finite graph $G$, and any ordering of its edges. Put $c=8\lceil\log_2(2q)\rceil$. There is an orientation in which every acyclic $q$-colouring has fewer than $ck$ monochromatic edges in every nonempty prefix involving $k$ endpoints. Thus if an edge ordering is such that every $q$-colouring has a prefix with at least $ck$ monochromatic edges, one orientation needs more than $q$ colours.

Orient independently and fairly. For a fixed prefix and a fixed colouring of its $k$ endpoints, suppose there are $h$ monochromatic edges. The restriction to these edges must be acyclic in any dicolouring, since every connected component on these edges uses a single colour. The [indegree-sequence bound](fractional-threshold.md) gives probability at most $(1+2h/k)^k2^{-h}$. For $h/k\ge c$ this bound decreases as $h/k$ increases. There are at most $q^k$ colourings, so the probability of a violation at a prescribed prefix is at most $[q(1+2c)2^{-c}]^k\le8^{-k}$. For the last inequality, writing $L=\lceil\log_2(2q)\rceil$ gives $q\le2^{L-1}$ and $(1+16L)2^{-7L-1}\le1/8$ for $L\ge1$.

The endpoints grow monotonically. All prefixes with a given $k$ have the same endpoint set, and their last edges are distinct among at most $\binom{k}{2}$ possibilities. The sum of the failure probabilities over all prefixes is at most $\sum_{k\ge1} k^2/8^k<1$, which proves the claim.

In particular, order edges by decreasing nonnegative weight $\lambda_e$. For a threshold $t>0$ the edges of weight at least $t$ form a prefix ending after any ties. Integrating the prefix inequality shows that if every orientation of $G$ is $q$-dicolourable, then there is a single $q$-colouring whose sum of monochromatic edge weights is at most $c\sum_v\max_{e\ni v}\lambda_e$. Interpret the maximum as zero at an isolated vertex. The integral of the number of endpoints is exactly that sum of maxima.

## An obstruction even for many orderings

Fix $s\ge3$, $g\ge3$, $r\ge1$ and $\epsilon>0$. There is a finite graph $G$ with $\chi(G)=s$, girth greater than $g$, and an orientation of dichromatic number $s$ such that for **any** list of $r$ edge orderings, one bipartition works for all of them. In each nonempty prefix it leaves at most $\epsilon k$ monochromatic edges, with $k$ the number of distinct endpoints of that prefix.

Use the finite spherical net $F$ and its bounded-degree sparse lift from the [near-bipartite construction](near-bipartite-orientations.md). Keep $s,g$ fixed and let the mesh $\eta$ tend to zero. The net has $b=O_s(\eta^{-(s-1)})$ points by packing disjoint ambient balls of radius $\eta/2$ inside a ball of radius $1+\eta/2$. The graph $G$ can be taken with
$\log |V(G)|=O_{s,g}(1+\log(1/\eta))$ and maximum degree $D=D(s)$. Here is the size check for the lift. Take a number of clones per net point divisible by $8(s-1)$ and between $K(b+1)^{g+2}$ and $2K(b+1)^{g+2}$ for a large constant $K=K(s,g)$. The probability of any failed pair of fibre subsets is at most $O_s(b^2)\exp(-\Omega_s(N))$ for $N$ clones. At bases of positive degree, Chebyshev's inequality gives $O_s(b/N)$ for the probability of a fibre exceeding the stated degree-sum cutoff, and isolated bases cannot violate it. The expected number of cycles of length at most $g$ is $O_{s,g}((b+1)^g)$, so the probability of exceeding $N/8$ such cycles tends to zero. The earlier trimming and majority argument therefore applies with polynomially many clones.

Colour each vertex of $G$ according to which side of a uniform random central hyperplane its projected net point occupies. Ties have probability zero. Since adjacent points are within $2\eta$ of antipodes, the probability of a given edge being monochromatic is at most $C\eta$ for an absolute constant $C$. For a prefix with $k$ incident vertices there are at most $Dk/2$ edges.

In each ordering, for each range $2^j\le k<2^{j+1}$ that occurs, keep only its last prefix. The expected number of monochromatic edges there is at most $CD\eta 2^j$. Markov's inequality bounds by $CD\eta/\epsilon$ the probability that this number exceeds $\epsilon 2^j$. Every earlier prefix in the range is contained in the last one and has at least $2^j$ endpoints. Thus a union bound over the $r$ orderings and at most $1+\log_2 |V(G)|$ ranges in each gives a failure probability of at most

```math
\frac{rCD\eta}{\epsilon}(1+\log_2|V(G)|)
=O_{s,g,r,\epsilon}\big(\eta(1+\log(1/\eta))\big)<1
```

for sufficiently small mesh. Fix a successful hyperplane. The graph was chosen before the orderings, while the common bipartition is allowed to depend on them.

A prefix with many monochromatic edges can certify a high dichromatic orientation. Globally inexpensive cuts on the spherical examples show why even several such orderings can miss every certificate. A monochromatic subgraph with very few edges relative to the prefix can still have a small part of high chromatic number. Controlling the location of that part within a proposed dicolouring remains open.
