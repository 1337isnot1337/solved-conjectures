# Mixed dense and sparse interiors in the BEC buffer

**Status:** Structural partial at the exact Bollobás–Eldridge–Catlin threshold. Direct written audit only. No unrestricted resolution, independent review, Lean verification, or priority claim.

Retain the smooth-core and uniform-reserve hypotheses of the [unequal-capacity theorem](https://github.com/1337isnot1337/solved-conjectures/blob/74cce46703d4c98ba28a2bae0a61f2453f5991f7/research/bec-unequal-buffer-capacities.md). In particular, the order is $Ls$ with $s+2\le L\le4s$, the red degree cap is $s$, the reserve has order $N=Lh$, and every red vertex has at most $T$ neighbors in the reserve. The inherited core construction simultaneously bounds the forbidden placements of each remaining red vertex in each blue block $W_i$ by $C_i=2s\alpha_i+6a_i\log s$, where $a_i$ is the maximum number of neighbors in that block of a core slot and $\alpha_i$ is the maximum core-cluster mean of the same count.

Split the blue buffer into blocks $W_i$ of orders $q_i$ and divide the indices into groups. Each group is either a group of blocks to receive independent red parts, or a singleton group that may receive a red part with edges. Write $G_\ell$ for the total order of group $\ell$. For each group choose a nonnegative integer $t_\ell$ and a positive real $\lambda_\ell$ such that

~~~math
\lambda_\ell t_\ell-(e^{\lambda_\ell}-1)T G_\ell/N\ge 6\log s.
~~~
For an independent group require either $G_\ell>2t_\ell\max_{i\in\ell}q_i$, or that its prescribed block sizes differ by at most one and it has at least $t_\ell+1$ blocks. Put $\tau_i=t_\ell$ for the block belonging to group $\ell$. For a singleton allowed to have red edges, let $D_i$ be the maximum degree inside the blue block and set $I_i=\tau_iD_i/(q_i-1)$ when $q_i\ge2$. Set $I_i=0$ for independent parts and singleton vertices.

As before, let $e_{ij}$ count the blue edges between distinct blocks, $d_j(x)$ count the blue neighbors of $x$ in block $j$, and $b(x)$ count its blue neighbors in the core. The graphs pack if both quantities below are at most $1/16$ for each $i$ and each $x\in W_i$:

~~~math
\frac{C_i}{q_i}+\sum_{j\ne i}\frac{\tau_j e_{ij}}{q_iq_j}+I_i
~~~

and

~~~math
\frac{\tau_i b(x)}{q_i}+
 \sum_{j\ne i}d_j(x)\min\left\{\frac{\tau_j}{q_j},\frac{\tau_i}{q_i}\right\}+I_i.
~~~

## Proof

Freeze the core as in the unequal-capacity theorem and sample a uniform partition of the red reserve into the prescribed group orders. The neighbor count in any group, for any red vertex, is hypergeometric with mean at most $TG_\ell/N$. Its exponential moment at $\lambda_\ell$ is at most $\exp((e^{\lambda_\ell}-1)TG_\ell/N)$, by expanding the product of sampling indicators: for any set of $k$ neighbors, the probability that all are sampled is at most $(G_\ell/N)^k$. The hypothesis makes each failure probability at most $s^{-6}$, and there are at most $(Ls)^2$ vertex-group pairs. The union bound gives a partition passing every bound for sufficiently large $s$. For a balanced independent group with at least $t_\ell+1$ blocks, [Hajnal–Szemerédi](https://doi.org/10.1017/S0963548307008619) gives an equitable coloring with exactly the number of prescribed blocks. The multiset of class sizes is determined by the total order and number of colors, so it matches the prescribed capacities. For the other independent groups use the earlier size-preserving swap: minimize the total number of red edges within the parts, choose an endpoint in a part with an edge, and exclude the parts occupied by its neighbors and the vertices with a neighbor in its current part. Each exclusion removes at most $t_\ell\max q_i$ vertices. A remaining vertex can be exchanged with the chosen endpoint, strictly improving the minimum. Singleton groups already have the correct capacity and need no swaps. Every red vertex, including a core preimage, sees at most $\tau_i$ neighbors in part $i$.

Independently permute each red part onto its blue block. Single assignments forbidden by core edges and two assignments forbidden by edges between blocks have the old endpoint loads. An internal red edge and an internal blue edge now also forbid each of their two relative orientations. For $q_i\ge2$ each such event has probability $1/[q_i(q_i-1)]$. At a red row $z$ the count is twice its internal red degree times the number of internal blue edges, at most $\tau_iq_iD_i$. At a blue slot $x$ it is twice its internal blue degree times the number of internal red edges, at most $D_iq_i\tau_i$. Thus the added load is at most $I_i$ in either direction. If the part is independent, there are no such events.

Use the [Lu–Székely permutation lopsided dependency graph](https://doi.org/10.37236/981) in the product form of the unequal-capacity proof. It applies to multiple distinct pins in one permutation, not just pins in different blocks. With each local-lemma weight twice its event probability, every weight is below one by the endpoint budget, and the sum of the weights of neighbors of any event is at most $2\cdot4/16=1/2$. The product of the complementary weights is at least $1/2$. The asymmetric local lemma therefore avoids every collision.

## Exact-equality example

Take $L=s+2$ and admissible $h$ of order $\sqrt{s}\log s$, so $T/h\to1$. Fix any real $\beta$ strictly between $1/2$ and $1$. Use a giant block of order $Q=\lceil N/2\rceil$ and split the remaining slots among $M=\lfloor(N-Q)/(\beta s)\rfloor$ balanced blocks, of orders asymptotic to $\beta s$. Take those $M$ blocks together as one independent group. The giant block is the unique part permitted to receive red edges.

Choose a fixed positive $\delta$ with $1/2+\delta$ strictly below $1/(2\beta)$. Assign the small-block group $t=\lfloor(1/2+\delta)T\rfloor$. Its capacity fraction tends to $1/2$, and $M/T\to1/(2\beta)$, so it has at least $t+1$ blocks for large $s$. At a sufficiently small fixed $\lambda>0$, the inequality $(e^\lambda-1)/2\le\lambda(1/2+\delta/2)$ holds. After the rounding and the vanishing error in the group fraction, the exponential margin is at least $(\lambda\delta/3)T$ for large $s$. This exceeds $6\log s$. For the giant block take $\lceil0.6T\rceil$ and $\lambda=1/8$; the margin is at least $(0.075-0.5\cdot0.134-o(1))T>6\log s$.

Make the smaller blocks cliques and make the giant block a cycle with edges between vertices at cyclic distance at most $\lfloor s/2000\rfloor$. Attach each smaller slot to a distinct giant slot via a matching, which exists since $N-Q\le Q$. Put no edges to the core. The giant internal load is at most $0.0012+o(1)$, since its internal degree is at most $s/1000$, $Q\sim sh/2$, and its red degree budget is asymptotic to $0.6h$. Its row interface load is exactly $Mt/Q=O(h/s)$; both $M$ and $t$ are of order $h$. A smaller-block row has interface load $\lceil0.6T\rceil/Q=O(1/s)$. Each blue slot has at most one external buffer neighbor, so every slot interface load is bounded by the same ratio via the minimum. All loads pass for large $s$.

Take a red graph consisting of $s$ copies of $K_{s+1}$ and one $K_s$. It has order $Ls$, red maximum degree $s$, and independence number $s+1<Q$. Thus there is no admissible independent red part for the specified giant block, irrespective of how the smaller parts are formed. Moreover, the [uniform-reserve switch test](https://github.com/1337isnot1337/solved-conjectures/blob/718fd0fada0f42aeee43e19b6404a37a74e71c23/research/bec-uniform-red-buffer-reserve.md) with no core attachment requires $2TD<N$, where $D$ is the maximum interior degree of the whole buffer. Here $D\sim\beta s$, so $2TD/N\to2\beta>1$. The mixed certificate passes in a regime where both previous certificates fail for these data.

For exact blue degree, use full core cliques and give one core slot $h+1$ extra edges to distinct other core clusters. This attains degree $s$, respects the per-pair cap of one and the core smoothness bound, and leaves all buffer degrees below $s$. Thus the degree product is $(s+1)^2=Ls+1$. The separation concerns the stated certificates, not alternative decompositions or proof techniques.

## Audit and attribution

The direct audit checked the product permutation event with two pins in one block, the factor of two for both orientations, the degree sums for the row and column terms, the exact equitable capacities, and the two separate certificate failures at the exact degree product. The source of the permutation dependency lemma is Lu–Székely. The inherited core and independent-group constructions are those linked above. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) proves the fixed-slack asymptotic result and the exact bound with one degree fixed; compare [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) for the fixed-degree bound. The example has both degrees growing at equality. The prior search located Kun's announcement of the exact theorem for large orders but no written proof. The smooth core remains an input, not an output of this theorem.
