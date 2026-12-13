# Unequal buffer capacities in the BEC local-lemma construction

**Status:** Structural partial at the exact Bollobás–Eldridge–Catlin degree-product threshold. No unrestricted resolution, independent mathematical review, Lean verification, or priority claim.

Retain the smooth core, width, and uniform red-reserve degree bound $T$ of the [uniform-reserve construction](https://github.com/1337isnot1337/solved-conjectures/blob/718fd0fada0f42aeee43e19b6404a37a74e71c23/research/bec-uniform-red-buffer-reserve.md). The blue buffer has order $N=Lh$. Partition it into arbitrary nonempty blocks $W_i$ of orders $q_i$, not necessarily balanced. All degrees below are in the blue graph unless specified otherwise. The interior of a block can be arbitrary.

For each block, let $a_i$ be the maximum number of neighbors in $W_i$ of any core slot and $\alpha_i$ the maximum, over core clusters, of the mean number of such neighbors. Put $C_i=2s\alpha_i+6a_i\log s$. Group the block indices, writing $G_\ell$ for the total order of the blocks in group $\ell$ and $\tau_i=t_\ell$ for the common red neighbor bound assigned to those blocks. For each group assume
~~~math
t_\ell\ge(e-1)T G_\ell/N+6\log s,\qquad
G_\ell>2t_\ell\max_{i\in\ell}q_i .
~~~
The $t_\ell$ are nonnegative integers. More generally, replace the first inequality by the existence of $\lambda_\ell>0$ such that
~~~math
\lambda_\ell t_\ell-(e^{\lambda_\ell}-1)T G_\ell/N\ge6\log s.
~~~

For distinct blocks let $e_{ij}$ count their interface edges, and for $x\in W_i$ let $d_j(x)$ count its neighbors in $W_j$ and $b(x)$ its neighbors in the core. A sufficient packing certificate is that the following two loads are at most $1/16$ for every block and every slot in it:
~~~math
\begin{aligned}
&\frac{C_i}{q_i}+\sum_{j\ne i}\frac{\tau_j e_{ij}}{q_iq_j},
\\ &\frac{\tau_i b(x)}{q_i}+
  \sum_{j\ne i}d_j(x)\min\left\{\frac{\tau_j}{q_j},\frac{\tau_i}{q_i}\right\}.
\end{aligned}
~~~
Tiny blocks need no separate minimum size if their loads pass.

## Match the arbitrary capacities

Freeze the core and choose the reserve as in the [dense-block theorem](https://github.com/1337isnot1337/solved-conjectures/blob/314fe9df10ea706e104f421eb0835365125cba28/research/bec-dense-buffer-lll.md). Its conditional moment proof applies to each $W_i$ separately with that block's $a_i,\alpha_i$; it has no lower-bound or balance hypothesis on the tested set. In each case the tail with the $6a_i\log s$ margin is at most $s^{-6}$, or the load is zero when $a_i=0$. There are at most $(Ls)^2$ slot-block tests, so one core packing achieves the bounds simultaneously.

Randomly partition the red reserve into groups of the prescribed sizes $G_\ell$. The number of reserve neighbors of any red vertex in a group is a sample without replacement with mean at most $TG_\ell/N$. The exponential moment bound and the stated $\lambda_\ell$ inequality give a failure bound of at most $s^{-6}$ for every vertex-group pair. There are at most $(Ls)^2$ such pairs, so take groups passing all tests. In particular each group's induced red maximum degree is at most $t_\ell$, and any red vertex anywhere has at most $t_\ell$ neighbors in the group.

In a group, take a partition into the prescribed orders with the fewest internal red edges. If $v$ is incident to such an edge in its part, consider swapping $v$ with another vertex $w$ in its group. Exclude the parts containing a neighbor of $v$ (including its own), at a cost of at most $t_\ell\max q_i$ vertices. Also exclude all vertices with a neighbor in the old part of $v$, at a cost of at most $t_\ell\max q_i$. The strict group capacity inequality supplies a remaining $w$. Swapping creates no internal red edge and destroys at least one. Thus a minimizing partition has independent parts of the exact orders. Each red vertex still has at most $\tau_i$ neighbors in part $i$.

## Pack the interfaces

Take independent uniform permutations from those red parts to the corresponding blue blocks. A forbidden single assignment has probability $1/q_i$; a forbidden pair of assignments on edges between two blocks has probability $1/(q_iq_j)$. There is no interior conflict.

For a fixed red row of block $i$, the core supplies at most $C_i$ forbidden assignments. In every other block $j$ it has at most $\tau_j$ red neighbors. Pairing each such red edge with the blue interface of size $e_{ij}$ yields the first displayed load. At a blue slot $x$, the core contributes at most $\tau_i b(x)$ forbidden assignments. A blue edge from $x$ to block $j$ has at most $\min(q_i\tau_j,q_j\tau_i)$ corresponding red edges by counting from either side, proving the second load. The [Lu–Székely permutation lopsided graph](https://doi.org/10.37236/981), in the product form established in the dense-block theorem, joins events sharing any red row or blue slot. Each event names at most four endpoints. Taking the local-lemma weight to be twice the event probability works: every event probability is at most $1/16$ by its own endpoint contribution, and the sum of weights of its neighbors is at most $2\cdot4/16=1/2$. Hence all events can be avoided.

## Exact-equality two-scale example

Let $L=s+2$, with admissible $h$ of order $\sqrt{s}\log s$, so $T/h$ tends to one. Use $2T$ large blocks of size $Q=\lfloor s/4\rfloor$. Split the remaining order into small blocks of sizes $\lfloor\sqrt{s}\rfloor$ and one possible smaller remainder. Use $K=\lfloor T/(1000\log s)\rfloor$ groups, assigning each of the two main block sizes as evenly as possible, and placing the remainder in any group. The difference between any group order and $N/K$ is at most $Q+2\lfloor\sqrt{s}\rfloor$. Hence all group fractions are between $0.99/K$ and $1.01/K$ for large $s$. Put $t_\ell=\lfloor1.2T/K\rfloor$ and use $\lambda_\ell=1/8$. Then the exponential margin is at least $(0.15-1.01(e^{1/8}-1))T/K-1/8>6\log s$. Also $2t_\ell Q/G_\ell\le0.61+o(1)<1$.

There is no core attachment. Make the buffer blocks cliques and, for one full small block and one large block, join every small-block vertex to a set of $D=\lfloor s/(10^6\log s)\rfloor$ vertices in the large block. These are the only external buffer edges. The maximum row load and the maximum slot load are both at most $t_\ell D/Q$: the small row sees the ratio $D/Q$, the large row sees the same interface after dividing by both sizes, and each large slot has only the small block order as its external degree, below $D$ for large $s$. The minimum in the slot estimate takes the large block's denominator in both directions. Since $t_\ell\le2400\log s$, the loads are below $1/16$. The chosen blocks do not meet the previous balanced-capacity hypothesis. This example concerns the stated certificates, not impossibility of another partition.

The maximum buffer degree is below $s$. In the unattached core, choose one slot in a full clique and give it $h+1$ additional neighbors in distinct other core clusters. This attains blue maximum degree $s$ while keeping the smooth core bounds and the single-pair external cap one. With red maximum degree $s$ the degree product is $(s+1)^2=Ls+1$. The small-large interface simultaneously has a growing degree into each opposite block and a much larger degree on the small-block side.

## Audit and scope

The direct audit checked that swaps between variable-size classes preserve their sizes, that the group cap survives even for preimages of core vertices, that the interface count uses the correct denominators from both directions, and that no unit-probability event can survive the endpoint-load hypothesis. The counting uses only ordinary packing, not externally prescribed candidate lists. The width and externally given smooth-core assumptions are still required. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) cover fixed-degree regimes; the balanced growth at exact equality in the example is outside those stated scopes. The broader campaign found Kun's large-order announcement but not a checkable written proof. Neither novelty nor resolution beyond the scoped statement is claimed.
