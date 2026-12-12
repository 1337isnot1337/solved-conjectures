# Booking exceptional blue buffer blocks by their neighbor supports

**Status:** Written structural partial on the Bollobás–Eldridge–Catlin conjecture. No unrestricted resolution, independent review, Lean verification, or priority claim.

Let red and blue have order $Ls$ with $s+2\le L\le4s$ and red maximum degree at most $s$. Use the smooth-core and width hypotheses of the [uniform-reserve construction](https://github.com/1337isnot1337/solved-conjectures/blob/718fd0fada0f42aeee43e19b6404a37a74e71c23/research/bec-uniform-red-buffer-reserve.md). The blue buffer has size $N=Lh$. Partition it into some exceptional blocks in a fixed order and at least one ordinary block. The ordinary blocks have sizes $q$ or $q+1$, where $q\ge3$. Exceptional blocks may have unequal sizes, and each can comprise an entire zone of the original partition. For each exceptional block $W_j$, define:

- $q_j=|W_j|$, and $S_j$ is the sum of the orders of all earlier exceptional blocks.
- $r_j$ is the number of **core slots** with at least one blue neighbor in $W_j$.
- $H_j$ is the sum of the orders of the earlier exceptional blocks that send at least one blue edge to $W_j$.

The exceptional-block hypothesis is
~~~math
S_j+T(r_j+H_j)+(T+1)q_j\le N
\quad\text{for each exceptional block}.
~~~
Here $T$ is the uniform number of red neighbors in the reserve allowed at every red vertex. There is no pointwise attachment or mean attachment bound into exceptional blocks from the core. Their core interfaces can be complete on their supports.

For ordinary blocks only, put $`C=2s\alpha_*+6a_*\log s`$, where $`\alpha_*`$ is the largest core-cluster mean blue neighbor count into any one ordinary block and $`a_*`$ is the corresponding maximum single-slot count. Let $`e_*`$ be the maximum number of blue neighbors of any exceptional slot in any one ordinary block. Let $b$ and $d_E$ bound the blue degrees from an ordinary slot to the core and to the union of exceptional blocks, respectively. Let $d_O$ be the maximum degree from an ordinary slot into other ordinary blocks.

Write $N'$ for the total ordinary buffer order. Partition the ordinary block indices into nonempty groups of counts $m_\ell$ and total capacities $N_\ell$. Assume that some integer $t\ge0$ satisfies
~~~math
m_\ell\ge t+1,\qquad (e-1)T N_\ell/N'+6\log s\le t
\qquad\text{for all }\ell.
~~~
A sufficient remaining condition for packing is
~~~math
\frac{\max\{C+Te_*,\ t(b+d_E)\}}{q}
 +\frac{(q+1)t d_O}{q^2}\le1/16.
~~~
No restriction involves the degree inside a buffer block. The two hypotheses separate the cost of booking exceptional blocks with a small support from the cost of ordinary edges incident to other blocks.

## The order of the choices

First select $Z$, the red reserve of size $N$, and freeze the core packing by the [conditional core moment argument](https://github.com/1337isnot1337/solved-conjectures/blob/d053a061c63d6cd6c90ded7c4b9d6a5b6dbfb506/research/bec-average-blue-buffer-attachment.md#a-moment-bound-after-imposing-the-core-packing). Take the simultaneous row bound $C$ only over ordinary blocks and all $z\in Z$, as in the [dense-interior proof](https://github.com/1337isnot1337/solved-conjectures/blob/8b3e8c14a62753aca2d12159acdb1f18ff274d49/research/bec-clustered-blue-buffer-dense-interiors.md#fix-the-core-and-the-red-buffer-classes). Every red vertex, not only those in $Z$, has at most $T$ neighbors in $Z$.

For each exceptional block in the designated order, forbid all vertices in previously assigned red classes. Also forbid red neighbors of the preimages of its $r_j$ core slots and of the $H_j$ red vertices in the earlier exceptional classes adjacent to it. At most $S_j+T(r_j+H_j)$ reserve vertices are forbidden. Greedy selection of an independent set of order $q_j$ is therefore possible: each selection deletes that vertex and at most $T$ neighbors from the candidate set, and the initial set has at least $(T+1)q_j$ vertices. Map this class arbitrarily onto $W_j$. Its independence handles the block interior. The forbidden sets handle every blue edge to the core or to earlier exceptional blocks, regardless of the actual chosen bijections.

Now perform the [frugal partition and equitable refinement](https://github.com/1337isnot1337/solved-conjectures/blob/7e56a26458408fe5a9c28da818b87d6247e975bd/research/bec-clustered-blue-buffer-frugal-reserve.md#uniform-partition-and-equitable-refinement) on the unassigned red reserve $Z'$ of order $N'$, with the ordinary group counts and capacities stated above. No randomness for the earlier selections is needed: every red vertex still has at most $T$ neighbors in the subset $Z'$. The group condition guarantees that every red vertex has at most $t$ neighbors in any ordinary class, including every preimage of a core slot or an exceptional slot. The resulting independent ordinary classes have the exact prescribed balanced sizes.

## Finish the ordinary blocks

Use the [one- and two-assignment local lemma](https://github.com/1337isnot1337/solved-conjectures/blob/314fe9df10ea706e104f421eb0835365125cba28/research/bec-dense-buffer-lll.md#independent-permutations-inside-the-buffer-blocks). Treat the earlier exceptional assignments as fixed along with the core. The row count of one-assignment events for ordinary red vertices has the old core bound $C$ plus at most $`Te_*`$: there are at most $T$ red exceptional neighbors in all of $Z$, and each preassigned image touches at most $`e_*`$ slots of the specified ordinary block. The column count is at most $t(b+d_E)$ because every fixed inverse source has at most $t$ red neighbors in that ordinary class. No other type of new event appears. The two-assignment events only use ordinary-to-ordinary interfaces, so their count at every endpoint is at most $(q+1)t d_O$. Taking probabilities at most $1/q$ and $1/q^2$, respectively, gives the displayed criterion. Its proof applies unchanged. All edges among preassigned slots have already been handled.

## Separation example at exact equality

On the small-width scale $h$ of order $\sqrt{s}\log s$, take $L=s+2$, $M=\lceil4T\rceil$ total buffer blocks, and $\lfloor T/2\rfloor$ exceptional blocks. Thus $T/h\to1$ and $q/s\to1/4$. For each exceptional block use a different core cluster and a support of $\lfloor s/2\rfloor$ slots in it; join the support completely to that block. Take the exceptional blocks to be cliques, with no edges between buffer blocks, and give ordinary blocks no core edges. The exceptional inequality holds since the three normalized terms on its left are at most $1/8+o(1)$, $1/2+o(1)$, and $1/4+o(1)$ of $N$, respectively. The ordinary load is zero. For clarity, the ordinary group hypothesis holds with $K=\lfloor T/(12\log s)\rfloor$ groups of counts differing by at most one and $t=\lceil3T/K\rceil$: their counts are at least $3.5T/K-1$, and their size ratios are at most $1.1/K$ for large $s$. Hence $(e-1)T N_\ell/N'+6\log s\le(1.1(e-1)+1/2)T/K<3T/K$. The claims follow from the balance of block sizes and $q$ growing linearly with $s$.

Omit core-interior edges at the designated support slots to maintain the blue degree cap. At a different core block, one slot of a clique can have $h+1$ additional blue neighbors in distinct core blocks, not at support slots, to achieve $\Delta(B)=s$. This is consistent with fixed intercluster cap one and the smooth-core external degree bound for large $s$. The exceptional buffer vertices have degree at most $q+\lfloor s/2\rfloor<s$ for large $s$. For any red graph of maximum degree $s$ this gives BEC equality. The core-to-exceptional slot load violates the uniform attachment bound from the earlier dense-block local-lemma proof, but does not create a need to solve an arbitrary hard-list packing instance. This example separates certificates; it is not a counterexample to any packing theorem.

## Audit and attribution

The common core and ordinary-buffer methods are inherited as linked above. The new step is a greedy allocation by the size of a block's support in the **already packed** core rather than by its edge incidence; repeated red exclusions only reduce the cost. The direct audit checked the disjointness of the booked classes, directional neighbor counts, the preservation of reserve-degree bounds under deletion, and the lack of circularity between freezing the core and coloring the ordinary reserve. The smooth core requirement, support budget and ordinary load conditions are still restrictive.

[Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) prove a general fixed-slack result and an exact result with one fixed maximum degree; [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) also prove the latter. The degree growth and equality in the example are not covered by those stated theorems. The campaign found no written proof of Kun's earlier exact large-order announcement. Neither the bounded search nor this author-side audit settles questions of priority.
