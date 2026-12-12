# Diffuse attachments from prebooked blue cliques to the core

**Status:** Exact-threshold structural partial for Bollobás–Eldridge–Catlin. Written self-audit; no unrestricted resolution, independent review, Lean certification, or priority claim.

Keep the hypotheses of the [full-size clique prebooking theorem](https://github.com/1337isnot1337/solved-conjectures/blob/3778845a62a683e99a1fc84012b243e170e194fa/research/bec-prebooked-full-cliques.md), except that the region of prebooked cliques E need not be anticomplete to the clustered core U. Keep the buffer parameters unchanged: they count edges to or from W only. Let $k_E$ satisfy $1\le k_E\le s/(1024\log s)$. For every booked clique A and core cluster C, require that each slot in A have at most $k_E$ neighbors in C and that $e_B(A,C)/|A|\le1/1024$. Require additionally that each core slot have at most $p/512$ neighbors in E, where $p$ is the same logarithmic group count as in the prebooking theorem. The graphs still pack.

## Choose the clique bijections before sampling

Fix the disjoint independent red subsets of the appropriate sizes given by global equitable coloring, with one subset per clique. Map them uniformly and independently to their respective cliques. These choices do not change which red vertices remain available for the reserve and core.

For any unbooked red vertex u and any core cluster C, let X count, with multiplicity, the blue edges into C from the fixed images of booked red neighbors of u. In a booked clique A, write $m=|A|$, let d be the number of these red neighbors assigned to A, and give a slot x the weight $f_x=\deg_B(x,C)$. Their image set is a uniform size-d sample. With $I_x$ its membership indicators, for any subset S of slots the probability all its elements are sampled is at most $(d/m)^{|S|}$, by multiplying the successive sampling ratios (or zero for an impossible subset). For $v_x=\exp(f_x/k_E)-1\ge0$, expanding the product gives
~~~math
\mathbb E\prod_x(1+v_x I_x)\le\prod_x(1+(d/m)v_x).
~~~
The chord bound $v_x\le(e-1)f_x/k_E$ makes the right-hand side at most $\exp((e-1)d/(1024k_E))$. Independence across booked cliques and the red degree cap give $\mathbb E\exp(X/k_E)\le\exp((e-1)s/(1024k_E))$. Since $w\ge3s/4$, Markov bounds the probability of $X\ge w/64$ by $\exp(-s/(128k_E))$. There are at most $Ls\cdot L$ vertex-cluster tests. Since the per-test failure probability is at most $s^{-8}$, their union bound is below one for large s, so fix clique bijections good for every test. This controls the red rows even when the union of the blue neighborhoods of the cliques meets every slot of one core cluster.

## Add the forbidden placements to the core lemma

Sample the residual reserve and make the frugal independent core classes exactly as in the prebooking theorem. Each red vertex, including any booked red preimage, has at most $5s/p$ red neighbors in any core class. The same layout of classes onto clusters bounds the weighted sum of core-core collision probabilities at each row or column by $1/96$.

In the resulting product of core-cluster permutations, add the single-assignment bad event $u\mapsto y$ if some booked red neighbor of u has already been mapped to a blue neighbor of y. Its probability is $1/w$. At a red row the contribution is at most $1/64$ by the good booking. At a blue column it is at most
~~~math
\frac{(p/512)(5s/p)}{w}\le\frac{20}{1536}\le\frac1{64}.
~~~
Indeed, each of the at most $p/512$ booked blue neighbors corresponds to a red vertex with at most $5s/p$ neighbors in the paired core class. Thus the total at every endpoint is at most $1/96+1/64<1/16$. The same [canonical permutation local lemma](https://doi.org/10.37236/981), with weights twice the event probabilities, avoids both kinds of collisions. The rest of the proof is unchanged: reserve sampling bounded the number of neighbors in the reserve for every fixed red vertex, and the final buffer conflict counts depend only on the fixed placement and the stipulated loads incident with W.

## Exact-degree-product example

Let $L=s+2$ and let h be a sufficiently large fixed multiple of $\sqrt{s}\log s$, rounded to an integer. Set $w=s-h$ and take $t=\lfloor Lh/(2s)\rfloor$ blue cliques of order s. Take $L$ full core cliques of order w. Put a matching from every slot of one designated core cluster into the booked cliques, using at most $\lceil w/t\rceil$ distinct slots in each. This is possible since $ts\ge w$ for large s. Use a disjoint cycle power of maximum degree at most $s/1000$ on the remaining Q slots. Thus the maximum degree is s, attained at the booked slots used in the matching, and $k_E=1$ works. The largest average toward any one core cluster is at most $\lceil w/t\rceil/s$, tending to zero, and every attached core slot has exactly one booked neighbor. Here $\mu/h\to1/2$ and $TD/(Q-1)\le1/16$ for large s, by $T/\mu\to1$ and $\mu/Q\sim1/s$. With red maximum degree s the degree product is $(s+1)^2=Ls+1$. This example violates the anticompleteness requirement for its specified core and booked cliques; it does not rule out an alternate decomposition or constitute a nonpacking example.

A variant also exhibits a concentrated star with degree of order $s/\log s$ from one booked slot into one core cluster. Let $d=\lfloor s/(1024\log s)\rfloor$ and shorten one of the t booked cliques from order s to order $s-d+1$. Distribute the first cluster's matching over the other $t-1$ cliques. Attach the center of a star in the shortened clique to d distinct slots of a second core cluster. The center has total blue degree s, every core slot still has at most one booked neighbor, and the shortened clique's average toward the second cluster is $d/(s-d+1)$, tending to zero. The extra $d-1$ reserve slots change neither the reserve asymptotics nor the exact equality. In the stated decomposition, a fixed bound on the number of neighbors per booked slot into any particular core cluster would exclude this variant.

## Audit and attribution

Checked the probability estimate after fixing the exact independent subsets, the union bound before core layout, the two distinct single-assignment endpoint counts, and the unchanged residual buffer load. The only new step is randomizing the clique bijections and including their forbidden placements in the core local lemma. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) treats fixed slack in general and exact packing with one fixed degree; [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) also treats the fixed-degree regime. Neither regime entails the displayed growing-degree equality example. Kun’s large-order announcement has been identified, but a checkable written proof was not verified. This argument still requires a supplied smooth core and diffuse attachments; no priority claim is made.
