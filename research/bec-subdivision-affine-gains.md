# Affine quotient tests for subdivided BEC gain graphs

**Status:** Exact-threshold structural partial of Bollobás–Eldridge–Catlin. Direct written self-audit only. No independent review, Lean certification, unrestricted resolution or priority claim.

Use the [rigid/flexible quotient model](https://github.com/1337isnot1337/solved-conjectures/blob/786308084b7134b7c7bd14f67269563a57481367/research/bec-rigid-flexible-gain-palettes.md) with finite quotient group Q. After contracting the balanced rigid components, suppose the flexible graph is obtained from a finite loopless core graph F by replacing every core edge with a path of length at least three. The path interiors are disjoint. Along each flexible edge the oriented allowed list for the corresponding relative phase has size exactly half of Q, and reverse lists are inverses. Internal constraints of rigid components have already been checked.

Orient every core edge and take the product of the oriented lists along its path in order of composition. If the lists on that path are all cosets of one common index-two subgroup, the product is a coset of that subgroup. Otherwise the product is all of Q. Thus each core edge either imposes no condition or one equation

~~~math
\chi_e(z_vz_u^{-1})=b_e ,
~~~

where $`u,v`$ are its endpoints, $`z_u,z_v\in Q`$ are their phases, and $`\chi_e:Q\to\mathbb F_2`$ is the character of the indicated index-two subgroup. Let K be the intersection of the kernels of the characters that occur. Then the phase constraints on the full subdivision are feasible if and only if the following affine system is consistent:

~~~math
\bar\chi_e(x_v-x_u)=b_e,\qquad x_u\in Q/K ,
~~~

where the functions $`\bar\chi_e`$ are induced on $`Q/K`$. If there are no restricted paths, take $`K=Q`$. Here $`Q/K`$ is an elementary abelian two-group, so this is ordinary linear algebra over $`\mathbb F_2`$ even for nonabelian Q. Use the resulting phases with the earlier compatible-type and frugal-packing conditions. The test is for the prescribed phase constraints, not a necessary condition for all BEC packings.

## Compress the paths

The [half-set product lemma](https://github.com/1337isnot1337/solved-conjectures/blob/146387ec1d33bcbb5316b9a2aa506a0d497f29d0/research/bec-half-list-cactus-gains.md#half-set-products-in-a-finite-group) says that two half-sets multiply to more than half of Q unless they are cosets of the same index-two subgroup. In the growth case, multiplying by any half-set on either side fills Q by the intersection bound. Whenever an adjacent pair in a path fails the common-coset test, include a third neighboring factor, which exists because the path has length at least three. This fills Q, and neighboring nonempty factors cannot change that. If no pair fails, uniqueness of the subgroup for a half-set coset gives a common subgroup on the path. Its product is one coset with parity the sum of the constituent parities.

For a path with its two endpoint phases fixed, the relative endpoint phase belongs to the product of its oriented lists exactly when the internal phases can be filled. Necessity is ordered telescoping. Sufficiency follows by choosing the factors of the desired product and propagating through the path from the fixed first endpoint. Thus internal paths with disjoint interiors can be solved separately for any feasible set of core phases.

Finally $`Q/K`$ embeds in a product of groups of order two via the characters. In that vector space the compressed constraints are the displayed affine system. Any original phase solution projects to a solution. Conversely lift each solution of the affine system to arbitrary representatives in Q; all restricted endpoint conditions hold because their characters vanish on K. Fill each path. This gives both directions and does not presume that the original core cycles are edge-disjoint.

## Exact-threshold family with overlapping cycles

Use any prism graph on n vertices with n even and at least eight as the cubic core F. Its cycle structure is not a cactus. Replace each core edge by a three-edge path; the contracted flexible graph then has $`n+2(3n/2)=4n`$ vertices. Take $`s=16n+2`$, $`L=s+2`$, and make each of those contracted vertices a rigid group of four original red pieces, except one of six. On each group use an even rigid cycle. Use $`Q=G=\mathbb F_2^2`$, with trivial original coset subgroup and four equal types of size $`r=L/4`$. Prescribe the same fixed nonzero rigid gain on all edges of each even rigid cycle, so the rigid constraints are balanced.

Choose a nonzero linear functional $`\chi_e`$ on $`\mathbb F_2^2`$ for each core edge, allowing different functionals on different edges. Choose compatible bits $`b_e`$, for example by applying $`\chi_e`$ to the differences of any chosen core state vectors. Give the first edge of its three-edge path the coset of $`\ker\chi_e`$ of parity $`b_e`$, and give the other two the subgroup itself. This is in the contracted coordinates. The compressed affine test is consistent by definition, including when some $`b_e`$ are nonzero. Local color labels cannot simply be taken equal across all core pieces in that case.

Translate these flexible lists back through the rigid potentials and implement them by red regular bipartite graphs in the two forbidden type rectangles, with degree $`\lfloor r/2\rfloor`$ in each. Allocate distinct original pieces for each incident flexible edge of a rigid group, possible because its flex degree is at most three. On rigid interfaces use degree $`\lfloor r/8\rfloor`$ inside each of the three forbidden type rectangles. On all other original piece pairs put the same four light edges with cyclic role allocation as in the [linked-piece family](https://github.com/1337isnot1337/solved-conjectures/blob/4841a9ebd728d675974d30812718fcb820fbca10/research/bec-simultaneous-frugal-labels.md#a-complete-red-quotient-at-equality). Each vertex has light degree at most six. Its total external red degree is at most $`6\lfloor r/8\rfloor+2\lfloor r/2\rfloor+6<s`$ for large r. Adding connected circulants of degree s minus the actual external maximum inside the red pieces gives actual maximum degree s. The bound $`t\le7`$ on frugality follows from at most two rigid neighbors, one flexible neighbor and three light neighboring pieces per vertex, plus its own piece. The usual clustered blue degree-s example with external degree $`2\lfloor s/200\rfloor`$ then packs at exact equality $`(s+1)^2=Ls+1`$.

This family is outside the preceding cactus certificate. Every contracted edge has forbidden weight two, so core vertices have weighted degree six while the phase lists have size four. The preceding DP-degree bound is inapplicable, and no strict greedy order exists because even subdivision vertices have weighted degree four. The separation is between certificates for the supplied decomposition, not a nonpacking or priority claim.

## Audit and sources

Checked left and right multiplication on path products, the index-two characters and their common kernel, the extension from fixed endpoints, and equality with overlapping cycles. The gain-path consistency step is standard [gain-graph theory](https://www.sciencedirect.com/science/article/pii/0095895689900634); the half-set argument and earlier comparisons are credited above. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) handle fixed slack and bounded actual degree. A written proof of Kun's exact large-order announcement remains unverified. The supplied type partitions and half-list subdivisions are substantive restrictions.
