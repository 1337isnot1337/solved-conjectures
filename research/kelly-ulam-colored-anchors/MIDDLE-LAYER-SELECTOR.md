# Kelly–Ulam: a middle-layer selector reaches the split overlap bound

**2026-12-16. Restricted research result.** This meets the first two terms of the previously proved lower bound within the split-selector framework. It does not settle ordinary reconstruction or the general extremal overlap. Direct written audit; no independent review, formal verification, or priority claim.

## Statement

For every sufficiently large n there are connected nonisomorphic graphs of order n with exactly n−D ordinary cards in common, where, writing L=log₂ n,

    D = n/L + (3/2)n log₂ L/L² + O(n/L²).

Their adjacency, degree diagonal and all-ones matrices are simultaneously orthogonally conjugate. For the construction parameter t, their ordinary induced subgraph counts agree through order binom(t,2)+t−2. The first two deficit terms attain the lower bound in the [split-selector framework](SPLIT-SELECTOR-OVERLAP-BARRIER.md), even allowing the [distinct rooted-tree extension](ROOTED-PRUNING-CAPACITY.md), not the unrestricted graph problem.

## A selector with only the middle layer

Take t≥4 a multiple of four and set h=t/2, so h is even. Use t port vertices and two oriented states ±e_S for each h-subset S⊂[t], where e_S is the increasing exterior product of the coordinate basis vectors. Add one universal marker. Give the ports, oriented states and marker different colors. Besides the marker edges, join a state to the ports in its support and add state-state edges by these rules:

1. If supports S,T differ by one element, let a∈S\T and b∈T\S. Join the oriented states x,y if their contractions by a,b, respectively, agree as signed wedges on S∩T. Contraction uses the coordinate functional; deleting the j-th basis letter multiplies its sign by (−1)^(j−1).
2. If S,T are complementary, join x,y if x∧y=e_[t], the positive full wedge. This test is symmetric since h is even.
3. No other state-state edges are present.

The two edge rules have disjoint support conditions because h≥2. The port incidences identify the support of a state. Given a permutation σ on ports, the coordinate action on wedges commutes with contraction under corresponding relabeling. Any automorphism inducing σ must map each state's fiber by this canonical action times some sign δ_S, independently at first for each S. Across a pair of supports differing by one element, the contraction rule connects a perfect matching of their two sign fibers. Preservation forces δ_S=δ_T. The Johnson graph of h-subsets with single-element exchanges is connected by successive replacements, so the sign is global. In the complementary-support rule its square is +1, while σ acts on the full wedge by sgn(σ). Thus that rule is preserved exactly when σ is even. Conversely every even permutation, and either global sign, preserves all rules. The colored graph's group is therefore A_t×C₂, inducing only A_t on the ports but admitting a section.

Replace each state by a clique of size four, each port by a clique of size six, and the marker by a clique of size eight. Adjacent quotient vertices get all cross edges. The resulting clique sizes encode the colors intrinsically. Indeed there are no adjacent true twins in the quotient: different state supports are distinguished by a port neighbor, two states with identical support are nonadjacent, and any state adjacent to a port has at least one additional port neighbor that the port lacks. Ports are pairwise nonadjacent; only the marker is universal. Thus blowup true-twin classes are exactly these cliques, also after deleting one clone, since every quotient vertex survives and the quotient is unchanged. The core is connected and has order

    b(t)=8 binom(t,t/2)+6t+8 = Θ(2^t/√t).

The lifted alternating action obtained by using the same clone coordinates in every clique of a color fixes any designated marker clone and realizes the required natural action on designated port representatives. The forbidden odd action is still forbidden.

## Graph pairs, exact deficit and spectra

Put k=binom(t,2). Attach m,m+1,…,m+t−1 leaves to the designated ports and q padding leaves to the designated marker clone. The other graph uses the same loads, swapped by one odd port permutation, with identical padding. The construction is covered by the [exact overlap proof](ALL-ORDERS-OVERLAP-RATE.md#exact-overlaps-for-general-loads), using the universal marker in place of its top clique. For completeness: low degrees identify every surviving leaf, including orphan leaves after a core deletion; the odd-sized core clique reconstructs the omitted clone and its attached orphan leaves. Thus core deletion cards cannot match across these nonisomorphic parents. A marker-leaf deletion cannot match a port-leaf deletion by their different marker count, nor any counterpart by unchanged distinct port counts. A port deletion matches exactly when its host load was not the minimum, since then it creates a duplicate permitting a second transposition. That pairs all eligible occurrences, so n=b(t)+tm+k+q and D=b(t)+m+q.

The [simultaneous-conjugacy argument](NEAR-FULL-COSPECTRAL-OVERLAP.md#a-simultaneous-spectral-match) uses only double transitivity on designated ports and the lifted even action fixing the marked clone. It therefore applies, with the fixed-marker word vectors as in the [padding proof](ALL-ORDERS-OVERLAP-RATE.md#spectra-and-small-induced-counts-with-extra-padding). This gives conjugacy of adjacency, degree diagonal and J by the same orthogonal map.

For induced counts, fix the participating core subset and the number of selected port leaves. As in the earlier count argument, the signed sum over all load permutations cancels if fewer than t−1 designated port representatives are present: loads of two absent hosts can be exchanged without altering the contribution. After averaging over the invariant family of selected core subsets, the difference is an alternating polynomial of degree at most the number of selected port leaves, so that number must be at least k to give a discrepancy. Padding leaves have fixed multiplicities and do not change either argument. Hence no discrepancy occurs through order k+t−2. The stronger old bound k+3t−4 used a different rank graph and is not claimed here.

## Uniform asymptotics

Choose t to be the largest multiple of four at most L−(3/2)log₂ L, and set m,q by Euclidean division of n−b(t)−k by t, with 0≤q<t. Then m≥1 for large n. The central binomial estimate gives b(t)=O(n/L²), and t=L−(3/2)log₂ L+O(1). Exactly D=b(t)+m+q=n/t+O(n/L²). Expand the reciprocal to obtain the stated two terms. The [split-action lower bound](SPLIT-SELECTOR-OVERLAP-BARRIER.md#3-quantitative-consequence) gives the reverse inequality to the same O(n/L²) accuracy under the framework's hypotheses.

## Attribution and audit

[Ivanov, arXiv:2608.11930v1](https://arxiv.org/abs/2608.11930v1) is prior art for the parity-based near-full overlap construction. [Liebeck (1983)](https://doi.org/10.1112/plms/s3-47.2.337) studies minimum-order graphs whose *entire* automorphism group is A_t, a different requirement from realizing a port image with a kernel. The present selector deliberately has a global sign-flip kernel before the blowup; it does not claim a smaller graph with full group A_t. [Jones on merged Johnson graphs](https://www.sciencedirect.com/science/article/pii/S0195669804000630) is related background for adjacency on subsets, not a priority claim for the signed middle layer. The full text of Liebeck's article was not audited in this pass; exact prior occurrence of the gadget remains unverified. The mathematical comparison here is the explicit reduction from the earlier 2^t-sized selector and attainment of the split bound.

Audit points: h even makes complementary wedges symmetric; single exchanges and complements cannot be confused given the port incidences; the even lift fixes the padding site; every surviving clique stays large enough to keep original core vertices above degree one. The lower bound being attained is conditional on split lifts and distinct types with no shared core cards. Nonsplit selectors and general pairs may behave differently.
