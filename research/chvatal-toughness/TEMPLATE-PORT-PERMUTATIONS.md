# Chvátal's toughness conjecture: repairing fixed separator templates

**Scope and review:** Continuation of [actual endpoint matching](ENDPOINT-TEMPLATE-MATCHING.md), under an existing cyclic shore-visit template. Partial; written self-audit and finite replay, with no independent review, priority claim, or unconditional Hamiltonicity claim.

## Vary the cover without changing its vertex partition

Fix a clique separator S and a cyclic template through the real separator positions, with each tagged visit flanked by two different separator positions. For each shore H_i, partition its vertices into p_i path vertex sets; on each set permit a family of oriented Hamilton paths of that induced set, rather than one fixed orientation and ordering. The families can be prescribed by explicitly witnessed rotations of a known path, or can be singleton families. Choices on different sets are independent because their vertex sets do not intersect. A visit is compatible with a path set if one allowed path realizes both real attachments. A matching covering the path sets is still necessary and sufficient for lifting this fixed template *within those allowed families*: choose the witnessed path after the matching and use a real clique edge at unused visits. This does not treat coupled rotations that exchange vertices between paths as independent.

For example, fixing a terminal y and using only rotations of the other terminal within the path vertex set makes the entry list the union of real neighbors of all the witnessed alternative entrances; the exit still has to see y. One admissible orientation is sufficient for the matching. The rest of this note also works with a cover having no rotation freedom but with unrestricted reversal.

## Reversible visit defects

For one fixed path with endpoints x,y, let M_x,M_y be their respective missed separator slots among the slots used in visits to this shore. Write D=M_x∩M_y, X=M_x∖D and Y=M_y∖D. A visit is bad for this path if it meets D, or if both its slots are in X, or both in Y. To see this, the endpoint-to-slot pair has two possible bijections; if neither can work and no slot is dark, both slots must have the same unique compatible endpoint. This characterization includes singleton paths, for which X=Y=∅.

Make a graph of the actual unordered flanking pairs of this shore, counting edges with multiplicity if a tiny cyclic template repeats a pair. A slot has visit degree at most two. A bad visit needs at least two missing endpoint–slot incidences. Consequently, writing Z for degree-two slots, the row defect for this path is bounded by

    floor((|M_x|+|M_y|+|M_x∩Z|+|M_y∩Z|)/2).

In particular, if the shore's visits do not share slots, the row bound is halved compared with the sum of endpoint misses: at most floor((|M_x|+|M_y|)/2). This statement does not assert that a suitable slot-disjoint template always exists.

## Permute interchangeable real ports

The next repair preserves the cyclic order of all tagged visits. For each separator position record the set of shore labels of the at most two visits incident with that position. Group any chosen disjoint collections of positions with identical recorded label sets into pools. Permute only the physical slots already assigned to a pool, so each slot remains in every actual boundary required by its new position. Positions left outside pools are fixed; singleton pools can be regarded as fixed. In particular, positions flanked by two visits of the same shore are private to that shore. Empty visits remain tagged while defining pools, because they may receive genuine paths later.

Under independent uniform pool permutations, let F_i be the number of incompatible entries in the path-set-by-visit matrix of shore i for the resulting real slot assignment. A Hall failure supplies an all-incompatible rectangle of area s(m_i−s+1), where s is the number of chosen path sets and m_i is the number of visits. This area is at least m_i for 1≤s≤p_i≤m_i. In particular F_i<m_i suffices. More generally suppose α_i and β_i are uniform upper bounds valid over *every* permitted assignment on the maximal row and column defect. Put L_i=max(1,m_i−α_i+1) and U_i=min(p_i,β_i). If L_i>U_i no Hall failure is possible. Otherwise the concavity of s(m_i−s+1) implies that the smallest area of a possible Hall rectangle is

    T_i = min{ L_i(m_i−L_i+1), U_i(m_i−U_i+1) }.

For a shore without auxiliary degree bounds take T_i=m_i. For any remaining shore the bad event F_i≥T_i contains every Hall failure; it is not its converse.

Every E[F_i] is explicitly computable: sum over paths and visits, and average the bad-pair indicator over the two slots flanking the visit. If the positions lie in the same pool, draw two different physical slots without replacement. If they lie in distinct pools, the draws are independent. Fixed positions are deterministic. This remains true for conditional expectations after revealing part of the permutations; average over the remaining slots in each pool. For reversible endpoints and two positions from the same pool of size q≥2, let d,x,y be the dark and exclusive miss counts within that pool. The exact bad probability is

    1 - (q-d)(q-d-1)/(q(q-1)) + [x(x-1)+y(y-1)]/(q(q-1)).

With one fixed port that is dark the probability is one; with a fixed port seen by both endpoints it is the other pool's dark fraction; with a fixed port seeing just one endpoint it is the fraction of the other pool that misses the other endpoint. For path families, enumerate candidate real slot pairs against the witnessed compatibility table instead of using the reversible formula.

### Deterministic and local criteria

Write μ_i=E[F_i]/T_i for the shores that can fail. If Σ_i μ_i<1, there is a deterministic repair by conditional expectation. Fix the pool permutations one position at a time, choosing an available slot that does not increase the conditional expectation of Σ_i F_i/T_i (its old value is the average of the conditional values). At completion this sum is below one, so every individual F_i<T_i. Use the actual matchings and lift. Computing each average uses only pair probabilities, so this is polynomial in slots and the supplied compatibility tables, without enumerating permutations. If only private pools move, decisions affect one shore and the weaker separate conditions μ_i<1 suffice.

For shared pools let Γ(i) consist of other shores whose bad event depends on a pool also used in the event for i. Pools are independent variables, so each event is independent of the collection of events outside Γ(i) and itself. Markov gives Pr(F_i≥T_i)≤μ_i. Therefore the asymmetric Lovász local lemma suffices if there are 0<x_i<1 with

    μ_i ≤ x_i ∏_{j∈Γ(i)}(1−x_j)    for every shore i.

In this finite variable setting the [Moser–Tardos resampling theorem](https://doi.org/10.1145/1667053.1667060) also finds a successful assignment in expected at most Σ_i x_i/(1−x_i) resampled events: resample the entire relevant permutations for each bad event, not independent slots inside one permutation. A nontrivial pool touches at most two shore labels; hence the dependency degree is bounded by the number of other labels sharing a movable flank, not the total number of shores. No assertion is made that the μ bounds follow from toughness.

## A repair an arbitrary assignment can miss

In a run of m≥4 visits of one shore, take both fixed flanks dark for one particular path. Of the m−1 private slots, one is dark, at least one is seen only by x and at least one only by y. Put the x-only and y-only slots in two blocks, with the dark slot between. Every visit of that run rejects the path. Moving the dark slot to the end makes an x-only/y-only adjacency and gives one compatible visit. Make all other paths compatible with every visit. For any p≤m the new template lifts within this shore, while the original fails even if p=1. The expected number of missed entries drops below m under uniform private permutations, so the simple deterministic criterion covers this example. The fixed flank slots can be shared with other shore visits that are already compatible; private permutations do not alter them. This is an example about port placements, not a non-Hamiltonian graph or an assertion of toughness.

The prior [tight-charge and block constructions](BLOCK-SUPPORTED-ROUTING.md) supply templates with the requisite physical positions in certain supports. This note gives no guarantee that some template produced from an arbitrary tough graph passes the matching, moment or local conditions. [Hall](https://doi.org/10.1112/jlms/s1-10.37.26), [Pósa's rotation method](https://doi.org/10.1016/0012-365X(76)90068-6), conditional expectation and the local lemma are prior techniques; no priority claim is made for their use here.

## Simultaneous path and port repair by canonical swaps

There is a second pairing problem beyond moving slots while fixing path cover sets. Keep an oriented path for each path set, with empty tokens when p_i<m_i. Randomize independently both the permutation of m_i tokens among visits of shore i and the permutation of q_T real slots within each pool T. A fixed physical position can be treated as a size-one pool. A bad atom E consists of assigning a specified nonempty path P to visit v and a specified slot s to an adjacent port position j, when the prescribed endpoint of P misses s. Its exact probability p_E is 1/(m_i q_T). An arrangement avoiding every atom is a literal lift; no compatibility between different abstract endpoint choices is assumed. This test fixes each full path orientation up front, so it does not combine unrelated entry and exit variants of one path.

The natural dependency graph for these canonical conjunctions of permutation assignments joins two atoms whenever, in some common permutation, they share a domain position or a range value; it can include atoms that agree on the shared assignment. By [Harris–Srinivasan, Theorem 6.1](https://theoryofcomputing.org/articles/v013a017/), the asymmetric local-lemma check on this graph is constructive. For an atom E, let L_E be the sum of p_F for its other neighbors F. A simple sufficient condition is

    p_E<1/2  and  L_E≤1/4   for every E.

Indeed take x_E=2p_E. The product of (1−2p_F) over neighbors is at least 1−2L_E≥1/2. The one-condition-per-permutation case of their swapping algorithm swaps the path at v with the path at a uniform visit of its shore, and independently swaps the slot at j with the slot at a uniform position in its pool. Each swap preserves a permutation. Starting uniformly, the expected total number of resampled atoms is at most Σ_E 2p_E/(1−2p_E). The check can be made just by summing the probabilities of all bad atoms that share one of the four indexed values (visit, path token, port position, physical slot), with duplicates allowed for an upper bound, or by taking their exact union. The algorithm is distinct from resampling both whole pools for an aggregate defect event.

For a coarse sufficient bound, for every incidence (v,j) suppose a specified oriented path misses at most an α fraction of the pool's slots at that side, and a specified slot misses at most a β fraction of the shore's padded token types at that side. The aggregate atom probability sharing a visit is at most 2α (two flanks). That sharing a specified path token is at most 2α (sum over its m_i eligible visits). Sharing a port position is at most 2β (at most two flanks), and sharing a physical port is at most 2β (sum over q_T eligible positions). Thus L_E≤4(α+β), and α+β≤1/16 suffices. If any atom exists, the incidence bounds themselves force both denominators large enough that p_E<1/2. The constant is only a safe consequence of the local test, not a claimed threshold. Moreover this uniform bound is not intrinsically stronger than fixed-slot matching: with uniformly small row and column defects arbitrary placements already work. The advantage of the atomic test is that it can use *rare roles* where a worst-case row or column bound is large, but the conflicting assignments have little total probability.

### A correlated pair of defects with no one-sided repair

For r≥4 take the circular visit labels (0,1,2) repeated r times, followed by (1,0,2). Each shore has m=r+1 visits, one oriented nonempty path per visit. Positions between consecutive labels use pools given by their unordered label pair. The unique 1→0 position and the unique 2→1 position have respective pools of size q=r+1. Start with the following two flaws, all other endpoint incidences being allowed:

- One slot in the {0,1} pool misses the entry of **every** path of shore 0. Initially put this slot at the 1→0 position. Holding slots fixed makes that visit impossible, no matter how paths are assigned.
- One prescribed path of shore 1 misses **every** slot of the {1,2} pool at its entry. Initially place it at the 2→1 visit. Holding paths fixed makes that path impossible, no matter how slots are assigned.

Every other {0,1} position has 0 on its left, and every other {1,2} position with shore 1 has 1 on its left. Thus the only bad atoms associated with each flaw have total probability 1/q or 1/m respectively. The two atom families share no permutation variables. The weighted local condition holds, and the two flaws can be repaired by moving both the designated slot and designated path away from their rare positions. The maximum row or column defect for the initially fixed stage does not reveal that repair. The instance is a prescribed-template construction, not a claim that its fixed cover is minimum or that the underlying graph is tough.

These uses of permutation resampling and endpoint matching rely on the cited primary theorems; novelty or priority for the abstract methods is not claimed.
