# Chvátal’s toughness conjecture: mixed routing with circular-interval boundaries

**Scope and audit.** Conditional Hamiltonicity with a clique separator, receiver boundaries that are arcs in one cyclic order, and a strict terminal cut budget at incompletely attached shores. This includes arbitrary crossings and unboundedly many shores. Written self-audit and finite replay only; no independent review, priority claim, Lean proof, or resolution of the conjecture.

## Statement

Let t≥2 be an integer and G a t-tough graph. Let S be a clique separator with at least two shores. Split the shores into a nonempty anchored class and a receiver class. In each anchored shore H fix a vertex-disjoint spanning path cover. Put one token at each endpoint and two at a singleton. For each set Y of terminal vertices in that shore and every component Z of H[Y] require

    |N_H(Z)∖Y| + w(Z) + ceil(w(Z)/(t−1)) ≤ t,

where w(Z) is the number of terminal tokens on Z. In particular w(Z)≤t−1. Every receiver i has a fixed p_i-path cover, attaches completely to its own actual boundary B_i⊆S, and satisfies p_i≤δ_i=max_W(tω(H_i−W)−|W|). Assume every B_i is a consecutive arc of one cyclic order of S, including possibly all S. The boundaries may cross and there is no bound on their number or on the anchored path count. **Then G is Hamiltonian.**

In particular anchored shores can be arbitrary graphs of internal maximum degree d with minimum path covers if t≥max(3,2d+1). Indeed endpoints of different paths are nonadjacent, since an edge between them merges the paths. A selected terminal component is a single terminal (cost at most d+2 before the extra unit) or an adjacent pair of endpoints of one path (cost at most 2d). In all cases w≤2, and the strict term is one for t≥3. For d≤1 the connected anchored shore has at most two vertices and its pre-slack cost is at most two. The charge inequality for arbitrary-internal receivers is automatic in a smallest integer-tough counterexample, by the earlier shore-cover comparison; it need not be assumed to follow directly from toughness in an arbitrary graph. If the receiver class is empty, the previous separate terminal allocation theorem applies.

## Trim the receiver lists by one end

Use the cyclic order on S as a directed cycle and write s⁺ for the next port after s. Define B_i^-={s∈B_i:s⁺∈B_i}. This deletes just the last element of a proper arc; all of S remains unchanged. Allocate globally distinct real slots to the anchored endpoint tokens (at genuine neighbors) and p_i tokens of each receiver (now to B_i^-). We prove Hall by contradiction.

Choose an inclusion-minimal X⊆S violating the list form of Hall: the number of tokens all of whose options lie in X exceeds |X|. Write I for the deficient receivers (those with B_i^-⊆X) and Y for the deficient anchored terminals in each shore. A singleton contributes both its tokens or neither. Suppose I is nonempty. Form the intersection components of {B_i:i∈I}; their unions L_1,...,L_c are disjoint. Let R be the union of all B_i^- of this family, so R⊆X, and R_j=R∩L_j. Each R_j contains all but at most one port of L_j: the union of the cyclic edges internal to the original arcs in this component is connected on L_j, because the intersecting arcs are individually connected. It is a directed path along the cycle or the entire directed cycle; only the end of a path lacks an outgoing edge. Necessarily |B_i|≥δ_i+t≥2t by the separated-shore cut, so every trimmed list is nonempty and R is nonempty.

For each component j, delete L_j plus maximizing W_i inside its receivers. All receiver fragments survive detached, and at least one anchored shore remains as an extra component. Thus |L_j|≥t+Σ_{i in j}δ_i, and

    |R| ≥ Σ_{i∈I}p_i+(t−1)c.

Let z be the number of counted anchor tokens with at least one option in R. Removing R from X loses all counted receivers, and loses exactly those z anchor tokens (the initial absence of a token cannot be reversed when X shrinks). Minimality of X therefore gives |X|−|R|≥w(Y)−z. Combining this with |X|<w(Y)+Σ_{i∈I}p_i gives

    z > |R|−Σ_{i∈I}p_i ≥ (t−1)c.

Now enlarge X to X^+=X∪⋃_{i∈I}B_i, adding at most c ports. Delete X^+, the same maximizing W_i in receivers, and all neighbors outside each Y in its anchored shore. The receiver fragments and the components of each induced Y are all detached, because selected real terminal neighborhoods lie in X and all selected receiver boundaries lie in X^+. There are at least two surviving counted components even if all S was removed: z>t−1 and every terminal component has w≤t−1. For every terminal component the strict budget pays its outside deletion costs and w tokens, plus at least w/(t−1) extra. The sum of these extras is at least w(Y)/(t−1)≥z/(t−1)>c. Toughness, after cancelling the internal deletion costs, gives

    |X|+c ≥ |X^+| ≥ Σ_{i∈I}δ_i + w(Y) + Σ_Z ceil(w(Z)/(t−1)).

This contradicts the assumed Hall violation. If I is empty, use the same terminal cut with X unchanged and no receiver terms. For proper X, a surviving S port supplies an extra component whenever a counted terminal survives; if X=S then every receiver with a list would have been selected, so there are only anchored shores and all their terminals are counted, giving at least two surviving components. A zero deficient demand is immediate. Hall holds in each case.

## Keep the useful directed gaps

In the cyclic S order delete the outgoing natural edge after each port actually assigned to an anchor endpoint. The remaining natural-edge chains each have exactly one anchor slot, at their end; consecutive anchor slots simply give a chain of length one. Join these chain ends by their prescribed abstract anchor pairs. Since pairs are disjoint and each chain supplies one paired end, they make disjoint longer paths, not cycles. Their free ends lie in S, so join the paths cyclically through the clique. Expand the anchor pairs to the actual anchored paths. A receiver token assigned to s∈B_i^- is at a nonanchor slot, so the directed natural edge ss⁺ still exists in this route, with both endpoints in B_i. Different receiver tokens choose different tails and hence different edges, even when the edges share one port. Replace each such edge with its designated receiver path, using its two actual complete attachments. This yields one Hamilton cycle, not a disconnected cycle cover.

If there are no anchors the same trimmed technique works under the separate condition Σ_i p_i≤|S|−1: apply the arc-component union argument inside any receiver family; whenever its component union is proper or excludes a receiver, the cut has an extra S port or extra shore and pays t, and if one component contains every receiver and covers all S the assumed one unit of global slack pays its loss. The untouched natural S cycle then supplies the edges. This does not settle the no-anchor tight case, nor does the mixed theorem remove its strict terminal slack.

## Attribution and limits

The separate real endpoint allocation and nonstrict terminal budgets are the starting point of the repository’s [separator-attachment proof](https://itsdavis.com/solved-conjectures/results/chvatal-toughness/separator-attachments/). The older [laminar routing result](https://github.com/1337isnot1337/solved-conjectures/blob/d2e501952a2a69fe5f856d6a6fcbde492b4001f9/research/chvatal-toughness/ACTUAL-BOUNDARY-COMPRESSION.md) changes port order using a boundary hierarchy; the present proof instead fixes a cyclic order, truncates the receiver lists, and repays each missed cluster through terminal slack. A receiver arc family is not an interval-graph assumption on G: the receiver interiors are arbitrary subject to p_i≤δ_i, and anchor incidences may be incomplete. Compare [Keil on interval graphs](https://doi.org/10.1016/0020-0190(85)90050-X) and [Liang–Blum on circular-convex bipartite graphs](https://doi.org/10.1016/0020-0190(95)00145-3); their graph classes differ from a mixed separator with actual incomplete anchor attachments. Neither is used as an independent verification. The proof uses [Hall’s theorem](https://doi.org/10.1112/jlms/s1-10.37.26). No claim of global priority is made.
