# Bermond–Thomassen: exact high-degree packing with few outgoing neighborhood types

**Status:** completed structural theorem for arbitrary incoming neighborhoods, with integer vertex capacities and a graph-input algorithm in the ordinary unweighted case. The unrestricted conjecture remains open. Direct self-audit only; no independent mathematical review, formalization, or priority claim.

## Statement

Let D be a finite simple loopless digraph with h distinct open out-neighborhoods, and let w assign nonnegative integer capacities to its vertices. Write d for the minimum, over vertices, of the total capacity of their out-neighbors. If h≥2 and
`d ≥ 2h^h(h−1)^2`,
D has an integral multiset of directed cycles of size at least ceil(d/2) respecting w. Taking all capacities equal to one gives the exact Bermond–Thomassen conclusion whenever d≥2k−1 in this degree regime.

Vertices in the same outgoing type need not have identical incoming neighborhoods. The proof compresses transitions between types, not vertices into complete modules. All h and d vary; the degree bound is not claimed sharp.

## Relative fractional gap based only on outgoing types

Let F(w) be the fractional vertex-capacity packing optimum in D. Use the [quotient-amplification strictness input](ARBITRARY-QUOTIENT-AMPLIFICATION.md): for rational nonnegative weights with positive weighted minimum out-degree, F(w)>d/2. The input follows by scaling and independent blow-up from strict ordinary fractional packing; zero-capacity vertices are discarded.

Normalize each of the h distinct out-neighbor sums to be at least one, with equality at one specified type attaining the minimum. In a nonempty normalization region, every extreme weight vector w* has at most h positive entries. Indeed, any positive support larger than h gives a nonzero perturbation in the kernel of the h different neighborhood rows, keeping all their sums fixed and staying nonnegative in both signs for sufficiently small steps. On a support of size s≤h the common denominator of w* is at most s^{s/2}, by Cramer’s rule and Hadamard's bound on the tight neighborhood equations.

For this profile the cycle packing is the packing on its positive support: any cycle containing a zero capacity cannot occur. That induced subgraph has weighted minimum out-degree at least one, because its positive predecessor rows lose only zero-capacity out-neighbors. A minimizing fractional feedback weight x on this induced subgraph can be chosen at an extreme point of the cycle-covering LP in the unit cube, with common denominator at most s^{s/2}. This and fractional strictness show that `F(w*)−1/2 ≥ 1/(2h^h)`.

Now fix any feasible fractional feedback vector x for the original graph. The objective x·w is nonnegative on a normalization region and attains its minimum at a vertex of that pointed region. There, it is at least F(w*) by duality, so it is at least `1/2+1/(2h^h)`. This is true for every feasible x and every nonempty active region. Scaling and minimizing over x establish
`F(w) ≥ d/2 + d/(2h^h)`.
The dimension used in the denominator bound is the support dimension h, not the order of D.

## Compressing transition demands

Let T_i be the vertices of outgoing type i and N_i their common out-neighbor set. No member of T_i belongs to N_i: if any did, its own row would include itself, giving a loop. Form a loopless type digraph with arc ij when N_i contains a member of T_j.

Use nonnegative variables X_C on the simple directed cycles C of the type graph and Z_{i,v} whenever v lies in N_i. For each type arc ij impose
`sum_{C containing ij} X_C = sum_{v∈T_j∩N_i} Z_{i,v}`.
For each actual vertex v impose `sum_i Z_{i,v} ≤ w_v`. The objective is sum of the X_C.

Project each directed cycle in an actual fractional packing to its closed type walk. Select a simple type cycle from that directed walk. For each selected type transition, assign its coefficient to the actual destination of one corresponding occurrence of that transition in the original cycle. This uses no vertex beyond those in the original cycle and no more than one occurrence of each of its vertices. Summing these contributions gives a feasible type LP packing of the same total value; in particular the model optimum is at least F(w). Conversely, a fractional allocation Z can be lifted by independently choosing actual eligible targets at each transition of a type cycle, with probabilities proportional to their contributions to that transition demand. The directed cycle uses each type once, so all chosen vertices within a copy are distinct. For each actual vertex the resulting weight of copies through it is exactly the supplied aggregate allocation. Thus the two fractional optima agree (the lower bound direction alone would suffice).

Choose an extreme optimum of this finite pointed LP. The vectors of the X_C columns in its transition equations are circulations on the type graph, viewed if necessary inside the complete loopless directed graph on h nodes. The ambient space of such circulations has dimension h(h−1)−(h−1)=(h−1)^2. If more than that many X_C were positive, a nonzero kernel perturbation of only those variables would preserve all transition equalities, all capacity constraints, and nonnegativity in both signs. This contradicts extremality. Consequently flooring all X_C loses strictly less than (h−1)^2 in objective.

The new integral transition demands are componentwise no larger. Scale the old allocations separately for each transition so their sums agree with the new demand (use zero when the new demand is zero). This gives fractional feasibility for assigning the demand incoming to each destination type. For each destination type independently, a bipartite network joins the incoming types to eligible actual vertices, with the integral transition demands and integral vertex capacities. The fractional feasible allocation implies an integral one by flow integrality. Assign the resulting vertices to the corresponding type-cycle copies. An occurrence assigned to type i has arcs to every eligible target in N_i, regardless of its own preceding type. Thus the actual cycles are valid and the capacity constraints are satisfied.

The final cardinality is greater than `d/2 + d/(2h^h) − (h−1)^2`. Under the stated degree floor it is at least ceil(d/2). No arcs beyond the actual common out-neighborhoods are assumed.

## Adjacency-rank refinement

Let r be the rank over the reals of the original adjacency matrix. The same normalization proof replaces h by r in the relative-gap term, because the neighborhood constraints have total row rank r. An extreme normalized weight has support at most r by the same kernel argument, so the product of common denominators is at most r^r. The transition rounding is unchanged. Thus the sufficient condition improves to `d ≥ 2r^r(h−1)^2`. In particular bounded adjacency rank is enough on its own: select r independent columns. Restriction of a full binary row to these columns determines it, because every other column is their linear combination. There are at most 2^r distinct row restrictions, so `d ≥ 2r^r(2^r−1)^2` is an explicit degree floor depending only on the rank. Degree positive rules out rank zero. The polynomial-in-order algorithm statement below uses the original h-based degree condition; the rank refinement does not require that enumeration bound.

## Robust version for one-sided perturbations of the outgoing rows

Let D⁺ be an allowed-arc template as above, with h outgoing types and adjacency rank r, and let its weighted minimum out-degree be d⁺. Keep the vertices and integer capacities, and permit missing arcs. For each source vertex v of type i and each destination type j, assume that the **total capacity** of vertices in N_i∩T_j that v fails to reach is at most t, where t is a nonnegative integer. There is no requirement on the number of sources that miss an individual target vertex. With unit capacities this just bounds the number of omitted out-neighbors per destination type.

Let R=(h−1)^2. If
`d⁺ ≥ 2r^r(2t+1)R`,
then the perturbed graph still has at least ceil(d⁺/2) cycles respecting the capacities. In particular, when it has no extra arcs its own weighted minimum out-degree is at most d⁺, so the exact conjectural threshold follows in this regime. Extra arcs are harmless for the conclusion in terms of d⁺.

Apply the type packing and integral destination assignment in D⁺. The size before any lifting losses exceeds `d⁺/2+d⁺/(2r^r)−R`. Keep the assigned target slots as disjoint pools indexed by the incoming type transition ij (with separate slots for each allowed use of a capacitated vertex). For each positive cycle type, discard exactly 2t of its integral copies, or all if there are fewer. At most 2tR cycles are discarded in total, because the extreme type packing had at most R positive cycle variables. Any transition still in use lies on at least one cycle type with a surviving copy; that type alone has already freed 2t slots from this transition's original pool.

Lift surviving cycles separately. Every pool they need has at least 2t+1 unused slots immediately before the current cycle. At the cyclic closing step, look at the pool used for the incoming transition to the start type and the pool used for the incoming transition to the last type. Each last-pool slot fails to reach at most t first-pool slots, by the missing-capacity assumption and eligibility for that transition. Thus averaging gives a first-pool slot reachable from at least t+1 last-pool slots. Choose it, proceed from the start through the intermediate pools (each step excludes at most t slots), and close using one of the t+1 return candidates, of which at most t are excluded by the previous vertex. Simple type cycles have different types, so no physical vertex is repeated within a cycle, including a two-type cycle. Different slots at one physical vertex across cycles respect its original capacity. After the loss of at most 2tR, the displayed degree bound puts the final packing above d⁺/2. This improves the scope of the near-complete-module argument because eligibility inside a destination type need not be uniform across all predecessor types.

## Algorithm and relationship to other results

Group the actual rows by their out-neighbor sets. Enumerate the simple cycles of the type graph, solve the exact rational type LP, floor the basic solution, and solve the destination flows. In the unweighted degree regime above, enumeration is polynomial in the order of D: there are at most h^{h+1} ordered candidate tuples, and for h≥2 this number is at most 2h^h(h−1)^2≤d. The type graph arcs and allocation variables are obtained directly from the original graph. For arbitrary binary-encoded capacities the same algorithm is polynomial for fixed h; no claim of polynomial-time cycle packing in unrestricted digraphs is made.

One can refine (h−1)^2 to the dimension of the span of type cycle incidence vectors. The acyclic-template result uses a different rank bound and also handles large modules with one-sided missing cross-arcs; the present theorem instead handles arbitrary incoming adjacency when outgoing rows coincide. Simple cycle shrinkage and integral transport are standard ingredients. Targeted prior-art searches found [Bang-Jensen, Wang and Wang's general asymptotic bound](https://arxiv.org/html/2610.11517v1), but no unrestricted exact solution or independently confirmed matching theorem for this precise outgoing-type regime. The original conjecture is [Bermond and Thomassen](https://doi.org/10.1002/jgt.3190050102).

Direct audit checked the anchor support at normalization vertices, denominator bounds after zero deletion, the two directions of projection including nonconsecutive type repetitions, the circulation-rank argument, integer allocation after flooring demands, and the robustness loss through disjoint transition pools. Supplementary numerical LP checks agreed within solver tolerance on 296 generated graphs and their type models, and the floored allocations realized 2,392 integral cycle copies. Supplemental pool simulations lifted 37,906 surviving copies across 520 instances after reserve deletions per positive cycle type. These are checks, not a substitute for the proof. 

Research provenance: [exact receipt](https://github.com/1337isnot1337/solved-conjectures/blob/55e8ba78cbb178da906d3fb2fbb49b631b388569/research/bermond-thomassen-outgoing-neighborhood-types.md), blob `b478d09a3857a08f214f5aabf847c9c37f91c6c3`.
