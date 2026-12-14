# Bermond–Thomassen: exact large-degree packing for an arbitrary acyclic quotient template

**Status:** completed structural theorem at the exact threshold, not a resolution of unrestricted Bermond–Thomassen. One uniform bound works for every quotient of the specified order with arbitrary module weights; no coloring, planarity, or comparability of module sizes is assumed. Direct written self-audit only; no independent mathematical review, formal certification, or priority claim.

## Statement

Let Q be a finite simple loopless digraph on q≥1 vertices. For each i choose an arbitrary nonempty acyclic digraph on w_i vertices. Replace i by that module and replace every arc ij of Q by all arcs from module i to module j. The resulting digraph D has minimum out-degree d equal to the least, over i, of the sum of w_j over out-neighbors j of i in Q. Indeed, every vertex of a module has that many exterior out-neighbors, and each nonempty acyclic module has an internal sink attaining this exterior degree.

If d≥2q^{q+1}, then D has at least ceil(d/2) vertex-disjoint directed cycles. In particular, d≥2k−1 forces k cycles in this large-degree regime for every quotient Q. Equivalently, a failure of the conjecture at large d cannot have any such acyclic complete-substitution presentation with 2q^{q+1}≤d. The quotient may grow with d subject to this bound. The bound is not asserted to be sharp.

## Step 1: strictness for positive degree

For an ordinary finite simple loopless digraph with minimum out-degree d≥1, the fractional directed-cycle packing value exceeds d/2. This is the [strictness deduction](https://github.com/1337isnot1337/solved-conjectures/blob/9857300f785c524575d1ec1300e2f8dab9322d1a/results/bermond-thomassen-digons/STRICT-FRACTIONAL.md) from Bang-Jensen–Wang–Wang Theorem 5.2 and their ball-growing Lemma 5.1; it is important here that the inequality is strict.

For completeness, the source theorem gives the weak bound. Choose a smallest-order equality example among all degrees and an optimal fractional feedback weight y. Degree one is immediate. A terminal strong component inherits the degree and no more weight, so the weak bound forces equality there unless the component is the whole graph. Deleting a vertex of weight at least one half would likewise force a smaller equality example at degree at least d−1. Thus all weights are less than one half and the digraph has no digon. A zero-weight vertex could be bypassed: give each predecessor all the successors of that vertex. No loop is created, each still has at least d out-neighbors, and new cycles lift to closed walks without any extra weight. The restricted weights are still feasible, so this would give a smaller equality case. Now all weights are strictly between zero and one half. The ball-growing lemma gives a nonempty proper set U whose exterior successors lie in a set S with `|S| ≤ 2y(V∖U) < d`. Therefore U has positive minimum out-degree d_U≥d−|S|. Weak bound and minimality give `2y(U) > d_U`, contradicting `d ≤ d_U+|S| < 2y(V)=d`. The source lemma's truncated shell interval contributes at most, not necessarily exactly, the vertex weight; the inequality used in its averaging argument is unaffected.

## Step 2: rational and zero capacities

For a nonnegative vector w on Q, write d(w) for its least out-neighbor weight sum over all q quotient vertices. Write F(w) for the maximum fractional total number of simple quotient cycles, using at most w_i total at each quotient vertex. If w is rational and d(w)>0, then
`F(w) > d(w)/2`.

To prove this, multiply by a positive integer to make w integral. Delete all zero-weight vertices of Q first; the remaining weighted out-degree at every retained vertex is unchanged because the discarded vertices carry zero weight. The least on the retained set can only increase. Blow up each retained vertex into a nonempty independent set of the assigned size. The blown-up digraph has ordinary minimum out-degree at least the scaled d(w). Project each original directed cycle to its closed quotient walk and pick any simple directed cycle in that walk. The resulting fractional multiset is feasible on the quotient: each use of a retained quotient vertex can be charged to a different visit within the corresponding lifted cycle, and total use of physical vertices in each module is at most its size. Keep the same coefficient even if a quotient vertex is used fewer times by the shortened cycle. Strictness in the amplified digraph and division by the scale prove the assertion. No strict claim is needed when d(w)=0.

## Step 3: a relative gap uniform in every weight profile

Let P be the set of fractional quotient feedback weights x with all entries between zero and one and x(C)≥1 for every simple directed cycle C. This bounded polytope gives the dual optimum F(w) by LP duality. The upper bounds by one do not alter the minimum: any feasible feedback weights can be truncated coordinatewise at one and remain feasible. The finite set of extreme points of P has rational coordinates with a common denominator at most q^{q/2} for each individual point. Indeed one can use q linearly independent tight equations with integer right-hand sides and coefficients in {−1,0,1}; each row has Euclidean norm at most sqrt(q), so Cramer’s rule and Hadamard’s inequality give that bound.

For each quotient vertex i consider the normalization polyhedron of all w≥0 with its out-neighbor weight precisely one at i and at least one at every other vertex. Empty normalization regions are ignored. Each such polyhedron is pointed because it is contained in the nonnegative orthant. For every extreme feedback weight x, minimizing x·w over that region has a finite attained optimum at a vertex: the objective is nonnegative and the region is a nonempty pointed polyhedron. The minimizing weight vertex w* is rational with a common denominator at most q^{q/2} by the same determinant bound, this time on tight equations of its normalization region.

At this vertex d(w*)=1, and Step 2 gives `x·w* ≥ F(w*) > 1/2`. The positive difference x·w*−1/2 is a rational number with denominator at most 2q^q, using the product of the two common denominators. It is consequently at least 1/(2q^q). This bounds the linear objective everywhere on that normalization region, for every extreme x. Given arbitrary real nonnegative capacities with d(w)>0, scale by d(w) and choose a region at any minimizing vertex of Q. Minimize over the extreme feedback weights to obtain the uniform inequality
`F(w) ≥ d(w)/2 + d(w)/(2q^q)`.
The use of zero coordinates at the corners is essential: Step 2 handled them by deleting zero-capacity modules. There is no required lower bound on the smallest nonzero module, and no ratio assumption.

## Step 4: integer rounding and lifting

The packing LP has q capacity inequalities. An extreme optimum has at most q positive cycle variables, since any greater number of positive columns would admit a nonzero perturbation in the kernel of the q capacity rows. Round all cycle coefficients down. Feasibility is maintained and the total loss is strictly less than q, so there is an integral quotient packing of size greater than
`d(w)/2 + d(w)/(2q^q) − q`.
When d(w)≥2q^{q+1}, this gives at least ceil(d(w)/2) cycles. Choose distinct actual vertices of each module for the occurrences of that module in the resulting multiset. The complete inter-module arcs give vertex-disjoint directed cycles in D.

An explicit algorithm can enumerate all simple cycles of Q, solve the finite rational LP, and round. The enumeration has at most q^{q+1} candidate ordered tuples, a polynomial bound in the size of the *expanded* digraph whenever the stated degree condition holds, as d is at most the expanded order minus one. This is not a claim about the complexity of recognizing a quotient presentation from an arbitrary unlabeled graph.

## Attribution and limits

The conjecture originates in [Bermond and Thomassen](https://doi.org/10.1002/jgt.3190050102). The strict fractional input uses [Bang-Jensen, Wang and Wang, §5](https://arxiv.org/html/2610.11517v1#S5) and the repository strictness argument. Their general asymptotic integral bound has a positive additive error; this proof gets the exact threshold on the stated substitution class by amplifying the strict fractional gap on the finite-dimensional quotient. Standard LP duality, basic feasible solutions, and determinant bounds are not claimed as new. A targeted prior-art search found the asymptotic bound, edge-capacitated arc results (a different model), and special structured quotient classes, but did not establish priority for the uniform arbitrary-profile acyclic quotient statement.

Direct audit checked normalization when some corner capacities vanish, common rather than coordinatewise denominators, attainment on a pointed but unbounded region, aggregation of projected cycles, and that acyclic module sinks realize the actual minimum out-degree. This is a self-audit, not a formal proof certificate or independent review.
