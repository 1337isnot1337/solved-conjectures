# Reed’s conjecture: eventual periodicity on affine blow-up rays

14 December 2026. Exact structural statement for all sufficiently large points on an arbitrary affine integer weight ray of a fixed quotient. Not a resolution of Reed’s general conjecture. Direct written self-audit only; no independent review, formal certification, or priority claim.

Fix a finite quotient Q, nonnegative integer vectors a,b, not both zero, and clique sizes k(t)=a+t b for integer t≥1. Let χ_t be the chromatic number of this clique substitution and R_t its ordinary rounded Reed bound. The same assertions hold if R_t is instead the rounded local Reed bound. The support S is fixed for t≥1; work throughout in Q[S].

**Theorem.** The truth of χ_t≤R_t is eventually periodic. More precisely, choose a positive integer D clearing the denominators of one optimal fractional coloring with demand b. For large t, either every substitution satisfies the chosen bound, or the exact integer excess χ_t−R_t is nonincreasing and eventually constant separately in each residue class modulo D. If the leading slope of the unrounded Reed bound is strictly above the fractional-coloring slope, the first case holds. No claim is made that all eventual constants are nonpositive in the equality case.

**Proof.** The unrounded numerator, before division by two, eventually has form L_t=t L_1+L_0 with integer L_0,L_1. In the ordinary case it is the sum of a maximum of the closed-neighborhood linear forms over centers in S and a maximum of clique-weight forms; each maximum eventually selects a largest slope and, among ties, a largest intercept. In the local case it is a single maximum over center–clique pairs, with the same property. The slope L_1 is the corresponding numerator evaluated at b using all centers of S, including centers with b_i=0.

Let τ(k) be the fractional demand optimum on Q[S]. By LP duality, it is max over feasible y≥0 of y·k with sum over each stable set at most one. The dual is a compact polytope (singletons bound each y_i≤1) with finitely many vertices. Thus τ(a+t b) also eventually has the form t τ(b)+c for a constant c: pick the maximum dual slope and then its largest intercept. By the ordinary or local fractional Reed inequality for the clique substitution with weights b, 
```
τ(b) ≤ (actual numerator at support of b)/2 ≤ L_1/2 .
```
If b is zero the sequence is constant and the conclusion is immediate. A zero module with positive a_i may still appear among the forms defining L_1; it can increase L_1 but cannot decrease the maximum over the actual support of b. This is the reason to keep the support distinction.

By the [compressed fractional rounding bound](FRACTIONAL-SURPLUS.md), χ_t≤ceil(τ(k(t)))+|S|−1. If τ(b)<L_1/2, the difference of slopes eventually absorbs this constant and gives the exact rounded Reed bound for every large t.

Otherwise τ(b)=L_1/2. Clearing denominators with D gives χ_(Db)(Q)=D τ(b), an integer, because scaling an optimum fractional coloring gives an integer multicoloring meeting the fractional lower bound. Weighted colors are subadditive under adding demands by disjoint palettes, so χ_(t+D)≤χ_t+D τ(b). For all large t the linear numerator gives R_(t+D)=R_t+D τ(b), since the added amount is an integer. Hence χ_(t+D)−R_(t+D)≤χ_t−R_t. The lower bound χ_t≥τ(k(t))=t τ(b)+c shows that the excess is bounded below uniformly, since R_t differs from t τ(b)+L_0/2 by at most one. Therefore the integer excess eventually stabilizes in each residue class. Reading its sign gives the eventual periodic truth value. This is for a fixed quotient and fixed affine ray, not a uniform statement over all graphs.

**Attribution and scope.** The coloring LP, subadditivity, and ordinary/local fractional Reed inequalities are standard; see [Molloy–Reed](https://page.math.tu-berlin.de/~felsner/Lehre/SemProbMeth/XX-Molloy%2BReed.pdf) and [McDiarmid as stated in Chudnovsky–King–Plumettaz–Seymour](https://web.math.princeton.edu/~pds/papers/quasireed/paper.pdf#page=2). The affine-ray statement is narrower than general semilinearity in integer programming; its extra information is the explicit fractional slope dichotomy and a denominator period with monotone integer excess in the equality regime. It is compatible with the [finite all-weights quotient test](FINITE-BLOWUP-CONES.md) but does not by itself certify any equality residues as passing. No computation is used.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/d17b9ef49c25e1ed81020b93f3a1343d9a6fffba/research/reed-affine-blowup-periodicity.md).
