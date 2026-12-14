# Reed’s conjecture: fractional proxy rounding with module surplus

14 December 2026. Structural integer-coloring transfer for arbitrary quotient graphs. This does not resolve Reed’s universal conjecture. Direct written self-audit only, without independent review, formal certification, or priority claim.

Use the modular substitution setup of [the substitution-surplus proof](PROOF.md). There are q quotient vertices in a nonempty Q; H_i are nonempty modules with integer color demands k_i=χ(H_i); G is their substitution; J is the clique proxy Q[K_(k_i)]. The exact equality χ(G)=χ(J) is the elementary palette reduction. Regard the fractional k-coloring problem on Q as a nonnegative weight x_I on each nonempty independent set I, with total incident weight at least k_i at vertex i, minimizing total weight. Write τ(k) for this value.

**Compressed fractional rounding.** One has τ(k)=χ_f(J). A fractional coloring of J projects each stable set to a stable set of Q and the demands sum to k_i, since no stable set contains two vertices of any one clique. In the reverse direction split each stable-set weight of Q uniformly across every choice of one proxy-clique vertex for each active module in that set; the load of each of those vertices is the module load divided by k_i. Thus the optima agree. A minimum-support optimal solution of the Q program has at most q positive terms. If more, their incidence columns in q rows are dependent. Perturb along a dependence: optimality forces the cost of this direction to be zero, since otherwise one of the two small perturbations improves the optimum. Increase its magnitude until one positive entry reaches zero; nonnegativity, vertex loads and cost are preserved. This contradicts minimum support. Rounding each of at most q positive weights up produces an integral multicoloring and increases total color count by less than q. Therefore

```
χ(G) ≤ ceil(τ(k)) + q − 1.
```

This bound is controlled by the number of modules, not the size of the expanded graph. The argument is existential and makes no polynomial-time claim for unrestricted Q.

**Local integer recovery.** Let L(X)=max_v(deg_X(v)+1+ω_X(v)), where ω_X(v) is the largest clique through v. McDiarmid’s [local fractional Reed theorem](https://web.math.princeton.edu/~pds/papers/quasireed/paper.pdf#page=2) gives τ(k)≤L(J)/2. Thus if L(G)≥L(J)+2(q−1), the ordinary and local rounded bounds both hold for G. One may instead use the sharper actual fractional cost criterion τ(k)+q−1≤L(G)/2. The module-surplus expression in the first proof computes the numerator difference at each module, and so can certify the gap without Q being claw-free or admitting the integer local bound. A simple sufficient condition is that every module’s local numerator difference is at least 2(q−1).

**Uniform replacements over an arbitrary quotient.** Suppose Q is connected and not complete, H is the identical inner graph, and write D=Δ(Q), W=ω(Q), R_Q=(D+1+W)/2, ε=R_Q−χ_f(Q)≥0. Write n,w,d,k for the order, clique number, maximum degree, and chromatic number of H, and δ=D(n−k)+(d+1−k)−W(k−w). The first proof gives δ≥0 and the ordinary Reed numerator of G is 2kR_Q+δ. Since τ(k,…,k)=k χ_f(Q), the rounding proof establishes Reed for G whenever

```
k ε + δ/2 ≥ q − 1.
```

In particular if ε>0 (strict fractional slack for the fixed quotient), **every sufficiently large inner graph by order**, regardless of structure, yields an exact Reed coloring. To see this with no assumption on how k grows, either k≥(q−1)/ε or k is bounded. In the latter case δ≥D n−(D+W)k grows with n, because D>0. This is an exact result for the expanded graph, not an asymptotic relaxation of its numerical bound.

**Exact denominator slices, including quotient ties.** Fix one rational optimal unit-demand fractional coloring of Q and let D₀ be a common denominator of its positive weights; such an optimum exists since the feasible polyhedron is rational and an optimum can be selected at a basic feasible point. If k is divisible by D₀, scale those weights by k to get an ordinary integral k-fold coloring of Q of size kχ_f(Q), attaining the fractional lower bound. Since δ≥0, the fractional Reed bound on Q proves the exact ordinary Reed bound on G for all such H even if ε=0. This does not assert that every remainder class modulo D₀ has no rounding loss; that point is left open here.

**Prior art and audit.** The fractional Reed bounds are classical [Molloy–Reed](https://page.math.tu-berlin.de/~felsner/Lehre/SemProbMeth/XX-Molloy%2BReed.pdf) and [McDiarmid, as stated by Chudnovsky–King–Plumettaz–Seymour](https://web.math.princeton.edu/~pds/papers/quasireed/paper.pdf). The fractional/multicoloring formulation and rounding a basic solution are standard; [King–Lu–Peng](https://epubs.siam.org/doi/10.1137/120882068) work with weighted local fractional bounds. The claim here is the exact integer recovery for graphs with arbitrary inner modules via the measured slack, not a new fractional theorem. [Peng–Wu’s dense result](https://zenodo.org/records/24991036) has separate degree hypotheses. Division in the fractional lifting counts every clique vertex evenly; rounding never lowers any demand; the +q−1 comes from a strict inequality before taking an integer ceiling. A fixed quotient's zero fractional slack and nondivisible weights are deliberately not resolved. No computation is used.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/85dc414fc545c7f79146964333dd071ef9f80e42/research/reed-fractional-surplus-rounding.md).
