# The pure inactive all-four rectangles are excluded by fixed-partner quadratic reciprocity

31 December 2026. Restricted ordinary vertex-deck closure for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). The remaining two complement-equivalent pure inactive configurations of the coupled full-row all-four two-rectangle discrepancy at walk corank four are impossible. Together with the [mixed closure](RANK-FOUR-TWO-RECTANGLES-MIXED-RECIPROCITY-CLOSURE.md), this excludes the last all-four full-rank signed core. Tiny rectangle types reduce by a literal transposition to rank at most two, as previously shown; care about the actual matched-card labeling is still required in that reduced rank-two analysis. Neither rank-two ambiguity at corank four nor the general conjecture is resolved here. Arbitrary graph order and exterior.

## 1. Exact local action facts

Use [the source-mask reduction](RANK-FOUR-TWO-RECTANGLES-SOURCE-MASK-FILTER.md) and [pure common-seven theorem](RANK-FOUR-TWO-RECTANGLES-PURE-COMMON-SEVEN.md). In the all-four rectangles let S=(x,y) and T=(z,w) be the two disjoint signed shores, each type containing two positive and two negative sites. K is exactly their four-dimensional span. All full responses lambda_i=(R1)_i, R=(tI−A)^(-1), are distinct, including those in the true exterior. Write a_i=R_ii, theta_i=a_i/lambda_i² and B_i=a_i/lambda_i. By the strict diagonal ratio lemma in the mixed closure, distinct full responses imply distinct theta.

Complement if necessary so both inactive incidence blocks are empty. Orient S,T so the target T coefficient between its two signed types is nonzero (at least one shore coefficient is nonzero by coupledness). Every omitted source site faces exactly two four-cycles on T and an involution on the complement. The signed rows are (+,+,-,-,+,+,-,-), and the forward and reverse incident words are both 12,12,3,3,192,192,48,48.

The direct [local certificate](two-rectangles-pure-reciprocity.js), using the original pinned quarter-turn, induced-mask and degree-order routines, checks the following refinements. They are necessary even without simultaneous exterior multiplicity feasibility:
- Across all 32 target action-support records with a fixed invariant induced target mask, nonzero target coupling, and one common full-degree order, there is **exactly one** allowed target permutation at every actual omitted source index. Same-sign mates in either source type have the identical target action. Opposite signs in either source type have inverse target actions. For one source type, these are two pure four-cycles (one on each target type); for the other, both cycles mix the two target types, with two sites of each in each cycle.
- In every one of these records, the symmetric residual word action maps the same-sign mate of the omitted site to the unique singleton neutral word, and the two opposite-sign sites of the *same* source type to a second common word of multiplicity two. The other source type maps to the two remaining repeated neutral words. The code checks all 1,792 actual surviving-source-word images in these records. Thus the fixed seven true exterior sites from the earlier theorem consist of e0 (singleton), e1,e2 (the same-type opposite-sign slots), and four other slots. The unordered set E={e0,...,e6} and these first three slots are common across all eight omissions.
- In the reverse direction, no nonzero coupling assumption is needed for the pure/mixed distinction: the global degree-order domain has eight orders, each with two lower-degree sites on a single type and six higher sites. Of the 256 possible action/omitted-index/common-order triples before induced-mask and count restrictions, the 128 incident-to-varying-type cases have two pure four-cycles, and the other 128 have two mixed four-cycles. Every pure four-cycle has opposite signs at opposite positions. In particular some reverse omission has two pure cycles.

All checks concern bounded structural local data, not vertex order. The common E set follows from exact full word multiplicities and actual exterior involution, not a choice of seven vertices per omission. Each omitted v in S exchanges every surviving site in S with its assigned E site in the actual outside involution.

## 2. A common same-partner interpolation identity

At a source omission v, suppose a surviving source site i is mapped by the actual exterior involution to e in E. The target reflection fixes S, E, v and 1 pointwise where appropriate, so the old card fingerprints at i,e are equal. As in the mixed closure,

    2 R_vi = lambda_v D_(i,e) + B_v (lambda_i−lambda_e),
    D_(i,e) = (a_i−a_e)/(lambda_i−lambda_e).

This follows from the two exact sum/difference identities for an equal paired card fingerprint. Suppose the reverse omission i maps v to the *same* e. Then the three points (lambda_v,B_v), (lambda_i,B_i), (lambda_e,B_e) are collinear over the real rational function field. To verify it, put C_i=(B_i−B_e)/(lambda_i−lambda_e), C_v=(B_v−B_e)/(lambda_v−lambda_e). Then D_(i,e)=B_e+lambda_i C_i. Substitute into the above formula and its reverse. Symmetry R_vi=R_iv gives

    (C_i−C_v) lambda_e (lambda_v+lambda_i−lambda_e)=0.

The last two factors have nonzero leading term 1/t, so C_i=C_v.

## 3. A single straight line for all eight source sites

For each of the two signed source types the sum of the two positive full lambdas equals the sum of the two negative lambdas because its signed direction is in K. The same equality holds for the B values: by the [common-seven response identity](RANK-FOUR-TWO-RECTANGLES-PURE-COMMON-SEVEN.md), h=1_S−1_E in M and (R h)_v=B_v (1^T R h) for every v in S. Weight by the signed direction and use 1^T R h nonzero (leading 1/t).

The two same-sign mates map to e0 in each other's omissions, by section 1. Section 2 puts the two plus points and e0 on a line, and the two minus points and e0 on a line. The two lines have the same midpoint of their source pairs. If they were distinct, their only intersection would be that midpoint, giving lambda_e0=(lambda_p+lambda_q)/2 for two source vertices p,q. This is impossible: it would put a nonzero constant-coordinate relation with exterior coefficient at e0 in K, whereas every K vector vanishes there. Thus the four points of this type and e0 are on one line B_i=C lambda_i+D. Its intercept D is nonzero, since otherwise theta_i=C for all four distinct full responses.

We next show that e1 and e2 also belong to this line. In the 2-by-2 grid of opposite-sign pairs in the type, each omission maps the two available opposite-sign sites bijectively to e1,e2. In the forward plus-to-minus assignment matrix each row has one of each label; in the reverse matrix each column has one of each. If there is a mutual same-partner pair, the two labels have equal agreement counts because each matrix has exactly two occurrences of each label. Hence both labels have a mutual pair, and section 2 puts both exterior points on the line.

It remains to exclude zero mutual agreements. Then the reverse assignment is the complement of the forward one in every cell; the forward matrix must be Latin (each row and column has one of each label). The directed choices of e1 therefore form a four-cycle of alternating source signs, with e2 chosen in the backward direction. Write r_i for the full lambda of its consecutive vertices (indices modulo four), E1=lambda_e1, E2=lambda_e2, E0=lambda_e0. Let

    U = E1 (B_e1−C E1−D),   V = E2 (B_e2−C E2−D).
    u_i = r_i U/(r_(i+1)−E1),   v_i = r_i V/(r_(i−1)−E2).

For any same-type sites of lambdas r,s, where the omission at r maps s to an exterior site of lambda e and value B_e, the equation in section 2 gives

    R_(r,s)=C r s + (D/2)(r+s−e)
             − r e (B_e−C e−D)/(2(s−e)).

Here R_(r,s) is notation for the full entry at those sites, not a new evaluation of R. Symmetry on a directed e1 edge and its reverse e2 edge gives

    u_i−v_(i+1)=D(E2−E1).

On the other hand R preserves K, and the signed type is one of the four disjoint signed directions. On this type its own restricted image is a single scalar k(t) times the signed direction. At a site i, add its diagonal and same-sign mate entry and subtract its two opposite-sign entries. Use a_i=C r_i²+D r_i, the formula for the same-sign mate with e0 on the line, and same-sign/ opposite-sign sums of lambda equal. The result is

    k(t) = D(E1+E2−E0)/2 + (u_i+v_i)/2.

It is independent of i. It follows that u_i+u_(i+1) is constant; hence u_i=u_(i+2). If U is nonzero this gives r_i/(r_(i+1)−E1)=r_(i+2)/(r_(i+3)−E1) for all i. The equal same-sign sums s=r_i+r_(i+2)=r_(i+1)+r_(i+3) yield

    r_(i+1)= E1 + ((s−2E1)/s) r_i.

The multiplier has leading limit zero at infinity because s has leading 2/t and E1 leading 1/t. It cannot have fourth power one as a rational function. The affine recurrence around the four-cycle thus forces all r_i equal, contrary to distinctness (subtract the recurrence at successive sites and iterate). If U=0, D(E2−E1) is nonzero, so V is nonzero and v_i is constant by the first relation. The same argument with reverse order and E2 gives the same contradiction. Thus zero agreements is impossible.

Each source type and e0,e1,e2 consequently lie on one line, and the two type lines are identical because they contain the distinct exterior points e0,e1. We have proved a common formula on **all eight source sites**,

    a_v=C lambda_v²+D lambda_v,    D nonzero.

No relation on the other four exterior B values is needed.

## 4. A common quadratic on the target shore

For full rational cross rows the actual target permutation at a source omission v restricts to a permutation p_v of the target sites themselves, with each old paired fingerprint matched to the new paired fingerprint at its successor. Use the [line-intersection row equation](RANK-TWO-LINE-INTERSECTION-CYCLES.md), whose derivation applies to any nonzero rational discrepancy row whose changed support is preserved by the actual matching:

    theta_v L_i − M_i = 2 (R'_vi−R_vi)/lambda_v,
    L_i = lambda_(p_v(i))−lambda_(p_v^(-1)(i)),
    M_i = D_(i,p_v(i))−D_(i,p_v^(-1)(i)).

The two distinct same-sign source sites v,h in either type have the *same* target action by section 1. Their full rational discrepancy rows also agree because R'−R has range in K and every K coordinate on those same-sign sites agrees. Subtract their row equations and use theta_v=C+D/lambda_v to obtain

    D L_i = 2 (R'_vi−R_vi),    M_i=C L_i.

Division by 1/lambda_v−1/lambda_h is legitimate because all full responses are distinct. This holds for the permutations from both source types. On every four-cycle of either permutation, the adjusted secant D_(i,j)−C(lambda_i+lambda_j) is constant along edges because M=C L. Integrating around each cycle gives an affine line for the points (lambda_i,a_i−C lambda_i²) on that cycle. For one omitted source type the two pure cycles give two lines, one for each target type. For the other omitted source type each mixed cycle contains two sites of each target type. Such a mixed cycle's affine line contains two distinct-lambda points from each of the pure lines, so all these lines coincide. Consequently on all eight target sites

    a_i=C lambda_i²+B lambda_i+A0.

The quadratic coefficient is the same C as on the source, and A0 is not yet assumed zero.

## 5. Symmetric average and the final contradiction

Let F=(R+R')/2. For omission v in S set N_T(i;v)=lambda_(p_v(i))+lambda_(p_v^(-1)(i)); for omission i in T define N_S(v;i) analogously from its actual source permutation. All permutations preserve their opposite shores, by the qualified eight-site motion theorem. The average of the two line-intersection abscissae at i, on the predecessor and successor lines, gives

    a_v (r_i+r'_i)/2
       = lambda_v/4 [(theta_v−C)(2lambda_i+N_T(i;v))−2B],

using the target quadratic secants D_(i,j)=B+C(lambda_i+lambda_j). This is exactly the earlier common-matching average formula and follows directly by averaging the two intersections. Subtract from a_v lambda_i/lambda_v and use the source formula to get

    F_vi=C lambda_v lambda_i + B lambda_v/2
           + D (2lambda_i−N_T(i;v))/4.

Repeat from the reverse omission i. Put D_i=lambda_i(theta_i−C)=B+A0/lambda_i. The source quadratic secants use D, and give

    F_iv=C lambda_i lambda_v + D lambda_i/2
           + D_i (2lambda_v−N_S(v;i))/4.

By symmetry,

    D_i N_S(v;i)=2(D_i−B)lambda_v+D N_T(i;v).

Now select a reverse omitted site i with two pure source four-cycles, which exists by section 1 even if the source's within-shore coupling is zero. For two opposite vertices v,h on either pure source cycle, N_S(v;i)=N_S(h;i). Also N_T(i;v)=N_T(i;h), since v,h belong to the same source type and the target actions on its opposite signs are inverses (and on same signs identical). Subtract; their full lambdas are distinct, so D_i=B and hence A0=0. Furthermore B is nonzero: otherwise theta_j=C for every target site j, impossible by the strict diagonal ratio lemma.

The symmetric equation therefore says that N_S(v;i) is constant as v ranges over the four sites of either pure source cycle, because N_T(i;v) depends only on its source type. On a pure four-cycle this makes the two opposite-pair lambda sums equal. But the signed lambda balance on that type equates the two same-sign sums, and its opposite sites have opposite signs by section 1. These two linear equalities force two of the four lambdas equal (subtract the equalities in the cyclic order). Contradiction.

Thus no pure all-four coupled full-row rectangle is an ordinary-deck candidate.

## 6. Audit, scope and attribution

The local certificate is deliberately a relaxation, checked without arbitrary exterior bounds: a common degree-order pattern and one actual target induced mask suffice for the uniqueness of action in the nonzero-coupling direction; the reverse pure/mixed condition requires no within-shore coupling. All fixed neutral words are true full exterior multiplicities by the earlier common count result. The new collinearity uses the same old full resolvent, because the target reflection fixes the relevant source/exterior coordinates before the actual outside involution matches them. No assumption is made that a same-sign pair maps to itself; the singleton external partner is essential. The midpoint obstruction uses the exact known K at corank four with zero exterior projections. The alternating-cycle exclusion uses the signed-coordinate diagonal of R on K, not an unproved local graph symmetry. Both interpolation and average equations divide only by nonzero distinct full-response differences or functions whose leading coefficients are given. The two pure/mixed target actions come from the same actual graph and common degree partition; the reverse action need not be fixed. The final contradiction does not assume that all exterior responses lie on the line, or that both midpoint blocks have nonzero coupling.

The established restricted result eliminates the final all-four full-rank branch. Combined with the earlier signed-core ledger, every aligned rank-four candidate is excluded except configurations reducible by an actual vertex relabeling to a rank-two discrepancy. That relabeling preserves the deck and full walk space, but on any transposed repeated-response pair it need not preserve the original per-index assignment of truly isomorphic cards; the rank-two argument must explicitly account for this possible swap rather than silently assuming a new matched labeling. General corank-four reconstruction and the Kelly–Ulam conjecture remain open.

Credit [Stanić](https://doi.org/10.26493/1855-3974.3666.43a), [Wang–Wen–Guo](https://arxiv.org/abs/2408.02488), prior paired-fingerprint and common-seven methods, [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) earlier low-corank program, and [Rutz](https://aixiv.online/abs/2612.12018) potential overlap in all-distinct full walk sequences. Full retained earlier arguments inaccessible in the bounded review, no validity or priority conclusion. Direct written self-audit and exact structural verifier only; independent mathematical review and formal verification absent. Retain on research.
