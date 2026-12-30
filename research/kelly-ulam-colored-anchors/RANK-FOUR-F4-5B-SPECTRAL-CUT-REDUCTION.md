# Two possible spectral cut structures for 5b

30 December 2026. Structural partial result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), F4:01246 (5b), common ordinary walk corank four and aligned rank-four discrepancy. The scalar branch is impossible; three-root and four-simple-root branches each have exactly one remaining simple-projection cut template. This is a uniform reduction, not a reconstruction theorem for this core. Arbitrary type multiplicities, graph order and exterior. Self-audited; no independent review or priority claim.

## 1. Circuit plus leaf

From the [F4 coordinate table](RANK-FOUR-F4-F5-PENCILS.md) take signed types a,b,c,d,e corresponding to g,k,h-k,-(h+g),f. Their unique row relation is a+b+c+d=0 (in this statement referring to the row evaluations; the indicator columns are independent). Thus K consists exactly of signed coefficient vectors q with q_a+q_b+q_c+q_d=0 and q_e unrestricted. Write a,b,c,d,e also for the signed indicators. In these coordinates D has nonzero entries

    ab=+1, ac=-1, ae=-1, bd=-1, cd=+1, ce=+1.

All other pairs zero, and diagonal zero. Equivalently

    D=-(a-b) odot (c-d)+(a-c) odot (b-d-e).

The unique triangle is a-c-e, of positive sign product. Hence tr(D³)=6 n_a n_c n_e>0, with n_t the positive type sizes. This excludes a common scalar quadratic by the [symmetric-spectrum scalar identity](RANK-FOUR-SIX-TYPE-F4-6F-PENCIL-DICHOTOMY.md), section 2. In particular there must be at least three distinct invisible roots (one or two roots would either force identical adjacency on K or give a scalar pencil by polynomial interpolation).

## 2. Exact nonzero simple cuts

Apply the [five-type simple-pole cut method](RANK-FOUR-F4-5G-SIMPLE-POLE-CLOSURE.md) now to the four-term relation. For any nonzero projection difference at a simple eigenvalue, old and new signed coordinate values have the same absolute values. The sign-flipped and unflipped subsets are nonempty and disjoint. Their old coefficient sums on {a,b,c,d} separately vanish, so neither subset contains exactly one circuit type. Either subset may consist of e alone. Zero-valued types are omitted from the support. There are 20 possible nonempty unoriented cuts, plus the empty one. As before, any two nonempty cuts of different simple roots must not have a single common coordinate of equal flip status or a single common coordinate of opposite status, by adding and subtracting old and new eigenvector orthogonality.

In the three-root case, with doubled rho, the two simple differences express D as (alpha-rho)R_alpha+(beta-rho)R_beta. Thus every edge is separated by at least one cut, and no nonedge by exactly one. Six of the unordered cut pairs satisfy coverage, and only one meets the orthogonality restriction:

    ab | cd,    ac | bde.

In the four-simple-root case the counts on a nonedge must be 0,3,4, and on an edge at least two, by the unweighted and eigenvalue-weighted projection difference sums. Twenty-four quadruples satisfy coverage; only four pass common-support orthogonality:

    (ab|cd),  (ab|cd),  (ac|bde), (ac|bde)
    (ab|cd),  (ac|bde), (ac|bde), (bc|ad)
    (ab|cde), (ab|cde), (ac|bde), (bc|ade)
    (ac|bde), (ad|bce), (cd|abe), (cd|abe).

The [standalone exact finite cut certificate](fiveb-simple-pole-cut-check.js) enumerates these 21 cuts including empty, and two direct implementations (bit masks and ternary assignments of types) agreed on coverage and compatibility counts. This does not enumerate actual graphs or spectra.

Three of these four quadruples are inconsistent with full inner-product equations. Every circuit matching in the displayed quadruples has two circuit types on each side, so each old vector's circuit coordinates consist of two opposite pairs with nonzero two-pair amplitude parameters. For two distinct matchings, the circuit's equal-status and opposite-status overlap groups each consist of two types, one from each side of the first cut. If its cut repeats at two roots and has no e, the orthogonality equation restricted to such a group against the fixed other matching determines the ratio of amplitudes. Both repeated vectors therefore span the same line, impossible. This eliminates the first quadruple using the repeated ab|cd and witness ac|bde.

If the repeated cut includes e and the other matching also includes e, exactly one of these two orthogonality groups has no e. Its equation again fixes the amplitude ratio. The other equation has the extra e term and solves the e coordinate uniquely as a multiple of the circuit amplitude (since the other vector's e coefficient and n_e are nonzero). This likewise forces collinearity. It eliminates the third quadruple with repeated ab|cde and witness ac|bde, and the fourth with repeated cd|abe and witness ad|bce. The standalone certificate checks the structural kill conditions on these three cases, retaining only the second quadruple.

## 3. Further exact spectral restrictions

The only three-root case thus has the simple cuts ab|cd and ac|bde. Name their roots alpha,beta respectively, and the common doubled root rho. Edge ac and edge bd occur only in the first cut, and edges ab, cd, ae, ce only in the second. The separate zero sums on the two circuit pairs fix the full first cut row shape; the second has e coordinate also fixed by the ae edge. The D identity gives exactly

    (alpha-rho)R_alpha=-(a-b) odot (c-d),
    (beta-rho)R_beta=(a-c) odot (b-d-e).

Their overlapping nonedges ad and bc cancel, as required. Both simple eigenvalues are integers: the invisible operator is a rational restriction to a rational invariant space and its eigenvalues are algebraic integers. Its conjugate roots and associated projection-difference coefficients are transformed by every algebraic Galois automorphism via the polynomial spectral projector formulas. Multiplicities and zero support patterns are invariant. Each simple root has a unique support pattern here, so each is fixed by every automorphism and rational, hence integral. The doubled root is also uniquely identified by multiplicity and is integral. This argument concerns the invisible restriction (or its rational full-space extension), so coincident eigenvalues in the fixed walk space do not change the conclusion.

The only four-simple-root template has distinct ab|cd and bc|ad cuts and two copies of ac|bde. The two singleton cuts similarly have integer roots; the duplicate roots may be integers or conjugates. In the old graph the pair of eigenvectors with cut ac|bde spans a plane containing the pure e line: their orthogonality against an ab|cd eigenvector fixes their ratio of circuit pair amplitudes (one equation in the two-term equal-status group suffices), while e is unrestricted by that witness. They lie in a plane spanned by that fixed circuit vector and e, and are independent by distinct roots, so they span the whole plane. Their primed counterparts likewise span a plane containing e. Thus both two-root planes have a common pure leaf line; this is not yet a permutation switch or an exclusion.

The scalar case and other cut structures have been excluded, but the remaining two nonscalar structures still require actual ordinary-card arguments. No claim of 5b reconstruction follows yet.

## 4. Audit and sources

The sign-switch into the circuit coordinates is a bookkeeping operation on the discrepancy, not switching of simple parent graphs. The triangle trace uses exactly its one positive triangle. Every nonzero cut separately annihilates the sole four-term row relation, and the empty cut is explicitly admitted with no unsupported orthogonality test. The nonedge count-two elimination is only used for four distinct roots. Collinearity witnesses use two nonzero terms on distinct pair parameters, and solve e only when the other root's e coordinate is nonzero. The Galois zero-pattern argument does not claim all eigenvalues of A are simple. The exact cut code is finite and operates solely on projective support masks.

Underlying classification [Stanić, Theorem 4.3, Figure 1](https://amc-journal.eu/index.php/amc/article/download/3666/2272); earlier [ProofAtlas low-corank routes](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) credited with retained proof inaccessible. Renewed direct search December 30 reconfirmed [Rutz aiXiv:2612.12018](https://aixiv.online/abs/2612.12018), proposed distinct-full-response result; full manuscript unavailable here, possible overlap and no validity/priority conclusion. Keep unfinished 5b progress on research.
