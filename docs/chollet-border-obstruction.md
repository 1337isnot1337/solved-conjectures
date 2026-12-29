# Coefficientwise Schur-border induction is insufficient

20 November 2026. This obstruction concerns the coefficientwise induction. See the [29 December correction on the full inequality](chollet-permanent-research.md#source-correction-29-december-2026) for Liu’s earlier paper and Zhang’s later proof.

**Earlier border induction.** [Li, Zhao and Luo, 31 August 2026, Propositions 3.2 and 4.1](https://www.preprints.org/manuscript/202608.2196/v1) give a border argument through order six. They use nonnegative coefficients in two auxiliary polynomials and compare their values at a chosen weight. In particular, for $`t=\sqrt 2`$, the inequality $`t^k\le k+1`$ holds through $`k=5`$ and fails at $`k=6`$. The negative coefficient in our order-four example belongs to the difference of the two sides of the final inequality as the border varies. Their argument does not require nonnegative coefficients of that difference.

**Earlier sparse case.** [Zongmin Liu’s October deposit](https://zenodo.org/records/23129541/files/Chollet_Structured_Inequalities_CLEAN.pdf#page=3) treats the self-conjugate inequality for every 2-degenerate support graph. Each nonempty induced subgraph must have a vertex of degree at most two. This includes forests and cycles. The [registration date](https://zenodo.org/api/records/23129541) precedes our November notes. The failed induction here concerns a coefficientwise inequality. Its failure is compatible with a proof on special support graphs.

After normalizing a positive final diagonal to one, every PSD matrix can be written

    A(u) = [[R+u² vv*, uv], [uv*, 1]],

at u=1, with R PSD. This suggests induction on the order via a polynomial in t=u². All A(u) are PSD for real u: if R=VV*, use Gram rows (V_i,u v_i) followed by (0,...,0,1).

A tempting sufficient claim is that every coefficient of

    per(A(u))² − per(|A(u)|²)

is nonnegative. Its constant coefficient is precisely the lower-order Chollet gap. The other coefficients might then have supplied an all-order induction. However the coefficientwise claim fails.

Use real data

    V = [[−1,−1], [1,−1], [−1,0]],  v=(1,−1,−1),
    R = [[2,0,1], [0,2,−1], [1,−1,1]].

The exact polynomials in t=u² are

    per(A)=8+8t+6t²+24t³,
    per(|A|²)=24+40t+168t²+112t³+110t⁴+12t⁵+24t⁶.

Their difference is

    40+88t−8t²+368t³+310t⁴+276t⁵+552t⁶.

The coefficient of t² is negative. `border_certificate.py` independently enumerates the 24 permutation terms using integer polynomial arithmetic and asserts every coefficient.

This is NOT a violation of Chollet: for t≥0 the difference equals

    40(1−t²/10)² + 88t + 368t³ + (1548/5)t⁴ + 276t⁵ + 552t⁶,

which is positive. Thus a full induction would need to retain compensation across polynomial degrees, rather than proving coefficientwise positivity in this basis.

This is a counterexample only to the auxiliary proof strategy developed during this research. No claim is made that the auxiliary observation is previously unpublished, or that it resolves a named open problem.
