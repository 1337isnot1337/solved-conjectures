# Chen–Khare–Sahi's conjecture

**Lean status:** complete. At q = 1/10 and t = 9/10, the standard monic Macdonald difference for (4,2,0) and (4,1,1) lies outside the Muirhead semiring. The Hall proof includes all rectangular translates. This refutes Conjecture 5 under the stated convention. Evaluation positivity is separate. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#rank-108).

The counterexample to Conjecture 5 of Chen, Khare and Sahi's
*Majorization via positivity of Jack and Macdonald polynomial differences*
uses the standard monic Macdonald family. The normalized difference for
$`(4,2,0)\succeq(4,1,1)`$ at $`q=1/10,t=9/10`$ lies outside the full
Muirhead semiring.

A rational linear functional is nonnegative on every product needed to
generate the degree-six part of that semiring, while its value on the
Macdonald difference is

```math
-\frac{4538292661539}{106631184392870}\lt0.
```

The proof covers all semiring products through an exhaustive reduction to
38 products and seven ordinary monomials. It also proves that every
rectangular translate of the partition pair is a counterexample. A
Hall–Littlewood calculation supplies a continuous family of parameters
with the same obstruction.

Under this standard Macdonald convention, this refutes the equivalence
asserted in Conjecture 5 through its semiring clause. The weaker evaluation-positivity inequality remains a
separate question; Sra has proved that inequality for this same partition
pair. The [Jack semiring result](../chen-khare-sahi-jack/) gives a separate counterexample to Conjecture 4.

## Current formalization scope

Lean now identifies the displayed counterexample at `q=1/10`, `t=9/10`
with the complete stable Hall-orthogonal family in degree six. All eleven
partitions occur before specialization. The formalization proves the literal
power-sum expansion, injectivity of the six-variable polynomial coordinates,
the diagonal stable Hall pairing, and existence and uniqueness of the monic
dominance-triangular orthogonal family. Literal specialization to three
variables gives the `(4,2,0)` and `(4,1,1)` polynomials, with positive
normalizing values. Their normalized difference lies outside the full real
Muirhead semiring.

The degree-three source-convention conflict is also formal: at `q=t=1/2`,
the literal two-variable source formulas have truncated finite Hall pairing
`-1`, so they are not orthogonal for that form. This fixed-parameter stable
Hall theorem does not reconcile the manuscript's truncated finite-variable
Hall definition. The broader rectangular-translate and parameter families
retain their monic triangular eigenfunction characterizations; their stable
Hall identification is not established by this checkpoint. Jaaaayden’s separate Lean proof covers the stable Hall family for every rectangular translate at the displayed parameters.

The twelve new modules and seven reused semiring modules form an exact
nineteen-module closure. All nineteen sources passed strict compilation.
The unchanged modern owned/private audit covers eleven modules; the
unchanged complete audit covers 1,489 declarations, 1,294 theorem declarations, 950 private declarations and all 42 required endpoints. Only `propext`,
`Classical.choice` and `Quot.sound` occur. Stock-kernel replay passed for
this exact frozen nineteen-module closure, including all 41 object parts.
The combined repository gate and hosted validation remain separate pending
checks.

See the [stable-Hall receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-cks-hall-20261121/receipt.json) and [literal witness](../../lean/Conjectures/ChenKhareSahiOrthogonality.lean).

### Separate compatibility checkpoint

The earlier sixteen-module compatibility receipt remains a separate
checkpoint. Its strict sources and owned/private audit passed, but its
fresh stock replay remains pending. This nineteen-module replay shares
only seven modules with that closure and does not certify its other nine
modules.

All 16 existing modules passed fresh strict Lean 4.35 compilation with warnings treated as errors. The complete owned/private audit checked 1,454 declarations, including 1,254 theorem declarations, 816 private declarations and all 49 required endpoints. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Independent stock-kernel replay of the revised closure and the combined repository gate remain pending. The README badge remains partial.

[Compatibility receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-cks-compatibility-20261121/receipt.json).

## Files

- [Proof](PROOF.md): the complete semiring separation and the infinite
  family of rectangular translates.
- [Hall–Littlewood parameter family](HALL_LITTLEWOOD.md): an independent
  interval calculation and continuation to admissible positive parameters.
- [Source and priority audit](SOURCE_AUDIT.md): primary definitions and
  quantifiers, earlier results, archive searches, and their limits.
- [Independent mathematical review](ANALYSIS_REVIEW.md).
- [Independent root review](ROOT_REVIEW.md): full semiring coverage, two polynomial-identification methods, family arguments and current source comparison.
- [Exact verifier](verify.py): all 38 products, the defining Macdonald
  difference equations, and the rational separating value.
- [Independent cone check](independent_cone_check.py): a separate
  implementation of the exhaustive semiring calculation.
- [Independent orthogonality check](independent_orthogonality_check.py):
  construction from the defining Hall inner product, without the branching
  or difference-operator code.

All three verification scripts use only the Python standard library:

```sh
python verify.py
python independent_cone_check.py
python independent_orthogonality_check.py
```

The written argument and rational certificates are complete. They have
been independently reviewed within this research campaign; no external
peer-review claim is made. Lean checks the semiring separation and both families for the explicit monic triangular eigenfunction characterization. The repository-wide verification gate remains pending; see the [Lean status report](../../docs/lean-status.md).

Primary source: Hong Chen, Apoorva Khare and Siddhartha Sahi,
[arXiv:2509.19649v2](https://arxiv.org/html/2509.19649v2), Conjecture 5,
equation (5.7). Coordination and discovery history are in
[issue #201](https://github.com/1337isnot1337/solved-conjectures/issues/201).

## External Lean proof of a mission statement

[The same obstruction for every common rectangular translate](../../integrations/prove2me/missions/chen-khare-sahi-macdonald/all-rectangular-translates.lean) · [Lean proof](../../integrations/mission-proofs/all_rectangular_translates.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. For every $`r\ge0`$, at $`q=1/10`$ and $`t=9/10`$, this specializes to three variables the monic dominance-triangular family orthogonal for the stable Hall pairing in degree $`6+3r`$ and shows that the normalized difference for $`(r+4,r+2,r)`$ and $`(r+4,r+1,r+1)`$ lies outside the full real Muirhead semiring. The shared module `ChenKhareSahiSaturation.lean` already proves this nonmembership for every rectangular translate of the three-variable eigenfunctions (`shifted_counterexamples`); what this statement adds is that the same holds for the family defined by stable Hall orthogonality itself when $`r>0`$, an identification the formalization scope above leaves unestablished. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

Prove2Me verified [@garyholm’s submission](https://prove2.me/submissions/b54e15b9-afd0-48be-8d27-3effec79674e) on 27 December 2026. The submitter kept the file intact and appended the [mission statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/chen-khare-sahi-macdonald/goal.lean) as `theorem solution`, applying `Prove2MeCKSMacdonald.all_rectangular_translates 0` and simplifying.
