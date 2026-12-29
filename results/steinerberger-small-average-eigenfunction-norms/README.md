# Steinerberger’s small-average eigenfunction norm question

**Lean status:** partial. On the two- and three-spheres Lean proves the sharp cumulative bounds for real spherical harmonic bases. These refute the proposed near-linear lower bound. The optimal bounds for individual modes remain outside these proofs. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#rank-179).

**Answered.** Refutes the proposed near-linear lower bound and constructs real spherical bases with optimal aggregate and per-mode L¹ sizes.

[Steinerberger’s lower-bound question](https://web.archive.org/web/20250520163530/https://faculty.washington.edu/steinerb/openproblems.pdf#page=46) concerns the sum of the first $`N`$ eigenfunctions’ $`L^1`$ norms. The January 2025 edition places it in Section 46, p. 46. See the [edition comparison](AUDIT.md).

- [Complete proof](PROOF.md)
- [Log-free aggregate bound on S³](LOG-FREE.md)
- [Sharp bounds for every mode on S³](POINTWISE.md)
- [Sharp companion bounds on S²](TWO-SPHERE.md)
- [Independent audit and scope](AUDIT.md)
- [Discovery issue #494](https://github.com/1337isnot1337/solved-conjectures/issues/494)

## External Lean proof of a mission statement

[Sharp cumulative growth with exponent 7/8 on the two-sphere](../../integrations/prove2me/missions/steinerberger-small-average-eigenfunction-norms/two-sphere-bound.lean) · [Lean proof](../../integrations/mission-proofs/two_sphere_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the two-sphere companion bound. The mission goal is on the three-sphere. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proof of the mission goal

[Sharp cumulative growth with exponent 5/6](../../integrations/prove2me/missions/steinerberger-small-average-eigenfunction-norms/goal.lean) · [Lean proof](../../integrations/mission-proofs/optimal_cumulative_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This covers the round three-sphere: an upper bound for one degree-ordered basis and a lower bound for every such basis, both of order $`N^{5/6}`$. In the statement the constant of the lower bound may depend on the basis. The bounds for each single mode are not part of the statement. The two-sphere statement is the separate proof above. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
