# Merlini–Sala–Sala conjecture

**Lean status:** complete. The absolute tiny Li term divided by the fourth root of the index is unbounded arbitrarily far along the sequence. This refutes the logarithmic and all-epsilon bounds. The separate linear stability question remains open. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#rank-226).

Unconditional refutation of the logarithmic and all-ε subpower growth conjecture for the tiny Li term: limsup |λtiny(n)|/n^(1/4)=∞. The authors’ weaker linear stability conjecture is not resolved.

**Review.** The proof passed internal review. There is no claim of exclusive priority.

- [Full proof and original independent reviews](PROOF.md)
- [Publication audit and provenance](AUDIT.md)
- [Discovery issue #128](https://github.com/1337isnot1337/solved-conjectures/issues/128)

Primary source: [Merlini–Sala–Sala, arXiv:1903.06233v2, Conclusion](https://arxiv.org/pdf/1903.06233) and [arXiv:1907.01903, Introduction and equation (2)](https://arxiv.org/pdf/1907.01903).

## External Lean proof of the mission goal

[Unbounded quarter-power normalized tiny term](../../integrations/prove2me/missions/merlini-sala-sala/goal.lean) · [Lean proof](../../integrations/mission-proofs/unbounded_quarter_power_ratio.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6 and Claude Opus 5.5. This shows that the absolute value of the tiny Li term divided by $`n^{1/4}`$ is unbounded, which refutes the logarithmic and all-ε subpower growth conjecture. Exponents above $`1/4`$ and the authors’ weaker linear stability conjecture are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

Prove2Me verified [@garyholm’s submission](https://prove2.me/submissions/23448c50-3cce-46d1-ad90-3748aa5728c2) on 27 December 2026. The submitter renamed only the final theorem from `Prove2MeLiTinyGrowth.unbounded_quarter_power_ratio` to `solution`.
