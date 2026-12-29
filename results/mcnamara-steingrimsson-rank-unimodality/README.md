# McNamara–Steingrímsson’s interval rank-unimodality conjecture

**Disproved.** A closed interval in the classical permutation-pattern poset has 8,598,793,292,661, 8,598,464,986,146 and 8,599,053,474,845 elements at relative ranks 44, 45 and 46. The dip disproves [Conjecture 9.4](https://doi.org/10.1016/j.jcta.2015.02.009). The top and bottom have lengths 109,118 and 109,051. The proof counts distinct patterns by their sum decompositions and reduces the three ranks to explicit integer polynomial coefficients.

- [Complete proof and witness](PROOF.md)
- [Exact Python checker](verify.py)
- [Complete Lean formalization](FORMALIZATION.md)
- [Independent review, sources and attribution](AUDIT.md)
- [Smaller counterexample with top length 372](SMALLER_WITNESS.md)

**Lean status: complete for the original conjecture.** Lean proves that the literal interval is not weakly rank-unimodal and checks all three rank sizes above. See the [Lean proof and the pinned verification receipt](FORMALIZATION.md). Run `python3 verify.py` for the independent arithmetic check. External refereeing is separate.

## Prove2Me verification on 28 December 2026

[Statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/mcnamara-steingrimsson-rank-unimodality/goal.lean) · [@vincentmele](https://prove2.me/submissions/8f222e0c-9897-4c4b-863e-6a9cfb7e0cbe) · [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/mcnamara-steingrimsson-rank-unimodality.lean) · [Scope and source](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261229.md#rank-dip)

The literal permutation interval has fewer elements at rank 45 than at both 44 and 46. These three ranks disprove unimodality. The submission ports the [same interval and rank counts](https://github.com/1337isnot1337/solved-conjectures/tree/63769c6281f5d47c3a71d7af4c062648b277f25b/results/mcnamara-steingrimsson-rank-unimodality).
