# Erdős–Hajnal’s ordinal-square chromatic problem

**Status: relative independence of the primary question.** Erdős and Hajnal asked whether there is a graph on the ordinal square $`\omega_2^2`$ of chromatic number $`\aleph_2`$ in which all subgraphs of strictly smaller order type are countably chromatic. The answer is relatively independent of ZFC, even with GCH in both models, using the consistency of a huge cardinal for the negative direction.

**Prior work.** On 13 October 2026 Manan Gupta posted a Lean proof of the order-type transfer in [mnn31/erdos-lean](https://github.com/mnn31/erdos-lean/commit/e7de340be9c1828da18538feb254ee9dfcf3af42). His [pull request 7250 to google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/pull/7250) that day explains the independence consequence using external consistency theorems. Cite that work for the result. This page records a later derivation first committed on 26 November 2026. It is unranked and is not counted as a new resolution. [Details](PROOF.md)

The order-type transfer preserves chromatic number at any regular uncountable cardinal. It connects the exact 1969 question with the cardinal-local forcing results of Baumgartner and Foreman–Laver. The proof here treats the separate $`\aleph_1`$ follow-up conditionally.

**Later result on the second question.** On 20 December 2026 [DotCSV and OpenAI Codex](https://github.com/dotcsv/ErdosProblems/blob/efbf9a1aee8aa74fde1d88ffca8554f38b807448/problems/919/README.md) reported a [ZFC proof in Lean](https://github.com/dotcsv/ErdosProblems/blob/efbf9a1aee8aa74fde1d88ffca8554f38b807448/problems/919/lean/Solution.lean#L22-L29) for chromatic number $`\aleph_1`$ on $`\omega_2^2`$. It uses [Manan Gupta’s transfer](https://github.com/google-deepmind/formal-conjectures/pull/7250). The statement covers all smaller order types. Its authors report local checking and pending specialist review. This leaves the independence statement for $`\aleph_2`$ unchanged.

A later theorem characterizes every possible vertex order for the two chromatic numbers at successive cardinals, conditional on the corresponding graph of that cardinality existing. The general classification retains that existence hypothesis. The review distinguishes the classical ordinal decomposition from the new mixed-order construction. [Classification](MIXED-ORDER-SPECTRUM.md) · [Independent review](MIXED-ORDER-REVIEW.md)

**Lean status:** partial. Jaaaayden’s [regular-cardinal transfer](https://github.com/1337isnot1337/solved-conjectures/blob/660f80b8aa75a573f1bc283cbe1c57db55e24dbc/integrations/mission-proofs/pure_powers.lean) gives the ordinal-square reduction. The consistency results for $`\aleph_2`$ are external inputs. Prove2Me verified @vincentmele’s port of the [mixed-power classification](https://github.com/1337isnot1337/solved-conjectures/blob/660f80b8aa75a573f1bc283cbe1c57db55e24dbc/integrations/mission-proofs/GOALS-20261226.md#L503) for the smaller chromatic number.

[Proof](PROOF.md) · [Source audit](AUDIT.md) · [Review and extension](REVIEW.md) · [Erdős’s original problem](https://www.renyi.hu/~p_erdos/1969-13.pdf#page=3) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/971)

## External Lean proof of the mission goal

[Two successive cardinals and the exact mixed ordinal powers](../../integrations/prove2me/missions/erdos-hajnal-ordinal-square-chromatic/goal.lean) · [Lean proof](../../integrations/mission-proofs/mixed_orders.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. The theorem is conditional on a graph of the smaller chromatic number on the cardinal itself. The [external construction](https://github.com/dotcsv/ErdosProblems/blob/efbf9a1aee8aa74fde1d88ffca8554f38b807448/problems/919/lean/Solution.lean#L22-L29) addresses this hypothesis for $`\aleph_1`$ on $`\omega_2`$. Higher cardinals are separate. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proof of a mission statement

[At regular κ only positive finite powers occur](../../integrations/prove2me/missions/erdos-hajnal-ordinal-square-chromatic/pure-powers.lean) · [Lean proof](../../integrations/mission-proofs/pure_powers.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. The theorem is an equivalence for orders of cardinality κ. A graph exists on the order exactly when the order is a positive finite power of κ and a corresponding graph exists on κ itself. It reduces the question to that cardinal and does not answer it. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Two successive cardinals and the exact mixed ordinal powers](../../integrations/prove2me/missions/erdos-hajnal-ordinal-square-chromatic/goal.lean) · [@vincentmele](https://prove2.me/submissions/dd27d0c9-df99-4f2f-bdb9-3b9ad80c8c9d) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/erdos-hajnal-ordinal-square-chromatic.lean)

  For infinite μ, λ = μ⁺, κ = λ⁺ and |τ| = κ, a λ-chromatic graph on τ whose induced subgraphs of smaller order type are μ-colourable exists exactly when a cardinal-local witness on κ exists and τ = κ^d · λ^e for integers d ≥ 1 and e ≥ 0. Jaaaayden used Claude Opus 5.6 in an automated harness for the mixed-order classification by OpenAI Codex and Cinna Davis. @vincentmele ported the Lean proof to Prove2Me. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/f45f1798363a3cce6d38e6bf541cadf6a6bc16fb/integrations/mission-proofs/mixed_orders.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
