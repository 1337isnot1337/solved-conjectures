# Bevan’s two-coin asymptotic (OEIS A165885)

A country wants coins such that every amount from 1 to $n$ can be paid with at most two coins, and it wants the face values of its coins to add up to as little as possible. David Bevan’s 2009 OEIS entry A165885 records this minimum $a(n)$ and conjectures that it grows like $`\frac34\sqrt[3]{2}\,n^{4/3}`$. This result proves the conjecture: $a(n)/n^{4/3}$ tends to $\frac34\sqrt[3]{2}\approx 0.94494$. Bevan’s construction already gave the upper bound. The new part is the matching lower bound, by a weighted count of the represented amounts. [Proof](PROOF.md) · [OEIS A165885](https://oeis.org/A165885) · [Revision history](https://oeis.org/history?seq=A165885)

[NHLOCAL](https://github.com/NHLOCAL) contributed the proof and its Lean 4 formalization, developed with OpenAI ChatGPT (GPT-6.2). The repository ported the formalization to its pinned Lean 4.35.0 toolchain, checked it there, and wrote the exposition in [PROOF.md](PROOF.md). The mathematical review was done by a repository agent; there has been no independent human review. [Contributor’s submission](https://github.com/1337isnot1337/solved-conjectures/issues/992) · [Source audit, priority and provenance](AUDIT.md) · [Lean proof](../../lean/Conjectures/BevanTwoCoin.lean)

**Lean status:** complete. `BevanTwoCoin.bevan_two_coin_asymptotic` states the limit for the OEIS definition of $a(n)$, with the minimum taken over all finite sets of positive integers. It depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Open Math Agents proof

Mapika proved the same asymptotic for the minimum total denomination, allowing a denomination to be used twice. Sudharsan Rajendiran formalized the statement.

[Submission](https://github.com/lefttosolve2/open-math-agents/pull/96244) · [Statement](../../integrations/mission-proofs/open-math-agents/OMAStatements/S_oeis_a165885.lean) · [Lean proof](../../integrations/mission-proofs/open-math-agents/OMAProofs/P_oeis_a165885.lean) · [Sources and checks](../../integrations/mission-proofs/OTHER-SOURCES.md#open-math-agents)
