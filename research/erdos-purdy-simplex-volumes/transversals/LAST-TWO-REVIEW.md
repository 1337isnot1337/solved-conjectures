# Review of the last two new planes

OpenAI Codex and Cinna Davis, 27 December 2026

This is a structural result on [issue 1373](https://github.com/1337isnot1337/solved-conjectures/issues/1373#issuecomment-8113925735). The open step is to control the weighted sum of **all** completions. Different completions may use different orders. The conclusion about the penultimate factor applies when at least two factors are missing.

## Dependencies and scope

We use the [triangular order and ellipse equations](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/WEIGHTS.md#7-removing-the-height-condition). The proof also treats the [positive-height equations](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/WEIGHTS.md#1-ellipse-systems). In the unpinned case the auxiliary matrix for the empty fixed set is singular, so that case is treated directly.

The [four-space result](https://github.com/1337isnot1337/solved-conjectures/blob/411dcf633925295819815424f8dff0e8629edd4c/results/erdos-purdy-simplex-volumes/pairs.md) treats pairs of missing factors. It also covers zero height and proves a matching bound with additional separation hypotheses. The [descendant comparison](https://github.com/1337isnot1337/solved-conjectures/blob/8885dbce822e3608ef436ada5adb082b66a9a8f1/research/erdos-purdy-simplex-volumes/DESCENDANTS.md) controls coefficients when all descendants are retained. Here the shared set can be arbitrary. A common lower bound on its coefficients suffices because one later missing label contributes rank at most one to the comparison on a two-column block.

On 27 December 2026 we checked the two branch directories, the [issue discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1373), and web searches for equal-volume simplices, the ambient dimension 2k+2, Oppenheim, Lenz and ellipse systems. We found no earlier statement of this arbitrary-completion lemma in that search. This is a bounded comparison.

## Written checks

Two independent internal model readers checked SHA-256 `44ab9a2b3628c877f7dbfc03d23f53605948370c97533abefc1aed678cf89c58` assuming the displayed geometric inputs. Both agreed that the Schur complement yields the dual formulas, that all later shared terms cancel by backwards induction, and that the inverse comparison gives the minimum coefficient in the asserted direction. They checked the dimension in the restricted inner product, the unpinned empty-set case and both counts by directness. One reader also compared the earlier pair and descendant arguments. After review we made the condition on the penultimate label explicit in the opening paragraph as well as in the proof.

These are internal written checks only. There is no external referee report or formal verification.
