# Yang’s depth conjecture for reciprocal sums

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Yang introduced three classes of increasing integer sequences to bound the sum of reciprocals of a sequence in which no term is a sum of distinct preceding terms. Each class has a greedy sequence. At the first disagreement with it, Yang’s operation restores the greedy entry and raises later terms just enough to meet the constraint from that entry.

[Conjecture 5.1](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=20) asks whether every departure from the greedy sequence can be improved in reciprocal sum by some positive number of these operations.

**The answer is no.** In the $`\kappa_{22}`$ family, the greedy sequence $`W`$ reaches 632 at index 82. Changing this term to 633 makes room to decrease 168 later entries. After compensating for all further constraints we obtain an admissible sequence $`A`$ of depth 82 with
```math
 \sum_{n\ge1}\frac1{a_n}\gt\sum_{n\ge1}\frac1{w_n}+10^{-6}.
```
The very first operation undoes all 168 decreases while retaining the cost of compensating for them. Every positive iterate has reciprocal sum at most that of $`W`$.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/yang-kappa-depth/PROOF.md) gives the altered entries explicitly and bounds all compensation within a finite interval. It uses the self-recursion in the text below Yang’s equation (2.7). A [separate argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/yang-kappa-depth/LITERAL.md) shows what happens if the different subscripted variable in the printed equation is retained. The operation then leaves the class, and even formal iteration gives no improvement.

The result disproves the joint assertion. The $`\kappa_1`$ and $`\kappa_{21}`$ cases and the exact extrema are outside its scope. The example belongs to a relaxation of the sum-free problem. The [sources and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/yang-kappa-depth/AUDIT.md) explain the distinction and record the independent written reviews.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3708) with Claude Opus 5.6.

**Lean status:** full. The counterexample and the separate argument on the printed equation are [proved in Lean](FORMALIZATION.md).
