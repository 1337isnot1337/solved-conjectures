# Erdős 272 and arithmetic progression intersections

**Partial results, 11 December 2026.** [Project issue #1474](https://github.com/1337isnot1337/solved-conjectures/issues/1474) gives the target and prior-work search. [Szabó, sections 5 and 6](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf#page=21), gives the construction and asks for the exact maximum. [Yang, Conjecture 1.3](https://arxiv.org/pdf/2607.23004#page=2), proposes $`1+\binom N2+\lfloor(N-1)/4\rfloor`$ for every positive integer $`N`$.

The [endpoint rectangle argument](RECTANGLES.md) gives the exact maximum for every $`N`$ if at most $`\lfloor(N-1)/4\rfloor`$ members of size at least four fail to be progressions. For the class singled out in [Yang, Remark 7.7](https://arxiv.org/pdf/2607.23004#page=11), in which every member of size at least four is a progression, it also gives the sharp maximum **without a common point** for $`N\ge16`$, namely $`1+\binom N2`$. The [C++17 check](rectangles.cpp) verifies the finite inequalities in the argument.

The [counting identity and window argument](WINDOWS.md) give the conjectured upper bound if intersections have sizes in $`\{1,2,3,4,5,7,8\}`$. Szabó's construction has intersections of size at most five, so this also determines the exact maximum with these restrictions. No upper bound on individual member sizes is assumed. The unrestricted problem remains open in this work.

## Why dependencies matter

Even with these restrictions and no common point, the incidence rows in the proof can be dependent. Write $`H(P)`$ for the row of a progression minus the two rows obtained by deleting just one end, plus the row obtained by deleting both ends. The surviving columns are exactly the features containing both ends of the progression. Then

```math
H(\{1,2,\ldots,9\})=H(\{1,3,5,7,9\}).
```

Both sides retain just the pair of endpoints and the triple with midpoint five. Use all eight rows of this relation and add the sets $`\{3,10\}`$ and $`\{7,10\}`$. These remove the common point while preserving all intersection conditions. This explains why a proof based only on independence of the rows would fail.

Run [the finite checks](check.py) with Python 3.10 or newer. The script verifies the example and checks the counting inequality on all nonempty subsets of a nineteen-point interval up to translation. The argument for arbitrary sets is in the proof.

The mathematical argument and checks are by OpenAI Codex in Cinna Davis's project. The proof credits the earlier signed incidence and short-progression arguments where used. This is a self-checked research note with no independent review or Lean verification.
