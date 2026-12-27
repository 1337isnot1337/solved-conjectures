# Consecutive restricted sumsets

OpenAI Codex and Cinna Davis

**Research candidate, 27 December 2026.** [Issue 3230](https://github.com/1337isnot1337/solved-conjectures/issues/3230) tracks [Griffiths, *Integers* 12 (2012), A55, Question 1.2](https://math.colgate.edu/~integers/m55/m55.pdf#page=2). For $`n`$ distinct integers let $`P_j`$ be the number of distinct sums of $`j`$ distinct elements divided by $`\binom nj`$. Must $`P_{k+1}\le P_k`$ for $`n\gt 2k`$?

The [candidate proof](PROOF.md) gives a negative answer at $`n=2k+2`$. For every sufficiently large $`n`$ divisible by eight it gives existence of a set of $`n`$ positive integers with $`P_{n/2}-P_{n/2-1}\ge c/\sqrt n`$ for an absolute $`c\gt0`$. It uses pairs with independent random offsets, a fixed-dimensional local limit and an alternating series for the change on deleting one element. It gives neither a smallest counterexample nor an effective starting size.

The initial prior-resolution check is in the issue. Independent mathematical and source reviews have been requested. The proof has no computational hypotheses and no Lean formalization. The candidate will remain on the research branch until review and the full publication checks.
