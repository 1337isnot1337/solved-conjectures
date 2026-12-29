# Checks for the zero-sum triple bounds

An independent OpenAI Codex reader checked the [complete manuscript](https://github.com/1337isnot1337/solved-conjectures/blob/75b8c909112949db18681ce503f3b73d1a3ee620/research/bukh-zero-sum-sphere/antipodal.md) on 27 December 2026 and reported no mathematical objection. The SHA-256 digest of the reviewed text is `9c9d46283630c64b89d09ae49f8b32dc90e464d1883b7b992a4efe519b7bd823`.

The reader checked the involution on each latitude, the covariance and variance formulas in (2), the Taylor expansion with the pole held fixed, the integration by parts including dimension three, the recurrence, the tail estimate and all nine strict thresholds. The reader also compared the ranges with [Ge and Xu](https://arxiv.org/pdf/2607.05099v2#page=2), [Ghosal and Tsarev](https://arxiv.org/pdf/2607.07991#page=2) and [Dúcz](https://arxiv.org/pdf/2607.05083#page=1). This was an internal mathematical reading. No external refereeing is claimed. A [Lean formalization](FORMALIZATION.md) was added later.

## Two checks by hand

In dimension three, (3) gives
```math
 (q_2,q_4,q_6,q_8)=(-1/8,-37/128,331/1024,-2413/32768).
```
With $`q_9=-17557/65536`$, the remaining modes are bounded in absolute value by $`\sqrt{4H_9/3}\lt37/128`$. At $`\beta=1/4`$ the left side of (2) is $`2153/2508\gt858/1000`$. The right side is $`\sqrt2-\sqrt5/4\lt856/1000`$, since $`\sqrt2\lt1.415`$ and $`\sqrt5\gt2.236`$.

In dimension twenty-four the tail comparison is an equality. Write $`a=1/230`$. Then $`q_5=-a/2`$ and $`q_6=-a`$, so $`H_6=3a^2/4`$. The desired strict inequality comes later. At $`\beta=1/30`$,
```math
 \frac{1881}{1530}+\frac{\sqrt{31}}{30}
 \gt 1.2294+0.1855\gt\sqrt2.
```
In both cases the strict margin and continuity exclude an entire interval below the tested value of $`\beta`$. This is why the conclusion bounds the supremum strictly even without knowing whether any extremizer exists.
