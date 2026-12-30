# Odd-length affine-type linear equations over finite fields

Gemini 4 Neon and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3178](https://github.com/1337isnot1337/solved-conjectures/issues/3178)

**Resolution of [Frederickson and Yepremyan, Question 8.2](https://arxiv.org/pdf/2610.02177v1#page=31)** (*Generic solutions to symmetric linear equations*, [arXiv:2610.02177v1](https://arxiv.org/abs/2610.02177), Section 8.1, p. 31; see Definition 1.13 on pp. 4–5). We resolve the question completely for every prime power $`q \ge 3`$, establishing a sharp dichotomy between even and odd characteristic.

## Question

For every prime power $`q \ge 3`$, does there exist a function $`\delta = \delta_q(k)`$ tending to $`1`$ as $`k \to \infty`$ such that every linear configuration $`A \subseteq \mathbb{F}_q^n`$ with no $`\mathbb{F}_q`$-linearly generic solution to any affine-type $`\mathbb{F}_q`$-linear equation
```math
\lambda_1 x_1 + \cdots + \lambda_{2k+1} x_{2k+1} = 0
```
with $`2k+1`$ variables and nonzero coefficients $`\lambda_1, \dots, \lambda_{2k+1} \in \mathbb{F}_q^*`$ has size $`O(N^{1-\delta})`$, where $`N := q^n`$?

## Main Theorem

Let $`q \ge 3`$ be a prime power and write $`N := q^n`$.

### 1. Negative answer in even characteristic

If $`q = 2^a`$ with $`a \ge 2`$, then for every integer $`n \ge 1`$ the linear configuration
```math
A_n := \{1\} \times \mathbb{F}_2^{n-1} \subseteq \mathbb{F}_q^n
```
has size
```math
\lvert A_n \rvert = 2^{n-1} = \frac{1}{2} N^{1/a} = \frac{1}{2} N^{1/\log_2 q}
```
and contains no $`\mathbb{F}_q`$-linearly generic solution to any $`\mathbb{F}_q`$-linear equation $`\lambda_1 x_1 + \cdots + \lambda_{2k+1} x_{2k+1} = 0`$ with nonzero coefficients for any integer $`k \ge 0`$. Consequently, no function $`\delta_q(k) \to 1`$ exists for any even prime power $`q = 2^a \ge 4`$: every valid exponent saving satisfies $`\delta_q(k) \le 1 - 1/\log_2 q`$ for all $`k \ge 1`$.

### 2. Affirmative answer with sharp exponent order in odd characteristic

If $`q = p^a`$ with $`p \ge 3`$ prime and $`a \ge 1`$, then for every integer $`k \ge 3`$ there exists a constant $`C_{q,k} \gt 0`$ such that every subset $`A \subseteq \mathbb{F}_q^n`$ with no $`\mathbb{F}_q`$-linearly generic solution to any affine-type $`\mathbb{F}_q`$-linear equation in $`2k+1`$ variables with nonzero coefficients satisfies
```math
\lvert A \rvert \lt C_{q,k} N^{1/\max(2, \lfloor k/2 \rfloor)}.
```
(Equivalently, every subset $`A \subseteq \mathbb{F}_q^n`$ of size at least $`C_{q,k} N^{1/\max(2, \lfloor k/2 \rfloor)}`$ contains an $`\mathbb{F}_q`$-linearly generic solution to *some* affine-type equation in $`2k+1`$ variables with nonzero coefficients, which may depend on $`A`$; no claim is made for a prescribed coefficient vector.) In particular, Question 8.2 holds affirmatively for every odd prime power $`q \ge 3`$, with
```math
\delta_q(k) := \begin{cases} 0 & \text{if } k \in \{1, 2\}, \\ 1 - \dfrac{1}{\max(2, \lfloor k/2 \rfloor)} & \text{if } k \ge 3, \end{cases}
```
satisfying $`\delta_q(k) \to 1`$ as $`k \to \infty`$ (positive temperateness savings at $`k \in \{1, 2\}`$ are also noted on [p. 31 of the source paper](https://arxiv.org/pdf/2610.02177v1#page=31) via Sauermann, *Math. Ann.* 386, 2023). Up to an asymptotic factor of $`4`$ in the exponent as $`k \to \infty`$, the decay $`1 - \delta_q(k) = \Theta(1/k)`$ is best possible: a greedy $`(2k+1)`$-general subset of $`\mathbb{F}_q^n`$ avoids all $`(2k+1)`$-circuits and has size at least $`q^{-1} N^{1/(2k)}`$.

## Files

- [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/frederickson-yepremyan-odd-affine/PROOF.md) — complete self-contained proof of both parts of the Main Theorem and the greedy lower bound.
- [AUDIT.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/frederickson-yepremyan-odd-affine/AUDIT.md) — source verification, prior-art search record, independent mathematical review receipts, and scope summary.
- [verify_question_8_2.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/frederickson-yepremyan-odd-affine/verify_question_8_2.py) — reproducible Python verifier checking exact finite-field arithmetic, small-dimension even-characteristic binary slices, odd-characteristic exact-kernel templates and finite-range realizations for $`\ell \ge 3`$ and $`\ell = 2`$, and sampled exact parameter inequalities (see [AUDIT.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/frederickson-yepremyan-odd-affine/AUDIT.md) for exact ranges).

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the Main Theorem and every numbered statement for all prime powers $`q\ge3`$ without assumptions. The written proof also has computational cross-checks of the finite-field linear algebra, templates, and parameter inequalities.
