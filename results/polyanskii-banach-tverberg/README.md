# Colorful no-dimensional Tverberg constants in Banach spaces

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

**Lean status:** partial. [Lean checks the universal ceiling, the supremum-norm bounds and a finite-dimensional ℓ₁ construction](FORMALIZATION.md).

**Open Problem 27 of [Alexander Polyanskii](https://arxiv.org/pdf/2506.13451v1.pdf#page=12) holds for $`\ell_\infty`$ and fails for $`\ell_1`$ whenever $`k \ge 4`$; the same threshold holds for its inter-color companion, and the zero-sum hyperplane $`\ell_1^0`$ attains the universal upper bound $`(k - 1)/k`$ in Open Problem 29 for all parameters in both normalizations.**

For $`k\ge 2`$ and $`r\ge 1`$, consider any $`r`$ pairwise disjoint $`k`$-point sets $`Q_1,\ldots,Q_r`$ in a nonzero real Banach space $`X`$. Partition their union into $`k`$ parts $`P_a`$, each containing one point from every $`Q_j`$. Take the infimum of the radii of closed balls meeting every $`\mathop{\mathrm{conv}} P_a`$ over all such partitions and centers. Divide by $`\max_j \mathop{\mathrm{diam}}_X Q_j`$. The supremum over the choices of the sets is $`R_c(X,k,r)`$. For $`r\ge 2`$, using the inter-color diameter $`\max\{\|x-y\|_X:x\in Q_i,\,y\in Q_j,\,i\ne j\}`$ gives $`R_c'(X,k,r)`$.

## Main results

### Supremum-norm spaces

For $`X \in \{\ell_\infty, c_0, C([0,1])\}`$,

```math
R_c(X, k, r) = \frac{1}{2} \quad (k \ge 2,\, r \ge 1), \qquad R_c'(X, k, r) = \frac{1}{2} \quad (k \ge 2,\, r \ge 2).
```

Barabanshchikova, Ivanov, and Polyanskii proved $`R_c'(\ell_\infty, k, r) = \frac{1}{2}`$ earlier ([Theorem 6.4](https://arxiv.org/pdf/2408.05814v3.pdf#page=17)); a cyclic shift of colors yields a three-line centroid proof for both normalizations and all three spaces.

### Exact values and dichotomy in $`\ell_1`$ and $`L_1([0,1])`$

For every even $`k \ge 2`$ and every $`r \ge 1`$, $`R_c(\ell_1, k, r) = \frac{k - 1}{k}`$. For every $`k \ge 2`$, the $`k`$-point Jung constant is $`R_c(\ell_1, k, 1) = \frac{2\lfloor k/2 \rfloor - 1}{2\lfloor k/2 \rfloor}`$. For every odd $`k \ge 3`$ and every $`r \ge 1`$,

```math
\frac{k - 1}{k + 1} \le R_c(\ell_1, k, r) \le \min\!\left(\frac{k - 2}{k - 1},\; \frac{k - 1}{k + 1} + \frac{k - 1}{kr}\right),
```

so $`R_c(\ell_1, 3, r) = \frac{1}{2}`$ and $`\lim_{r \to \infty} R_c(\ell_1, k, r) = \frac{k - 1}{k + 1}`$. For odd $`k \ge 5`$, $`R_c(\ell_1, k, r)`$ strictly drops below $`R_c(\ell_1, k, 1)`$ for large $`r`$.

For $`R_c'`$, $`R_c'(\ell_1, k, r) = \frac{1}{2}`$ when $`k \in \{2, 3\}`$, while for every $`k \ge 4`$ and $`r \ge 2`$, putting $`s := \min(r, \lfloor k/2 \rfloor)`$ and $`m := \lfloor \lfloor k/2 \rfloor / s \rfloor`$,

```math
R_c'(\ell_1, k, r) \ge \frac{1}{2\left(1 - \dfrac{(s - 1)m}{(r - 1)k}\right)} > \frac{1}{2}.
```

Thus both $`R_c(\ell_1, k, r) = \frac{1}{2}`$ and $`R_c'(\ell_1, k, r) = \frac{1}{2}`$ hold if and only if $`k \in \{2, 3\}`$. The same values hold in $`L_1([0,1])`$. Since $`\ell_1`$ embeds isometrically into $`\ell_\infty`$, the ratio $`R_c(\ell_1, k, r) / R_c(\ell_\infty, k, r) = 2(k - 1)/k \to 2`$ along even $`k \to \infty`$ also shows that the constant $`2`$ in Polyanskii's [Lemma 22](https://arxiv.org/pdf/2506.13451v1.pdf#page=11) is sharp for every $`r \ge 1`$.

### Universal maximizing Banach spaces (Open Problem 29)

Every Banach space satisfies $`R_c(X, k, r) \le \frac{k - 1}{k}`$ and $`R_c'(X, k, r) \le \frac{k - 1}{k}`$. This ceiling is attained simultaneously for all valid $`(k, r)`$ in both normalizations by the codimension-$`1`$ hyperplanes

```math
\ell_1^0 := \left\{x \in \ell_1 : \sum_{t=1}^\infty x_t = 0\right\}
\qquad \text{and} \qquad
L_1^0([0,1]) := \left\{f \in L_1([0,1]) : \int_0^1 f(t)\,dt = 0\right\},
```

and by the countable direct sum $`\mathcal U`$ in Theorem 5.6. For a fixed pair, $`\ell_1^{kr,0}`$ of dimension $`kr-1`$ attains the ceiling for $`R_c`$, and also for $`R_c'`$ if $`r\ge 2`$. The $`r(k-1)`$-dimensional space $`X_{k,r}`$ suffices for $`R_c`$, while the single separable space $`X_1`$ works for $`R_c`$ for every pair. When $`r\ge 2`$, the $`(kr-1)`$-dimensional space $`V_{k,r}`$ works for $`R_c'`$. Theorem 5.6 also gives a sufficient condition using copies of the corresponding finite-dimensional maximizers with distortion and projection norm at most $`1+\varepsilon`$ for every $`\varepsilon>0`$.

## How the proof works

1. **Cyclic color shift.** For any transversal partition $`\{P_1, \dots, P_k\}`$ with $`r \ge 2`$, pairing color $`j`$ in $`c(P_a)`$ with color $`j + 1 \pmod r`$ in $`c(P_b)`$ bounds $`\mathop{\mathrm{diam}}_X\{c(P_1), \dots, c(P_k)\}`$ by $`D'(Q_1, \dots, Q_r)`$, giving $`R_c'(X, k, r) \le J_k(X) \le \frac{k - 1}{k}`$ and the $`\ell_\infty`$ bound directly.
2. **Zero-median cut configurations in $`\ell_1`$.** Placing $`Q_1, \dots, Q_r`$ on disjoint $`\binom{k}{\lfloor k/2 \rfloor}`$-blocks for $`R_c`$, and on $`s`$-color tuples of $`m`$-subsets with $`sm \le \lfloor k/2 \rfloor`$ for $`R_c'`$, ensures at most $`\lfloor k/2 \rfloor`$ transversals are positive in every coordinate, so $`o = 0`$ minimizes the summed $`\ell_1`$ distance coordinatewise for every choice of convex weights.
3. **Odd-$`k`$ upper bounds in $`\ell_1`$.** At $`r = 1`$, separating hyperplanes reduce the problem to probability weights $`p \in \Delta_{2m+1}`$; when $`\max p_i \le \frac{1}{2m}`$, the unweighted coordinatewise median simultaneously minimizes the $`\ell_1`$ objective for every leave-one-out uniform vertex of that polytope. For $`r \ge 2`$, pairing sorted distances to each color's coordinatewise median preserves spread at most $`D`$, driving the radius down to $`\frac{k - 1}{k + 1}`$.
4. **Dual cancellation in $`\ell_1^0`$, $`H_n`$, and $`V_{k,r}`$.** On $`\ell_1^0`$, any partition of $`\mathbb{N}`$ into $`k`$ index sets yields indicator functionals of dual norm at most $`\frac{1}{2}`$ that sum to zero on every center $`o \in \ell_1^0`$ while evaluating to $`\frac{k - 1}{k}`$ on every point of $`\mathop{\mathrm{conv}} P_a`$; analogous dual cancellations hold in $`H_{sk}`$ and $`V_{k,r}`$.

## Scope and checks

This settles Open Problems 27 and 29 of [`arXiv:2506.13451v1`](https://arxiv.org/abs/2506.13451) and their Section 5.3 $`R_c'`$ companions. Exact values of $`R_c(\ell_1, k, r)`$ for odd $`k \ge 5`$ at small finite $`r \ge 2`$ (between $`\frac{k - 1}{k + 1}`$ and $`\min(\frac{k - 2}{k - 1}, \frac{k - 1}{k + 1} + \frac{k - 1}{kr})`$) and of $`R_c'(\ell_1, k, r)`$ for $`k \ge 4`$ remain open.

- [Complete proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polyanskii-banach-tverberg/PROOF.md)
- [Sources and prior-art check](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polyanskii-banach-tverberg/SOURCES.md)
- [Independent written review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polyanskii-banach-tverberg/REVIEW.md)
- [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3191)

The main arguments were developed with Google Gemini (Gemini Neon) and checked independently by two OpenAI Codex sessions (the first also contributed the classical hyperplane maximizer $`\ell_1^0`$, which the second checked independently), alongside an exact rational-arithmetic check script on finite cases.

<details>
<summary>Citation</summary>

If you use these results, please cite OpenAI Codex and Cinna Davis, *Colorful no-dimensional Tverberg constants in Banach spaces* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polyanskii-banach-tverberg/README.md>, and <https://itsdavis.com/>. Please also credit [Alexander Polyanskii](https://arxiv.org/abs/2506.13451) for the open problems and [Barabanshchikova, Ivanov, and Polyanskii](https://arxiv.org/abs/2408.05814) and [Ivanov and Kadets](https://arxiv.org/abs/2607.04093) for the earlier Banach-space bounds. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
