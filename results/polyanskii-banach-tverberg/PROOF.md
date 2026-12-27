# Colorful no-dimensional Tverberg constants in $`\ell_1`$, $`\ell_\infty`$, and extremal Banach spaces

This file proves the full resolution of Open Problems 27 and 29 and their Section 5.3 inter-color diameter companions from Alexander Polyanskii, *No-dimensional Tverberg-type problems*, [`arXiv:2506.13451v1`](https://arxiv.org/abs/2506.13451) (June 2025, Section 5, pp. 10–13).

## 1. Notation and definitions

Throughout, $`X`$ denotes a real Banach space with norm $`\|\cdot\|_X`$, and $`[n] := \{1, \dots, n\}`$. For a finite nonempty subset $`A \subset X`$, let $`\mathop{\mathrm{conv}} A`$, $`c(A) := \frac{1}{\lvert A\rvert}\sum_{a \in A} a`$, and $`\mathop{\mathrm{diam}}_X(A) := \max_{x, y \in A} \|x - y\|_X`$ denote its convex hull, centroid, and diameter. For $`o \in X`$ and $`\rho \ge 0`$, let $`B_X(o, \rho) := \{x \in X : \|x - o\|_X \le \rho\}`$ be the closed ball of radius $`\rho`$ centered at $`o`$, and $`\mathop{\mathrm{dist}}_X(o, A) := \inf_{a \in A} \|o - a\|_X`$.

Fix integers $`k \ge 2`$ and $`r \ge 1`$, and let $`Q_1, \dots, Q_r \subset X`$ be pairwise disjoint $`k`$-point sets (this requires $`X \ne \{0\}`$, assumed throughout). Write $`P := \bigcup_{j=1}^r Q_j`$. A *transversal partition* of $`P`$ is a partition $`\{P_1, \dots, P_k\}`$ of $`P`$ such that $`\lvert P_a \cap Q_j\rvert = 1`$ for every $`a \in [k]`$ and every $`j \in [r]`$. Define the two diameter normalizations

```math
D(Q_1, \dots, Q_r) := \max_{j \in [r]} \mathop{\mathrm{diam}}_X(Q_j) \qquad (r \ge 1),
```

```math
D'(Q_1, \dots, Q_r) := \mathop{\mathrm{diam}}_X(Q_1, \dots, Q_r) := \max\bigl\{\|x - y\|_X : x \in Q_j,\, y \in Q_{j'},\, j \ne j'\bigr\} \qquad (r \ge 2).
```

Because $`k \ge 2`$ and $`Q_1, \dots, Q_r`$ are pairwise disjoint, $`D(Q_1, \dots, Q_r) > 0`$ for every $`r \ge 1`$ and $`D'(Q_1, \dots, Q_r) > 0`$ for every $`r \ge 2`$.

Following Open Problem 20 and Problem 31 of Polyanskii (`arXiv:2506.13451v1`, pp. 10 and 13), define for $`k \ge 2`$ and $`r \ge 1`$

```math
R_c(X, k, r) := \sup_{Q_1, \dots, Q_r} \inf_{\{P_1, \dots, P_k\}} \inf_{o \in X} \frac{\max_{a \in [k]} \mathop{\mathrm{dist}}_X(o, \mathop{\mathrm{conv}} P_a)}{D(Q_1, \dots, Q_r)},
```

and for $`k \ge 2`$ and $`r \ge 2`$

```math
R_c'(X, k, r) := \sup_{Q_1, \dots, Q_r} \inf_{\{P_1, \dots, P_k\}} \inf_{o \in X} \frac{\max_{a \in [k]} \mathop{\mathrm{dist}}_X(o, \mathop{\mathrm{conv}} P_a)}{D'(Q_1, \dots, Q_r)},
```

where the supremum runs over all collections of pairwise disjoint $`k`$-point subsets $`Q_1, \dots, Q_r \subset X`$ and the first infimum runs over all transversal partitions $`\{P_1, \dots, P_k\}`$. For $`r = 1`$, each part $`P_a`$ is a singleton, so $`J_k(X) := R_c(X, k, 1)`$ is the $`k`$-point Jung constant of $`X`$.

**Remark 1.1 (Closed-ball attainment).** Polyanskii asks for balls meeting all the convex hulls at the stated radius. The definitions above use infima. For the universal ceiling in Corollary 2.2, the global centroid gives the required center. Theorem 2.3 supplies a center for the supremum-norm spaces. In $`\ell_1`$, Corollary 3.3 and Theorems 3.4–3.5 also give actual centers. The argument after Corollary 2.2 explains how to use Theorem 3.4 even when some centroids coincide.

In fact, in $`\ell_1`$ and $`L_1([0,1])`$ the infimum for each input is attained, including in the limiting argument of Remark 4.2. Write either space as $`L_1(\mu)`$, using counting measure for $`\ell_1`$. Fix a transversal partition. In a minimizing sequence for $`\max_a\|p_a-o\|_1`$ with $`p_a\in\mathop{\mathrm{conv}} P_a`$, pass to a subsequence on which every $`p_a`$ converges in norm, using compactness of these finite convex hulls. Put $`g=\sum_{j=1}^r\sum_{q\in Q_j}|q|`$. Every candidate $`p_a`$ lies pointwise between $`-g`$ and $`g`$ almost everywhere. Clipping the centers to this interval cannot increase any distance.

Write the clipped centers as $`g h_n`$ with $`|h_n|\le 1`$, taking $`h_n=0`$ where $`g=0`$. The measure $`g\,d\mu`$ is finite, so a subsequence of $`h_n`$ converges weakly in the Hilbert space $`L_2(g\,d\mu)`$ to some $`h`$. Multiplication by $`g`$ maps this space boundedly into $`L_1(\mu)`$ by Cauchy–Schwarz. Thus the centers converge weakly along this subsequence to $`g h`$. Weak lower semicontinuity of the norm gives the minimum at this center and the limiting hull points. Taking the best of finitely many partitions gives the asserted closed ball for either normalization.

---

## 2. Centroid diameter bounds, universal ceiling, and $`\ell_\infty`$

**Lemma 2.1 (Centroid diameter under both normalizations).** *Let $`X`$ be a real Banach space, $`k \ge 2`$, and $`Q_1, \dots, Q_r \subset X`$ pairwise disjoint $`k`$-point sets. Let $`\{P_1, \dots, P_k\}`$ be any transversal partition of $`Q_1 \cup \dots \cup Q_r`$, and set $`c_a := c(P_a) \in \mathop{\mathrm{conv}} P_a`$ for $`a \in [k]`$. Then:*

1. *For every $`r \ge 1`$, $`\mathop{\mathrm{diam}}_X\{c_1, \dots, c_k\} \le D(Q_1, \dots, Q_r)`$.*
2. *For every $`r \ge 2`$, $`\mathop{\mathrm{diam}}_X\{c_1, \dots, c_k\} \le D'(Q_1, \dots, Q_r)`$.*

*Proof.* Write $`P_a = \{q_{a,1}, \dots, q_{a,r}\}`$ with $`q_{a,j} \in Q_j`$. Fix $`a, b \in [k]`$. For (1),

```math
\|c_a - c_b\|_X = \left\|\frac{1}{r}\sum_{j=1}^r (q_{a,j} - q_{b,j})\right\|_X \le \frac{1}{r}\sum_{j=1}^r \|q_{a,j} - q_{b,j}\|_X \le \max_{j \in [r]} \mathop{\mathrm{diam}}_X(Q_j) = D(Q_1, \dots, Q_r).
```

For (2), assume $`r \ge 2`$ and define the cyclic shift $`\sigma : [r] \to [r]`$ by $`\sigma(j) := j + 1`$ for $`1 \le j \lt r`$ and $`\sigma(r) := 1`$. Because $`r \ge 2`$, $`\sigma`$ is a bijection with $`\sigma(j) \ne j`$ for every $`j \in [r]`$. Reindexing the second sum yields

```math
c_a - c_b = \frac{1}{r}\sum_{j=1}^r q_{a,j} - \frac{1}{r}\sum_{j=1}^r q_{b,\sigma(j)} = \frac{1}{r}\sum_{j=1}^r \bigl(q_{a,j} - q_{b,\sigma(j)}\bigr).
```

Since $`q_{a,j} \in Q_j`$ and $`q_{b,\sigma(j)} \in Q_{\sigma(j)}`$ belong to distinct color classes,

```math
\|c_a - c_b\|_X \le \frac{1}{r}\sum_{j=1}^r \|q_{a,j} - q_{b,\sigma(j)}\|_X \le D'(Q_1, \dots, Q_r).
```

This proves both bounds. $`\square`$

**Corollary 2.2 (Reduction to $`J_k(X)`$ and universal ceiling).** *For every nonzero real Banach space $`X`$ and every integer $`k \ge 2`$,*

```math
R_c(X, k, r) \le J_k(X) \le \frac{k - 1}{k} \quad (r \ge 1), \qquad R_c'(X, k, r) \le J_k(X) \le \frac{k - 1}{k} \quad (r \ge 2).
```

*Moreover, for every collection $`Q_1, \dots, Q_r`$ and every transversal partition $`\{P_1, \dots, P_k\}`$, the global centroid $`o := c(P) = \frac{1}{k}\sum_{a=1}^k c(P_a)`$ satisfies $`\|c(P_a) - o\|_X \le \frac{k-1}{k} D(Q_1, \dots, Q_r)`$ (for $`r \ge 1`$) and $`\|c(P_a) - o\|_X \le \frac{k-1}{k} D'(Q_1, \dots, Q_r)`$ (for $`r \ge 2`$) for all $`a \in [k]`$.*

*Proof.* Fix any transversal partition $`\{P_1, \dots, P_k\}`$ and put $`c_a := c(P_a)`$, $`\Delta := \mathop{\mathrm{diam}}_X\{c_1, \dots, c_k\}`$. For $`o = \frac{1}{k}\sum_{b=1}^k c_b`$,

```math
\|c_a - o\|_X = \left\|\frac{1}{k}\sum_{b \ne a} (c_a - c_b)\right\|_X \le \frac{k - 1}{k}\Delta.
```

Combined with Lemma 2.1, this gives both closed-ball bounds at $`\frac{k-1}{k}`$ (and at $`r = 1`$ reproduces Bohnenblust's bound $`J_k(X) \le \frac{k-1}{k}`$).

To prove $`\inf_{x \in X} \max_{a \in [k]} \|c_a - x\|_X \le J_k(X)\,\Delta`$: if $`\Delta = 0`$, take $`x = c_1`$. If $`\Delta > 0`$, pick a unit vector $`u \in X`$ and for any $`\delta > 0`$ choose distinct scalars $`\eta_1, \dots, \eta_k \in [0, \delta]`$ so that the points $`\tilde{c}_a := c_a + \eta_a u`$ are pairwise distinct. Then $`\mathop{\mathrm{diam}}_X\{\tilde{c}_1, \dots, \tilde{c}_k\} \le \Delta + 2\delta`$. By the definition of $`J_k(X)`$, for every $`\varepsilon > 0`$ there exists $`x \in X`$ such that $`\|\tilde{c}_a - x\|_X \le (J_k(X) + \varepsilon)(\Delta + 2\delta)`$ for all $`a \in [k]`$, hence $`\|c_a - x\|_X \le (J_k(X) + \varepsilon)(\Delta + 2\delta) + \delta`$. Letting $`\delta \to 0`$ and $`\varepsilon \to 0`$ gives $`\inf_{x \in X} \max_{a \in [k]} \|c_a - x\|_X \le J_k(X)\,\Delta`$. Applying Lemma 2.1 completes the proof. $`\square`$

**Centers in $`\ell_1`$.** The limiting argument above bounds an infimum in a general space. In $`\ell_1`$, apply the upper-bound proof of Theorem 3.4 directly to the list $`c_1,\dots,c_k`$. If $`\Delta=0`$, take $`x=c_1`$. Otherwise, for odd $`k`$ the truncation and median argument allows repeated entries, and for even $`k`$ the mean works by the estimate above. Thus a single $`x\in\ell_1`$ satisfies $`\|c_a-x\|_1\le J_k(\ell_1)\Delta`$ for every $`a`$. Each $`c_a`$ belongs to $`\mathop{\mathrm{conv}} P_a`$, and Lemma 2.1 bounds $`\Delta`$ by $`D`$ and also by $`D'`$ when $`r\ge 2`$.

**Theorem 2.3 (Exact values for $`\ell_\infty`$, $`c_0`$, and $`C([0,1])`$).** *Let $`X \in \{\ell_\infty, c_0, C([0,1])\}`$. Then*

```math
R_c(X, k, r) = \frac{1}{2} \quad (\forall\, k \ge 2,\, r \ge 1), \qquad R_c'(X, k, r) = \frac{1}{2} \quad (\forall\, k \ge 2,\, r \ge 2).
```

*Proof.* **Upper bound.** Let $`Q_1, \dots, Q_r \subset X`$ be pairwise disjoint $`k`$-point sets, choose any transversal partition $`\{P_1, \dots, P_k\}`$, and let $`c_a := c(P_a) \in \mathop{\mathrm{conv}} P_a`$. View elements of $`X`$ as bounded real functions on $`T`$ (with $`T = \mathbb{N}`$ for $`\ell_\infty`$ and $`c_0`$, and $`T = [0,1]`$ for $`C([0,1])`$). Define $`o : T \to \mathbb{R}`$ pointwise by

```math
o(t) := \frac{1}{2}\Bigl(\min_{a \in [k]} c_a(t) + \max_{a \in [k]} c_a(t)\Bigr).
```

Clearly $`o \in \ell_\infty`$ when $`c_a \in \ell_\infty`$; when $`c_a \in c_0`$, $`\lvert o(m)\rvert \le \max_{a \in [k]} \lvert c_a(m)\rvert \to 0`$ as $`m \to \infty`$, so $`o \in c_0`$; when $`c_a \in C([0,1])`$, $`o`$ is continuous because the pointwise minimum and maximum of finitely many continuous functions are continuous. For every $`t \in T`$ and every $`a \in [k]`$,

```math
\lvert c_a(t) - o(t)\rvert \le \frac{1}{2}\Bigl(\max_{b \in [k]} c_b(t) - \min_{b \in [k]} c_b(t)\Bigr) \le \frac{1}{2}\max_{b, b' \in [k]} \|c_b - c_{b'}\|_X = \frac{1}{2}\mathop{\mathrm{diam}}_X\{c_1, \dots, c_k\}.
```

Taking the supremum over $`t \in T`$ and applying Lemma 2.1 gives $`\|c_a - o\|_X \le \frac{1}{2} D(Q_1, \dots, Q_r)`$ (for $`r \ge 1`$) and $`\|c_a - o\|_X \le \frac{1}{2} D'(Q_1, \dots, Q_r)`$ (for $`r \ge 2`$).

**Lower bound.** Put $`N := kr`$ and consider the linear map $`\Phi : \ell_1^N \to \ell_\infty^{2^N}`$ defined by $`(\Phi(x))_\sigma := \sum_{m=1}^N \sigma_m x_m`$ for $`\sigma \in \{-1, +1\}^N`$. For every $`x \in \ell_1^N`$, $`\max_{\sigma} \lvert \sum_m \sigma_m x_m\rvert = \sum_m \lvert x_m\rvert = \|x\|_1`$, so $`\Phi`$ is an isometric embedding. Moreover, $`\ell_\infty^{2^N}`$ embeds isometrically into $`\ell_\infty`$ and $`c_0`$ (by zero padding), and into $`C([0,1])`$ by assigning the $`2^N`$ coordinates to distinct nodes $`0 = t_1 \lt t_2 \lt \dots \lt t_{2^N} = 1`$ and interpolating linearly between consecutive nodes (the maximum absolute value of a piecewise linear function is attained at its nodes).

Let $`\Psi : \ell_1^N \to X`$ be the resulting isometric embedding and put $`Q_j := \{\Psi(e_{(j-1)k+1}), \dots, \Psi(e_{jk})\}`$ for $`j \in [r]`$, where $`e_1, \dots, e_N`$ is the standard basis of $`\ell_1^N`$. All $`kr`$ points are pairwise at distance $`2`$, so $`D(Q_1, \dots, Q_r) = 2`$ (and $`D'(Q_1, \dots, Q_r) = 2`$ when $`r \ge 2`$). For any transversal partition $`\{P_1, \dots, P_k\}`$, any $`p_1 \in \mathop{\mathrm{conv}} P_1`$, and any $`p_2 \in \mathop{\mathrm{conv}} P_2`$, the preimages $`\Psi^{-1}(p_1)`$ and $`\Psi^{-1}(p_2)`$ are nonnegative vectors in $`\ell_1^N`$ with disjoint supports and coordinate sum $`1`$, so $`\|p_1 - p_2\|_X = \|\Psi^{-1}(p_1) - \Psi^{-1}(p_2)\|_1 = 2`$. By the triangle inequality, for every $`o \in X`$,

```math
\max\bigl(\|p_1 - o\|_X,\, \|p_2 - o\|_X\bigr) \ge \frac{1}{2}\|p_1 - p_2\|_X = 1.
```

Dividing by $`2`$ yields $`R_c(X, k, r) \ge \frac{1}{2}`$ and (for $`r \ge 2`$) $`R_c'(X, k, r) \ge \frac{1}{2}`$. $`\square`$

---

## 3. Exact values and asymptotics of $`R_c(\ell_1, k, r)`$ (Open Problem 27)

We first record an elementary one-dimensional inequality used in both Section 3 and Section 4.

**Lemma 3.1 (Zero-median lower bound).** *Let $`x_1, \dots, x_k \ge 0`$ be real numbers such that at most $`\lfloor k/2 \rfloor`$ of them are strictly positive. Then for every $`t \in \mathbb{R}`$,*

```math
\sum_{a=1}^k \lvert x_a - t\rvert \ge \sum_{a=1}^k x_a.
```

*Proof.* Let $`I := \{a \in [k] : x_a > 0\}`$, so $`\lvert I\rvert \le \lfloor k/2 \rfloor \le k - \lvert I\rvert`$. If $`t \le 0`$, then $`\lvert x_a - t\rvert = x_a - t \ge x_a`$ for every $`a \in [k]`$, and summing gives the claim. If $`t > 0`$, then $`\lvert x_a - t\rvert \ge x_a - t`$ for every $`a \in I`$ and $`\lvert x_a - t\rvert = t`$ for every $`a \notin I`$; summing gives

```math
\sum_{a=1}^k \lvert x_a - t\rvert \ge \sum_{a \in I} (x_a - t) + (k - \lvert I\rvert)t = \sum_{a \in I} x_a + (k - 2\lvert I\rvert)t \ge \sum_{a=1}^k x_a. \qquad \square
```

**Theorem 3.2 (Lower bound for $`R_c(\ell_1, k, r)`$).** *For all integers $`k \ge 2`$ and $`r \ge 1`$, with $`m := \lfloor k/2 \rfloor`$,*

```math
R_c(\ell_1, k, r) \ge \frac{k - 1}{2(k - m)} = \begin{cases} \dfrac{k - 1}{k} & \text{if } k \text{ is even,} \\[8pt] \dfrac{k - 1}{k + 1} & \text{if } k \text{ is odd.} \end{cases}
```

*Proof.* Let $`N := \binom{k}{m}`$ and index $`rN`$ coordinates of $`\ell_1`$ by pairs $`(j, A) \in [r] \times \binom{[k]}{m}`$ (setting all other coordinates of $`\ell_1`$ to $`0`$). Define $`Q_j := \{q_{1,j}, \dots, q_{k,j}\} \subset \ell_1`$ by

```math
(q_{i,j})_{(j', A)} := \begin{cases} 1 & \text{if } j' = j \text{ and } i \in A, \\ 0 & \text{otherwise.} \end{cases}
```

Because $`1 \le m \le k - 1`$:

- For fixed $`j \in [r]`$ and distinct $`i, i' \in [k]`$, the vectors $`q_{i,j}`$ and $`q_{i',j}`$ differ precisely on the coordinates $`(j, A)`$ with $`\lvert A \cap \{i, i'\}\rvert = 1`$, of which there are $`2\binom{k-2}{m-1} > 0`$. Hence $`\|q_{i,j} - q_{i',j}\|_1 = 2\binom{k-2}{m-1}`$, and $`D(Q_1, \dots, Q_r) = 2\binom{k-2}{m-1}`$.
- For $`j \ne j'`$ and any $`i, i' \in [k]`$, $`q_{i,j}`$ and $`q_{i',j'}`$ have disjoint supports of size $`\binom{k-1}{m-1} \ge 1`$, so $`\|q_{i,j} - q_{i',j'}\|_1 = 2\binom{k-1}{m-1} > 0`$.

Thus all $`kr`$ points are pairwise distinct, so $`Q_1, \dots, Q_r`$ are pairwise disjoint $`k`$-point sets.

Now let $`\{P_1, \dots, P_k\}`$ be any transversal partition, written $`P_a = \{q_{\pi_j(a), j} : j \in [r]\}`$ for permutations $`\pi_1, \dots, \pi_r \in S_k`$. Take arbitrary points $`p_a = \sum_{j=1}^r \lambda_{a,j} q_{\pi_j(a), j} \in \mathop{\mathrm{conv}} P_a`$ ($`\lambda_{a,j} \ge 0`$, $`\sum_{j=1}^r \lambda_{a,j} = 1`$) and any center $`o \in \ell_1`$. Restricting the $`\ell_1`$-norm to the coordinate set $`[r] \times \binom{[k]}{m}`$ can only decrease each distance:

```math
\sum_{a=1}^k \|p_a - o\|_1 \ge \sum_{j=1}^r \sum_{A \in \binom{[k]}{m}} \sum_{a=1}^k \lvert (p_a)_{(j,A)} - o_{(j,A)}\rvert.
```

For each fixed $`(j, A)`$, we have $`(p_a)_{(j,A)} = \lambda_{a,j} \ge 0`$ if $`\pi_j(a) \in A`$, and $`(p_a)_{(j,A)} = 0`$ otherwise. Since $`\pi_j`$ is a bijection, at most $`\lvert A\rvert = m = \lfloor k/2 \rfloor`$ of the numbers $`(p_1)_{(j,A)}, \dots, (p_k)_{(j,A)}`$ are strictly positive. Applying Lemma 3.1 to each coordinate $`(j, A)`$ yields

```math
\sum_{a=1}^k \lvert (p_a)_{(j,A)} - o_{(j,A)}\rvert \ge \sum_{a : \pi_j(a) \in A} \lambda_{a,j}.
```

Summing over all $`A \in \binom{[k]}{m}`$ and then over $`j \in [r]`$ — using that each element $`\pi_j(a) \in [k]`$ belongs to exactly $`\binom{k-1}{m-1}`$ subsets $`A \in \binom{[k]}{m}`$ — gives

```math
\sum_{a=1}^k \|p_a - o\|_1 \ge \sum_{j=1}^r \binom{k - 1}{m - 1} \sum_{a=1}^k \lambda_{a,j} = \binom{k - 1}{m - 1} \sum_{a=1}^k \sum_{j=1}^r \lambda_{a,j} = k \binom{k - 1}{m - 1}.
```

Hence $`\max_{a \in [k]} \|p_a - o\|_1 \ge \binom{k-1}{m-1}`$. Dividing by $`D(Q_1, \dots, Q_r) = 2\binom{k-2}{m-1}`$ gives

```math
R_c(\ell_1, k, r) \ge \frac{\binom{k - 1}{m - 1}}{2\binom{k - 2}{m - 1}} = \frac{k - 1}{2(k - m)}. \qquad \square
```

**Corollary 3.3 (Exact value for all even $`k`$).** *For every even integer $`k \ge 2`$ and every integer $`r \ge 1`$,*

```math
R_c(\ell_1, k, r) = \frac{k - 1}{k}.
```

*Proof.* Combine Theorem 3.2 with Corollary 2.2. $`\square`$

Next we evaluate the exact $`k`$-point Jung constant $`J_k(\ell_1) = R_c(\ell_1, k, 1)`$ for every $`k \ge 2`$.

**Theorem 3.4 (Exact $`k`$-point Jung constant of $`\ell_1`$).** *For every integer $`k \ge 2`$,*

```math
J_k(\ell_1) = R_c(\ell_1, k, 1) = \frac{2\lfloor k/2 \rfloor - 1}{2\lfloor k/2 \rfloor} = \begin{cases} \dfrac{k - 1}{k} & \text{if } k \text{ is even,} \\[8pt] \dfrac{k - 2}{k - 1} & \text{if } k \ge 3 \text{ is odd.} \end{cases}
```

*Proof.* Even $`k`$ is Corollary 3.3 at $`r = 1`$. Assume $`k = 2m + 1 \ge 3`$ is odd.

**Lower bound.** Take the $`2m`$-point configuration $`v_1, \dots, v_{2m} \subset \ell_1`$ from Theorem 3.2 (at $`k' = 2m, r = 1`$), rescaled so that $`\mathop{\mathrm{diam}}_1\{v_1, \dots, v_{2m}\} = 1`$. By Theorem 3.2, every closed ball in $`\ell_1`$ containing $`\{v_1, \dots, v_{2m}\}`$ has radius at least $`\frac{2m - 1}{2m}`$. Choose a coordinate $`e_{\text{new}}`$ outside the finite support of $`v_1, \dots, v_{2m}`$, fix $`\varepsilon > 0`$, and put $`v_{2m+1} := v_1 + \varepsilon e_{\text{new}}`$. Then $`v_1, \dots, v_{2m+1}`$ are pairwise distinct, $`\mathop{\mathrm{diam}}_1\{v_1, \dots, v_{2m+1}\} = 1 + \varepsilon`$, and every ball covering $`\{v_1, \dots, v_{2m+1}\}`$ covers $`\{v_1, \dots, v_{2m}\}`$, so its radius is at least $`\frac{2m - 1}{2m}`$. Letting $`\varepsilon \to 0`$ gives $`J_{2m+1}(\ell_1) \ge \frac{2m - 1}{2m} = \frac{k - 2}{k - 1}`$.

**Upper bound (with closed-ball attainment in $`\ell_1`$ ).** Let $`v_1, \dots, v_k \in \ell_1`$ be any $`k`$ points with $`D := \mathop{\mathrm{diam}}_1\{v_1, \dots, v_k\} > 0`$. For each integer $`N \ge 1`$, let $`v_i^{(N)} \in \mathbb{R}^N`$ denote the truncation of $`v_i`$ to its first $`N`$ coordinates, so $`\mathop{\mathrm{diam}}_1\{v_1^{(N)}, \dots, v_k^{(N)}\} \le D`$. Consider the compact convex box

```math
K_N := \prod_{c=1}^N \Bigl[\min_{i \in [k]} (v_i)_c,\; \max_{i \in [k]} (v_i)_c\Bigr] \subset \mathbb{R}^N,
```

and set

```math
\rho_N := \min_{x \in K_N} \max_{i \in [k]} \|v_i^{(N)} - x\|_1.
```

Define the convex set $`C_N := \{y \in \mathbb{R}^k : \exists\, x \in K_N \text{ with } \|v_i^{(N)} - x\|_1 \le y_i \text{ for all } i \in [k]\}`$ and the open convex orthant $`U_N := (-\infty, \rho_N)^k`$. By definition of $`\rho_N`$, $`C_N \cap U_N = \emptyset`$. By the finite-dimensional separating hyperplane theorem, there exist a nonzero vector $`p \in \mathbb{R}^k`$ and $`\alpha \in \mathbb{R}`$ such that $`\langle p, u \rangle \le \alpha \le \langle p, y \rangle`$ for all $`u \in U_N`$ and $`y \in C_N`$. Because $`U_N`$ is unbounded below in every coordinate, $`p_i \ge 0`$ for every $`i \in [k]`$. Rescaling so that $`\sum_{i=1}^k p_i = 1`$ and letting $`u \to (\rho_N, \dots, \rho_N)`$ yields $`\alpha \ge \rho_N`$, so

```math
\sum_{i=1}^k p_i \|v_i^{(N)} - x\|_1 \ge \rho_N \qquad \text{for every } x \in K_N.
```

We consider two cases for this probability vector $`p`$:

- *Case 1:* $`p_\ell \ge \frac{1}{2m}`$ for some $`\ell \in [k]`$. Taking $`x := v_\ell^{(N)} \in K_N`$ gives

```math
\rho_N \le \sum_{i \ne \ell} p_i \|v_i^{(N)} - v_\ell^{(N)}\|_1 \le (1 - p_\ell) D \le \frac{2m - 1}{2m} D.
```

- *Case 2:* $`p_\ell \le \frac{1}{2m}`$ for every $`\ell \in [k]`$. Let $`x^* \in K_N`$ be the coordinatewise median of $`v_1^{(N)}, \dots, v_{2m+1}^{(N)}`$: for each $`c \in [N]`$, $`x^*_c`$ is the $`(m+1)`$-st smallest entry among $`(v_1)_c, \dots, (v_{2m+1})_c`$. For each $`\ell \in [k]`$, define the uniform probability vector $`p^{(\ell)} \in \mathbb{R}^k`$ on $`[k] \setminus \{\ell\}`$ by $`p^{(\ell)}_i := \frac{1}{2m}`$ for $`i \ne \ell`$ and $`p^{(\ell)}_\ell := 0`$, and set $`w_\ell := 1 - 2m p_\ell \ge 0`$. Then

```math
\sum_{\ell=1}^{2m+1} w_\ell = (2m + 1) - 2m \sum_{\ell=1}^{2m+1} p_\ell = 1,
```

and for every $`i \in [k]`$,

```math
\sum_{\ell=1}^{2m+1} w_\ell p^{(\ell)}_i = \frac{1}{2m} \sum_{\ell \ne i} w_\ell = \frac{1 - w_i}{2m} = p_i.
```

Thus $`p = \sum_{\ell=1}^{2m+1} w_\ell p^{(\ell)}`$. Now fix $`\ell \in [k]`$ and any coordinate $`c \in [N]`$. Write the sorted values of $`\{(v_i)_c : i \in [k]\}`$ as $`a_1 \le \dots \le a_{2m+1}`$, so $`x^*_c = a_{m+1}`$. Removing the single value $`(v_\ell)_c = a_s`$ leaves $`2m`$ sorted values $`b_1 \le \dots \le b_{2m}`$. Checking all three possibilities ($`s \le m`$ gives $`b_m = a_{m+1} \le b_{m+1}`$; $`s = m+1`$ gives $`b_m = a_m \le a_{m+1} \le a_{m+2} = b_{m+1}`$; $`s \ge m+2`$ gives $`b_m \le a_{m+1} = b_{m+1}`$) shows that $`x^*_c \in [b_m, b_{m+1}]`$ in every case. Because every point in $`[b_m, b_{m+1}]`$ minimizes $`t \mapsto \sum_{u=1}^{2m} \lvert b_u - t\rvert`$ over $`t \in \mathbb{R}`$, choosing any $`j \in [k] \setminus \{\ell\}`$ and summing over $`c \in [N]`$ yields

```math
\sum_{i=1}^k p^{(\ell)}_i \|v_i^{(N)} - x^*\|_1 = \frac{1}{2m}\sum_{i \ne \ell} \|v_i^{(N)} - x^*\|_1 \le \frac{1}{2m}\sum_{i \ne \ell} \|v_i^{(N)} - v_j^{(N)}\|_1 \le \frac{2m - 1}{2m} D,
```

since the $`i = j`$ term vanishes and the remaining $`2m - 1`$ terms are each at most $`D`$. Averaging with the weights $`w_\ell`$ gives

```math
\rho_N \le \sum_{i=1}^k p_i \|v_i^{(N)} - x^*\|_1 = \sum_{\ell=1}^{2m+1} w_\ell \sum_{i=1}^k p^{(\ell)}_i \|v_i^{(N)} - x^*\|_1 \le \frac{2m - 1}{2m} D.
```

Therefore, for every $`N \ge 1`$, there exists $`x^{(N)} \in K_N`$ (extended by zeros for $`c > N`$) such that $`\|v_i^{(N)} - x^{(N)}\|_1 \le \frac{2m - 1}{2m} D`$ for all $`i \in [k]`$. Every coordinate satisfies $`\lvert x^{(N)}_c\rvert \le M_c := \sum_{i=1}^k \lvert (v_i)_c\rvert`$, where $`\sum_{c=1}^\infty M_c = \sum_{i=1}^k \|v_i\|_1 \lt \infty`$. By diagonalization, extract a subsequence $`x^{(N_t)}`$ converging coordinatewise to some $`x \in \mathbb{R}^{\mathbb{N}}`$. Then $`\lvert x_c\rvert \le M_c`$ implies $`x \in \ell_1`$, and for every $`i \in [k]`$ and every finite $`M \ge 1`$,

```math
\sum_{c=1}^M \lvert (v_i)_c - x_c\rvert = \lim_{t \to \infty} \sum_{c=1}^M \lvert (v_i)_c - x^{(N_t)}_c\rvert \le \liminf_{t \to \infty} \|v_i^{(N_t)} - x^{(N_t)}\|_1 \le \frac{2m - 1}{2m} D.
```

Letting $`M \to \infty`$ gives $`\|v_i - x\|_1 \le \frac{2m - 1}{2m} D`$ for all $`i \in [k]`$. $`\square`$

For odd $`k \ge 5`$, the colorful constant $`R_c(\ell_1, k, r)`$ strictly drops below $`J_k(\ell_1) = \frac{k-2}{k-1}`$ as $`r`$ grows, converging to the lower bound $`\frac{k-1}{k+1}`$ of Theorem 3.2.

**Theorem 3.5 (Asymptotics of $`R_c(\ell_1, k, r)`$ for odd $`k`$).** *For every odd integer $`k = 2m + 1 \ge 3`$ and every integer $`r \ge 1`$,*

```math
\frac{k - 1}{k + 1} \le R_c(\ell_1, k, r) \le \min\!\left(\frac{k - 2}{k - 1},\; \frac{k - 1}{k + 1} + \frac{k - 1}{kr}\right).
```

*In particular:*

1. *$`R_c(\ell_1, 3, r) = \frac{1}{2}`$ for every $`r \ge 1`$.*
2. *$`\lim_{r \to \infty} R_c(\ell_1, k, r) = \frac{k - 1}{k + 1}`$ for every odd $`k \ge 3`$.*
3. *For every odd $`k \ge 5`$, $`R_c(\ell_1, k, r) \lt R_c(\ell_1, k, 1) = \frac{k - 2}{k - 1}`$ whenever $`r > \frac{(k-1)^2(k+1)}{k(k-3)}`$ (for example, for $`k = 5`$ and all $`r \ge 10`$, $`R_c(\ell_1, 5, r) \le \frac{2}{3} + \frac{4}{5r} \lt \frac{3}{4}`$).*

*Proof.* The lower bound is Theorem 3.2, and the first upper bound $`R_c(\ell_1, k, r) \le J_k(\ell_1) = \frac{k - 2}{k - 1}`$ uses the closed-ball argument after Corollary 2.2 and the value in Theorem 3.4. It remains to prove $`R_c(\ell_1, k, r) \le \frac{k - 1}{k + 1} + \frac{k - 1}{kr}`$ with closed-ball attainment.

Let $`Q_1, \dots, Q_r \subset \ell_1`$ be pairwise disjoint $`k`$-point sets with $`D := D(Q_1, \dots, Q_r)`$. For each $`j \in [r]`$, let $`x^*_j \in \ell_1`$ be the coordinatewise median of $`Q_j`$; since $`\lvert (x^*_j)_c\rvert \le \sum_{q \in Q_j} \lvert q_c\rvert`$ in every coordinate $`c`$, we have $`x^*_j \in \ell_1`$.

**Step 1 (Average distance to the coordinatewise median).** For any $`2m + 1`$ real numbers $`a_1 \le \dots \le a_{2m+1}`$ with gaps $`\delta_s := a_{s+1} - a_s \ge 0`$ ($`s \in [2m]`$),

```math
\sum_{i=1}^{2m+1} \lvert a_i - a_{m+1}\rvert = \sum_{s=1}^{2m} \min(s,\, 2m + 1 - s)\,\delta_s,
\qquad
\sum_{1 \le i \lt i' \le 2m+1} (a_{i'} - a_i) = \sum_{s=1}^{2m} s(2m + 1 - s)\,\delta_s.
```

Because $`s + (2m + 1 - s) = 2m + 1`$, we have $`\max(s, 2m + 1 - s) \ge m + 1`$, and hence $`s(2m + 1 - s) \ge (m + 1)\min(s, 2m + 1 - s)`$ for every $`s \in [2m]`$. Summing the resulting inequality over all coordinates $`c \ge 1`$ for $`Q_j`$ gives

```math
\sum_{q \in Q_j} \|q - x^*_j\|_1 \le \frac{1}{m + 1} \sum_{\{q, q'\} \subset Q_j} \|q - q'\|_1 \le \frac{1}{m + 1}\binom{2m + 1}{2} D = \frac{m(2m + 1)}{m + 1} D.
```

Dividing by $`k = 2m + 1`$ yields

```math
\frac{1}{k}\sum_{q \in Q_j} \|q - x^*_j\|_1 \le \frac{m}{m + 1} D = \frac{k - 1}{k + 1} D.
```

**Step 2 (Greedy spread preservation).** For each $`j \in [r]`$ and $`q \in Q_j`$, set $`d_j(q) := \|q - x^*_j\|_1`$. By the triangle inequality, $`\lvert d_j(q) - d_j(q')\rvert \le \|q - q'\|_1 \le D`$ for all $`q, q' \in Q_j`$. Build a transversal partition $`P_a = \{q_{a,1}, \dots, q_{a,r}\}`$ ($`a \in [k]`$) inductively over $`j = 1, \dots, r`$ by setting $`S_a^{(0)} := 0`$ and, at step $`j`$, ordering the indices $`a \in [k]`$ so that $`S^{(j-1)}`$ is nondecreasing, ordering $`Q_j`$ so that $`d_j`$ is nonincreasing, pairing them in that order, and setting $`S_a^{(j)} := S_a^{(j-1)} + d_j(q_{a,j})`$.

We claim by induction on $`j`$ that $`\max_{a \in [k]} S_a^{(j)} - \min_{a \in [k]} S_a^{(j)} \le D`$. This holds for $`j = 0`$. Assuming it holds at $`j - 1`$, relabel so that $`S_1^{(j-1)} \le \dots \le S_k^{(j-1)}`$ and $`d_j(q_{1,j}) \ge \dots \ge d_j(q_{k,j})`$. For any $`1 \le a \le b \le k`$,

```math
S_a^{(j)} - S_b^{(j)} = \bigl(S_a^{(j-1)} - S_b^{(j-1)}\bigr) + \bigl(d_j(q_{a,j}) - d_j(q_{b,j})\bigr) \le 0 + D = D,
```

```math
S_b^{(j)} - S_a^{(j)} = \bigl(S_b^{(j-1)} - S_a^{(j-1)}\bigr) + \bigl(d_j(q_{b,j}) - d_j(q_{a,j})\bigr) \le D + 0 = D.
```

Thus $`\max_a S_a^{(r)} - \min_a S_a^{(r)} \le D`$.

**Step 3 (Final radius bound).** Let $`o := \frac{1}{r}\sum_{j=1}^r x^*_j \in \ell_1`$ and $`c_a := c(P_a) \in \mathop{\mathrm{conv}} P_a`$. Then $`\|c_a - o\|_1 \le \frac{1}{r}\sum_{j=1}^r \|q_{a,j} - x^*_j\|_1 = \frac{1}{r} S_a^{(r)}`$. Using Step 1 and Step 2,

```math
\max_{a \in [k]} S_a^{(r)} - \frac{1}{k}\sum_{a=1}^k S_a^{(r)} = \frac{1}{k}\sum_{a=1}^k \Bigl(\max_{b \in [k]} S_b^{(r)} - S_a^{(r)}\Bigr) \le \frac{k - 1}{k}\Bigl(\max_{b \in [k]} S_b^{(r)} - \min_{b \in [k]} S_b^{(r)}\Bigr) \le \frac{k - 1}{k} D,
```

while $`\frac{1}{k}\sum_{a=1}^k S_a^{(r)} = \sum_{j=1}^r \frac{1}{k}\sum_{q \in Q_j} d_j(q) \le r\frac{k - 1}{k + 1} D`$. Dividing by $`r`$ yields

```math
\max_{a \in [k]} \|c_a - o\|_1 \le \left(\frac{k - 1}{k + 1} + \frac{k - 1}{kr}\right) D.
```

The final assertions follow immediately: for $`k = 3`$, $`\frac{k-1}{k+1} = \frac{k-2}{k-1} = \frac{1}{2}`$; for odd $`k \ge 5`$, $`\frac{k-1}{k+1} + \frac{k-1}{kr} \lt \frac{k-2}{k-1}`$ rearranges to $`\frac{k-1}{kr} \lt \frac{k-3}{(k-1)(k+1)}`$, i.e., $`r > \frac{(k-1)^2(k+1)}{k(k-3)}`$. $`\square`$

**Corollary 3.6 (Complete resolution of Open Problem 27 and sharpness of Lemma 22).**

1. *$`R_c(\ell_\infty, k, r) = \frac{1}{2}`$ holds for all $`k \ge 2`$ and $`r \ge 1`$.*
2. *$`R_c(\ell_1, k, r) = \frac{1}{2}`$ holds if and only if $`k \in \{2, 3\}`$ (for every $`r \ge 1`$). For every $`k \ge 4`$ and every $`r \ge 1`$, $`R_c(\ell_1, k, r) > \frac{1}{2}`$.*
3. *The constant $`2`$ in Polyanskii's Lemma 22 ($`R_c(Y, k, r) \le 2 R_c(X, k, r)`$ for a subspace $`Y \subset X`$) is sharp for every fixed $`r \ge 1`$: taking an isometric embedding $`\ell_1 \hookrightarrow \ell_\infty`$, Corollary 3.3 and Theorem 2.3 give $`R_c(\ell_1, k, r) / R_c(\ell_\infty, k, r) = \frac{2(k - 1)}{k} \to 2`$ along even $`k \to \infty`$.*

---

## 4. Exact threshold dichotomy for $`R_c'(\ell_1, k, r)`$ (Section 5.3 companion of Open Problem 27)

We now resolve the Section 5.3 inter-color diameter companion of Open Problem 27 for every valid pair $`(k, r)`$.

**Theorem 4.1 (Exact threshold dichotomy for $`R_c'(\ell_1, k, r)`$).** *Let $`k \ge 2`$ and $`r \ge 2`$ be integers.*

1. *If $`k \in \{2, 3\}`$, then $`R_c'(\ell_1, k, r) = \frac{1}{2}`$.*
2. *If $`k \ge 4`$, put $`s := \min(r, \lfloor k/2 \rfloor)`$ and $`m := \lfloor \lfloor k/2 \rfloor / s \rfloor`$. Then $`s \ge 2`$, $`m \ge 1`$, and*

```math
R_c'(\ell_1, k, r) \ge \frac{1}{2\left(1 - \dfrac{(s - 1)m}{(r - 1)k}\right)} > \frac{1}{2}.
```

*Consequently, $`R_c'(\ell_1, k, r) = \frac{1}{2}`$ holds if and only if $`k \in \{2, 3\}`$.*

*Proof.* For (1), the closed-ball argument after Corollary 2.2 and the value in Theorem 3.4 give $`R_c'(\ell_1, k, r) \le J_k(\ell_1) = \frac{1}{2}`$ for $`k \in \{2, 3\}`$, while the standard basis configuration $`Q_j = \{e_{(j-1)k+1}, \dots, e_{jk}\} \subset \ell_1`$ has $`D' = 2`$ and pairwise distance $`2`$ between points of distinct convex hulls $`\mathop{\mathrm{conv}} P_a`$, giving $`R_c'(\ell_1, k, r) \ge \frac{1}{2}`$.

For (2), assume $`k \ge 4`$ and $`r \ge 2`$. Then $`2 \le s \le \min(r, \lfloor k/2 \rfloor)`$ and $`m \ge 1`$ satisfy $`sm \le \lfloor k/2 \rfloor \le k/2`$. In particular,

```math
0 \lt \frac{(s - 1)m}{(r - 1)k} \lt \frac{sm}{(r - 1)k} \le \frac{1}{2},
```

so the denominator $`2\bigl(1 - \frac{(s-1)m}{(r-1)k}\bigr)`$ lies strictly in $`(1, 2)`$.

Define the finite coordinate set

```math
\Omega := \left\{\bigl(T,\, (A_t)_{t \in T}\bigr) : T \in \binom{[r]}{s},\; A_t \in \binom{[k]}{m} \text{ for all } t \in T\right\},
```

of cardinality $`\lvert \Omega\rvert = \binom{r}{s}\binom{k}{m}^s`$. Embed $`\ell_1(\Omega) \subset \ell_1`$ on the first $`\lvert \Omega\rvert`$ coordinates and define $`Q_j := \{q_{1,j}, \dots, q_{k,j}\}`$ for $`j \in [r]`$ by

```math
(q_{i,j})_{(T, (A_t)_{t \in T})} := \begin{cases} 1 & \text{if } j \in T \text{ and } i \in A_j, \\ 0 & \text{otherwise.} \end{cases}
```

We compute the norms and pairwise distances:

- **Norms:** Each $`q_{i,j}`$ has entry $`1`$ precisely when $`j \in T`$ ($`\binom{r-1}{s-1}`$ choices) and $`i \in A_j`$ ($`\binom{k-1}{m-1}`$ choices, with $`\binom{k}{m}^{s-1}`$ choices for the remaining $`A_t`$), so

```math
\|q_{i,j}\|_1 = \binom{r - 1}{s - 1}\binom{k - 1}{m - 1}\binom{k}{m}^{s-1} = \lvert \Omega\rvert \frac{sm}{rk}.
```

- **Intra-color distances:** Since $`1 \le m \le k/4 \lt k`$, for fixed $`j`$ and $`i \ne i'`$,

```math
\|q_{i,j} - q_{i',j}\|_1 = 2\binom{r - 1}{s - 1}\binom{k - 2}{m - 1}\binom{k}{m}^{s-1} > 0.
```

- **Inter-color distances:** Fix $`j \ne j'`$ and any $`i, i' \in [k]`$. Partition $`\Omega`$ according to $`T \cap \{j, j'\}`$:
  - $`j \in T, j' \notin T`$ ($`\binom{r-2}{s-1}`$ choices of $`T`$): the vectors differ iff $`i \in A_j`$, contributing $`\binom{r-2}{s-1}\binom{k-1}{m-1}\binom{k}{m}^{s-1}`$.
  - $`j' \in T, j \notin T`$ ($`\binom{r-2}{s-1}`$ choices of $`T`$): the vectors differ iff $`i' \in A_{j'}`$, contributing the same amount.
  - $`j, j' \in T`$ ($`\binom{r-2}{s-2}`$ choices of $`T`$, valid since $`s \ge 2`$): the vectors differ iff exactly one of $`i \in A_j`$ and $`i' \in A_{j'}`$ holds, contributing $`2\binom{r-2}{s-2}\binom{k-1}{m-1}\binom{k-1}{m}\binom{k}{m}^{s-2}`$.
  - $`j, j' \notin T`$: both entries are $`0`$.

  Dividing by $`\lvert \Omega\rvert = \binom{r}{s}\binom{k}{m}^s`$ and using $`\frac{\binom{r-2}{s-1}}{\binom{r}{s}} = \frac{s(r-s)}{r(r-1)}`$, $`\frac{\binom{r-2}{s-2}}{\binom{r}{s}} = \frac{s(s-1)}{r(r-1)}`$, $`\frac{\binom{k-1}{m-1}}{\binom{k}{m}} = \frac{m}{k}`$, and $`\frac{\binom{k-1}{m}}{\binom{k}{m}} = 1 - \frac{m}{k}`$ gives

```math
\frac{\|q_{i,j} - q_{i',j'}\|_1}{\lvert \Omega\rvert}
= \frac{2s(r - s)m}{r(r - 1)k} + \frac{2s(s - 1)m}{r(r - 1)k}\left(1 - \frac{m}{k}\right)
= \frac{2sm}{r(r - 1)k}\left(r - 1 - \frac{(s - 1)m}{k}\right)
= \frac{2sm}{rk}\left(1 - \frac{(s - 1)m}{(r - 1)k}\right) > 0.
```

Hence all $`kr`$ points are pairwise distinct and

```math
D'(Q_1, \dots, Q_r) = \lvert \Omega\rvert \frac{2sm}{rk}\left(1 - \frac{(s - 1)m}{(r - 1)k}\right).
```

Now let $`\{P_1, \dots, P_k\}`$ be any transversal partition, $`P_a = \{q_{\pi_j(a), j} : j \in [r]\}`$, let $`p_a = \sum_{j=1}^r \lambda_{a,j} q_{\pi_j(a), j} \in \mathop{\mathrm{conv}} P_a`$ ($`\lambda_{a,j} \ge 0`$, $`\sum_{j=1}^r \lambda_{a,j} = 1`$), and let $`o \in \ell_1`$. For any fixed coordinate $`\omega = (T, (A_t)_{t \in T}) \in \Omega`$, let

```math
I_\omega := \bigl\{a \in [k] : \exists\, j \in T \text{ such that } \pi_j(a) \in A_j\bigr\}.
```

If $`a \notin I_\omega`$, then $`(p_a)_\omega = 0`$; for all $`a \in [k]`$, $`(p_a)_\omega \ge 0`$. Because each $`\pi_j`$ is a bijection,

```math
\lvert I_\omega\rvert \le \sum_{j \in T} \lvert A_j\rvert = sm \le \lfloor k/2 \rfloor.
```

Applying Lemma 3.1 to each coordinate $`\omega \in \Omega`$ and summing over $`\Omega`$ yields

```math
\sum_{a=1}^k \|p_a - o\|_1 \ge \sum_{\omega \in \Omega} \sum_{a=1}^k \lvert (p_a)_\omega - o_\omega\rvert \ge \sum_{\omega \in \Omega} \sum_{a=1}^k (p_a)_\omega = \sum_{a=1}^k \|p_a\|_1.
```

Because every $`q_{i,j}`$ is entrywise nonnegative and has norm $`\lvert \Omega\rvert \frac{sm}{rk}`$,

```math
\sum_{a=1}^k \|p_a\|_1 = \sum_{a=1}^k \sum_{j=1}^r \lambda_{a,j} \|q_{\pi_j(a), j}\|_1 = k \cdot \lvert \Omega\rvert \frac{sm}{rk}.
```

Therefore $`\max_{a \in [k]} \|p_a - o\|_1 \ge \lvert \Omega\rvert \frac{sm}{rk}`$. Dividing by $`D'(Q_1, \dots, Q_r)`$ yields

```math
R_c'(\ell_1, k, r) \ge \frac{1}{2\left(1 - \dfrac{(s - 1)m}{(r - 1)k}\right)} > \frac{1}{2}. \qquad \square
```

**Remark 4.2 (Equality for $`L_1([0,1])`$).** For every valid $`(k, r)`$,

```math
R_c\bigl(L_1([0,1]), k, r\bigr) = R_c(\ell_1, k, r) \qquad \text{and} \qquad R_c'\bigl(L_1([0,1]), k, r\bigr) = R_c'(\ell_1, k, r).
```

Indeed, partition $`[0,1)`$ into countably many disjoint intervals $`I_n := [1 - 2^{1-n}, 1 - 2^{-n})`$ of length $`2^{-n}`$ ($`n \ge 1`$). The linear map $`T : \ell_1 \to L_1([0,1])`$ sending $`e_n \mapsto 2^n \mathbf{1}_{I_n}`$ is an isometric embedding, and conditional expectation onto the $`\sigma`$-algebra generated by $`\{I_n\}_{n \ge 1}`$, namely $`P(f) := \sum_{n=1}^\infty \bigl(\int_{I_n} f\bigr) 2^n \mathbf{1}_{I_n}`$, is a norm-$`1`$ projection from $`L_1([0,1])`$ onto $`T(\ell_1)`$. Proposition 5.4 below therefore gives $`R_c(\ell_1, k, r) \le R_c(L_1([0,1]), k, r)`$ and $`R_c'(\ell_1, k, r) \le R_c'(L_1([0,1]), k, r)`$. Conversely, any pairwise disjoint finite sets $`Q_1, \dots, Q_r \subset L_1([0,1])`$ can be approximated within any $`\varepsilon > 0`$ (chosen smaller than one third of the minimum pairwise distance among the $`kr`$ points) by step functions on a common finite measurable partition of $`[0,1]`$; the span of that partition is isometric to $`\ell_1^N`$, which embeds $`1`$-complementedly into $`\ell_1`$ by truncation, so transferring a transversal partition and center from $`\ell_1`$ back to $`Q_1, \dots, Q_r`$ increases the normalized radius by $`O(\varepsilon)`$. Letting $`\varepsilon \to 0`$ gives the reverse inequalities.

---

## 5. Maximizing Banach spaces for $`R_c`$ and $`R_c'`$ (Open Problem 29 and its Section 5.3 companion)

By Corollary 2.2, every nonzero real Banach space $`X`$ satisfies $`R_c(X, k, r) \le \frac{k-1}{k}`$ ($`k \ge 2, r \ge 1`$) and $`R_c'(X, k, r) \le \frac{k-1}{k}`$ ($`k \ge 2, r \ge 2`$). We construct explicit finite-dimensional spaces attaining this universal maximum for each fixed $`(k, r)`$, and a single separable Banach space attaining it simultaneously for every valid parameter pair in both problems.

### 5.1 Maximizers for $`R_c`$

For each integer $`n \ge 2`$, define the $`(n - 1)`$-dimensional real Banach space

```math
H_n := \left(\left\{x \in \mathbb{R}^n : \sum_{t=1}^n x_t = 0\right\},\; \|\cdot\|_\infty\right).
```

**Lemma 5.1 (Block simplex obstruction in $`H_{sk}`$).** *Let $`k \ge 2`$ and $`s \ge 1`$ be integers, and partition $`[sk] = B_1 \sqcup \dots \sqcup B_k`$ into $`k`$ blocks of size $`s`$. Define $`w_1, \dots, w_k \in H_{sk}`$ by*

```math
(w_i)_t := \begin{cases} -\dfrac{k - 1}{k} & \text{if } t \in B_i, \\[8pt] \dfrac{1}{k} & \text{if } t \notin B_i. \end{cases}
```

*Then $`\|w_i - w_{i'}\|_\infty = 1`$ for all $`i \ne i'`$, and for all $`\lambda_1, \dots, \lambda_k \ge 0`$, every permutation $`\pi \in S_k`$, and every $`y \in H_{sk}`$,*

```math
\sum_{a=1}^k \|\lambda_a w_{\pi(a)} - y\|_\infty \ge \frac{k - 1}{k} \sum_{a=1}^k \lambda_a.
```

*Proof.* For each $`i \in [k]`$, $`\sum_{t=1}^{sk} (w_i)_t = s\bigl(-\frac{k-1}{k}\bigr) + (k-1)s\bigl(\frac{1}{k}\bigr) = 0`$, so $`w_i \in H_{sk}`$. For $`i \ne i'`$, $`(w_i - w_{i'})_t`$ equals $`-1`$ on $`B_i`$, $`+1`$ on $`B_{i'}`$, and $`0`$ elsewhere, so $`\|w_i - w_{i'}\|_\infty = 1`$. For each $`a \in [k]`$ and $`y \in H_{sk}`$,

```math
\|\lambda_a w_{\pi(a)} - y\|_\infty \ge \max_{t \in B_{\pi(a)}} \bigl(y_t - \lambda_a (w_{\pi(a)})_t\bigr) = \frac{k - 1}{k}\lambda_a + \max_{t \in B_{\pi(a)}} y_t \ge \frac{k - 1}{k}\lambda_a + \frac{1}{s}\sum_{t \in B_{\pi(a)}} y_t.
```

Summing over $`a = 1, \dots, k`$ and using that $`\pi`$ is a bijection and $`y \in H_{sk}`$ gives

```math
\sum_{a=1}^k \|\lambda_a w_{\pi(a)} - y\|_\infty \ge \frac{k - 1}{k}\sum_{a=1}^k \lambda_a + \frac{1}{s}\sum_{t=1}^{sk} y_t = \frac{k - 1}{k}\sum_{a=1}^k \lambda_a. \qquad \square
```

**Theorem 5.2 (Finite-dimensional and universal separable maximizers for $`R_c`$).**

1. *For each $`k \ge 2`$ and $`r \ge 1`$, the $`r(k - 1)`$-dimensional space $`X_{k,r} := \bigl(\bigoplus_{j=1}^r H_k\bigr)_{\ell_1}`$ satisfies $`R_c(X_{k,r}, k, r) = \frac{k - 1}{k}`$.*
2. *The separable Banach space $`X_1 := \bigl(\bigoplus_{n=2}^\infty H_n\bigr)_{\ell_1}`$ satisfies $`R_c(X_1, k, r) = \frac{k - 1}{k}`$ for all $`k \ge 2`$ and all $`r \ge 1`$ simultaneously.*

*Proof.* By Corollary 2.2 it suffices to prove the lower bound $`\frac{k-1}{k}`$ in both cases. For (1), place the $`k`$-point set $`Q_j := \{w_1^{(j)}, \dots, w_k^{(j)}\}`$ from Lemma 5.1 (with $`s = 1`$) into the $`j`$-th summand $`H_k`$ of $`X_{k,r}`$. For (2), place the $`k`$-point set $`Q_j := \{w_1^{(j)}, \dots, w_k^{(j)}\}`$ from Lemma 5.1 (with $`s = j`$) into the distinct summand $`H_{jk}`$ of $`X_1`$ for each $`j \in [r]`$.

In both constructions, the $`r`$ sets $`Q_1, \dots, Q_r`$ lie in distinct summands of an $`\ell_1`$-direct sum and every vector is nonzero ($`\|w_i^{(j)}\|_\infty = \frac{k-1}{k} > 0`$), while within each $`Q_j`$ all pairwise distances equal $`1`$. Hence $`Q_1, \dots, Q_r`$ are pairwise disjoint $`k`$-point sets with $`D(Q_1, \dots, Q_r) = 1`$.

Take any transversal partition $`P_a = \{w_{\pi_j(a)}^{(j)} : j \in [r]\}`$, any $`p_a = \sum_{j=1}^r \lambda_{a,j} w_{\pi_j(a)}^{(j)} \in \mathop{\mathrm{conv}} P_a`$ ($`\lambda_{a,j} \ge 0`$, $`\sum_{j=1}^r \lambda_{a,j} = 1`$), and any center $`o`$ in the ambient space ($`X_{k,r}`$ or $`X_1`$). Let $`o^{(j)}`$ be the component of $`o`$ in the summand carrying $`Q_j`$. Dropping any remaining summands and applying Lemma 5.1 to each $`j \in [r]`$ gives

```math
\sum_{a=1}^k \|p_a - o\| \ge \sum_{j=1}^r \sum_{a=1}^k \|\lambda_{a,j} w_{\pi_j(a)}^{(j)} - o^{(j)}\|_\infty \ge \sum_{j=1}^r \frac{k - 1}{k}\sum_{a=1}^k \lambda_{a,j} = \frac{k - 1}{k} \cdot k = k - 1.
```

Hence $`\max_{a \in [k]} \|p_a - o\| \ge \frac{k - 1}{k}`$. $`\square`$

### 5.2 Maximizers for $`R_c'`$

For each pair of integers $`k \ge 2`$ and $`r \ge 2`$, define the $`(kr - 1)`$-dimensional vector space

```math
V_{k,r} := \left\{x = (x_{i,j})_{(i,j) \in [k] \times [r]} \in \mathbb{R}^{k \times r} : \sum_{i=1}^k \sum_{j=1}^r x_{i,j} = 0\right\}.
```

Let $`e_{i,j} \in \mathbb{R}^{k \times r}`$ be the standard basis vectors, let $`\mathbf{1} := \sum_{i,j} e_{i,j}`$, and define the finite symmetric set of generators in $`V_{k,r}`$

```math
S_{k,r} := \bigl\{\pm(e_{i,j} - e_{i',j'}) : i, i' \in [k],\; 1 \le j \lt j' \le r\bigr\},
\qquad
B_{k,r} := \mathop{\mathrm{conv}}(S_{k,r}).
```

**Theorem 5.3 (Finite-dimensional maximizers for $`R_c'`$).** *For every $`k \ge 2`$ and $`r \ge 2`$, the Minkowski functional $`\|\cdot\|_{V_{k,r}}`$ of $`B_{k,r}`$ is a norm on $`V_{k,r}`$ with unit ball $`B_{k,r}`$, and*

```math
R_c'(V_{k,r}, k, r) = \frac{k - 1}{k}.
```

*Proof.* **Well-definedness of the norm.** Because $`B_{k,r}`$ is the convex hull of a finite symmetric subset of $`V_{k,r}`$, it is compact, convex, and centrally symmetric. To see that $`B_{k,r}`$ spans $`V_{k,r}`$ (and hence is absorbing in $`V_{k,r}`$), note that every $`x \in V_{k,r}`$ can be written as $`x = \sum_{(i,j) \ne (1,1)} x_{i,j} (e_{i,j} - e_{1,1})`$. For $`j \ne 1`$, $`e_{i,j} - e_{1,1} \in S_{k,r} \subset B_{k,r}`$; for $`j = 1`$ and $`i \ne 1`$, because $`r \ge 2`$ we have $`e_{i,1} - e_{1,1} = (e_{i,1} - e_{1,2}) + (e_{1,2} - e_{1,1}) \in 2 B_{k,r}`$. Therefore $`B_{k,r}`$ is a compact convex centrally symmetric absorbing body in $`V_{k,r}`$, so its Minkowski functional $`\|\cdot\|_{V_{k,r}}`$ is a norm with closed unit ball $`B_{k,r}`$.

Moreover, for any linear functional $`\phi : \mathbb{R}^{k \times r} \to \mathbb{R}`$, its dual norm on $`V_{k,r}`$ is the supremum of $`\phi`$ over the extreme generators $`S_{k,r}`$:

```math
\|\phi\|_{V_{k,r}^*} = \sup_{x \in B_{k,r}} \phi(x) = \max_{g \in S_{k,r}} \phi(g) = \max_{\substack{i, i' \in [k] \\ 1 \le j \lt j' \le r}} \lvert \phi(e_{i,j}) - \phi(e_{i',j'})\rvert.
```

**Lower bound.** Define $`q_{i,j} := e_{i,j} - \frac{1}{kr}\mathbf{1} \in V_{k,r}`$ and $`Q_j := \{q_{1,j}, \dots, q_{k,j}\}`$ for $`j \in [r]`$. Clearly all $`kr`$ points are pairwise distinct. For any $`j \ne j'`$ and any $`i, i' \in [k]`$,

```math
q_{i,j} - q_{i',j'} = e_{i,j} - e_{i',j'} \in S_{k,r} \subset B_{k,r},
```

so $`\|q_{i,j} - q_{i',j'}\|_{V_{k,r}} \le 1`$, whence $`D'(Q_1, \dots, Q_r) \le 1`$ (in fact equality holds, as witnessed by $`\psi(x) := \sum_{i=1}^k x_{i,1}`$, which satisfies $`\|\psi\|_{V_{k,r}^*} = 1`$ and $`\psi(q_{1,1} - q_{1,2}) = 1`$).

Now let $`\{P_1, \dots, P_k\}`$ be any transversal partition, $`P_a = \{q_{\pi_j(a), j} : j \in [r]\}`$, let $`p_a \in \mathop{\mathrm{conv}} P_a`$ for each $`a \in [k]`$, and let $`o \in V_{k,r}`$. For each $`a \in [k]`$, define the linear functional $`\phi_a : \mathbb{R}^{k \times r} \to \mathbb{R}`$ by

```math
\phi_a(x) := \sum_{j=1}^r x_{\pi_j(a), j}.
```

For every $`(i, j) \in [k] \times [r]`$, $`\phi_a(e_{i,j}) = \mathbf{1}_{i = \pi_j(a)} \in \{0, 1\}`$. Hence $`\lvert \phi_a(e_{i,j}) - \phi_a(e_{i',j'})\rvert \le 1`$ for all $`i, i', j, j'`$, giving $`\|\phi_a\|_{V_{k,r}^*} \le 1`$. Furthermore, for every $`j \in [r]`$,

```math
\phi_a(q_{\pi_j(a), j}) = \phi_a(e_{\pi_j(a), j}) - \frac{1}{kr}\phi_a(\mathbf{1}) = 1 - \frac{r}{kr} = \frac{k - 1}{k}.
```

Because $`p_a`$ is a convex combination of $`\{q_{\pi_j(a), j} : j \in [r]\}`$, we have $`\phi_a(p_a) = \frac{k - 1}{k}`$. Therefore

```math
\|p_a - o\|_{V_{k,r}} \ge \phi_a(p_a - o) = \frac{k - 1}{k} - \phi_a(o).
```

Summing over $`a = 1, \dots, k`$ and using that each $`\pi_j`$ is a permutation of $`[k]`$ and $`o \in V_{k,r}`$ gives

```math
\sum_{a=1}^k \phi_a(o) = \sum_{j=1}^r \sum_{a=1}^k o_{\pi_j(a), j} = \sum_{j=1}^r \sum_{i=1}^k o_{i,j} = 0,
```

and therefore

```math
\sum_{a=1}^k \|p_a - o\|_{V_{k,r}} \ge k \cdot \frac{k - 1}{k} = k - 1.
```

Thus $`\max_{a \in [k]} \|p_a - o\|_{V_{k,r}} \ge \frac{k - 1}{k}`$. Combined with $`D'(Q_1, \dots, Q_r) = 1`$ and Corollary 2.2, this proves $`R_c'(V_{k,r}, k, r) = \frac{k - 1}{k}`$. $`\square`$

### 5.3 Simultaneous universal maximizers and projection permanence

**Proposition 5.4 (Projection permanence).** *Let $`Y`$ and $`X`$ be nonzero real Banach spaces. Suppose there exist a linear map $`T : Y \to X`$ and a bounded linear projection $`P : X \to T(Y)`$ ($`P \circ T = T`$) satisfying $`\|y\|_Y \le \|Ty\|_X \le C \|y\|_Y`$ for all $`y \in Y`$ and $`\|P\| \le \lambda`$. Then*

```math
R_c(Y, k, r) \le \lambda C\, R_c(X, k, r) \quad (\forall\, k \ge 2,\, r \ge 1),
\qquad
R_c'(Y, k, r) \le \lambda C\, R_c'(X, k, r) \quad (\forall\, k \ge 2,\, r \ge 2).
```

*Proof.* Let $`Q_1, \dots, Q_r \subset Y`$ be pairwise disjoint $`k`$-point sets. Because $`T`$ is injective, $`\tilde{Q}_j := T(Q_j) \subset X`$ are pairwise disjoint $`k`$-point sets with $`D(\tilde{Q}_1, \dots, \tilde{Q}_r) \le C\, D(Q_1, \dots, Q_r)`$ (and $`D'(\tilde{Q}_1, \dots, \tilde{Q}_r) \le C\, D'(Q_1, \dots, Q_r)`$ when $`r \ge 2`$). For any $`\delta > 0`$, choose a transversal partition $`\{T(P_1), \dots, T(P_k)\}`$, points $`T(p_a) \in \mathop{\mathrm{conv}} T(P_a)`$ (with $`p_a \in \mathop{\mathrm{conv}} P_a`$), and $`o \in X`$ such that $`\|T(p_a) - o\|_X \le (R_c(X, k, r) + \delta)\, D(\tilde{Q}_1, \dots, \tilde{Q}_r)`$ for all $`a \in [k]`$. Set $`y_0 := T^{-1}(P(o)) \in Y`$. Since $`T(p_a - y_0) = P(T(p_a) - o)`$,

```math
\|p_a - y_0\|_Y \le \|T(p_a - y_0)\|_X = \|P(T(p_a) - o)\|_X \le \lambda \|T(p_a) - o\|_X \le \lambda C \bigl(R_c(X, k, r) + \delta\bigr) D(Q_1, \dots, Q_r).
```

Letting $`\delta \to 0`$ gives the first inequality. Replacing $`D`$ by $`D'`$ gives the second. $`\square`$

A remarkably simple classical space — the codimension-$`1`$ zero-sum hyperplane of $`\ell_1`$ (suggested during independent review of an earlier draft) — already attains the universal ceiling $`\frac{k - 1}{k}`$ for all valid parameters in both problems simultaneously, as does its $`L_1([0,1])`$ counterpart.

**Theorem 5.5 (Classical hyperplane maximizers $`\ell_1^0`$ and $`L_1^0([0,1])`$).** *Define the closed codimension-$`1`$ hyperplanes*

```math
\ell_1^{n,0} := \left\{x \in \ell_1^n : \sum_{t=1}^n x_t = 0\right\} \quad (n \ge 2),
\qquad
\ell_1^0 := \left\{x \in \ell_1 : \sum_{t=1}^\infty x_t = 0\right\},
\qquad
L_1^0([0,1]) := \left\{f \in L_1([0,1]) : \int_0^1 f(t)\,dt = 0\right\},
```

*each endowed with the ambient $`\ell_1`$ or $`L_1`$ norm. Then:*

1. *For every $`k \ge 2`$ and $`r \ge 1`$, $`R_c(\ell_1^{kr,0}, k, r) = \frac{k - 1}{k}`$; for every $`k \ge 2`$ and $`r \ge 2`$, $`R_c'(\ell_1^{kr,0}, k, r) = \frac{k - 1}{k}`$.*
2. *For $`X \in \{\ell_1^0, L_1^0([0,1])\}`$,*

```math
R_c(X, k, r) = \frac{k - 1}{k} \quad (\forall\, k \ge 2,\, r \ge 1),
\qquad
R_c'(X, k, r) = \frac{k - 1}{k} \quad (\forall\, k \ge 2,\, r \ge 2).
```

*Proof.* For any $`x \in \ell_1^0`$ (including $`\ell_1^{kr,0}`$ via zero padding), write $`x = x^+ - x^-`$ with $`x^+, x^- \ge 0`$. Since $`\sum_{t=1}^\infty x_t = 0`$, we have $`\sum_t x_t^+ = \sum_t x_t^- = \frac{1}{2}\|x\|_1`$. Consequently, for any subset $`S \subset \mathbb{N}`$, the indicator functional $`\phi_S(x) := \sum_{t \in S} x_t`$ satisfies

```math
\phi_S(x) \le \sum_{t \in S} x_t^+ \le \frac{1}{2}\|x\|_1
\qquad \text{and} \qquad
-\phi_S(x) \le \sum_{t \in S} x_t^- \le \frac{1}{2}\|x\|_1,
```

so $`\lvert \phi_S(x)\rvert \le \frac{1}{2}\|x\|_1`$ for all $`x \in \ell_1^0`$.

Fix integers $`k \ge 2`$ and $`r \ge 1`$. Index the first $`kr`$ coordinates by $`(i, j) \in [k] \times [r]`$ and define $`q_{i,j} := e_{i,j} - \frac{1}{kr}\sum_{i'=1}^k \sum_{j'=1}^r e_{i',j'} \in \ell_1^{kr,0} \subset \ell_1^0`$, with $`Q_j := \{q_{1,j}, \dots, q_{k,j}\}`$. Every pair of distinct points satisfies $`\|q_{i,j} - q_{i',j'}\|_1 = \|e_{i,j} - e_{i',j'}\|_1 = 2`$, so all $`kr`$ points are pairwise distinct and $`D(Q_1, \dots, Q_r) = 2`$ (and $`D'(Q_1, \dots, Q_r) = 2`$ when $`r \ge 2`$).

Take any transversal partition $`P_a = \{q_{\pi_j(a), j} : j \in [r]\}`$, any $`p_a \in \mathop{\mathrm{conv}} P_a`$, and any center $`o \in \ell_1^0`$ (or $`o \in \ell_1^{kr,0}`$). Partition $`\mathbb{N} = S_1 \sqcup \dots \sqcup S_k`$ by putting

```math
S_a := \bigl\{(\pi_j(a), j) : j \in [r]\bigr\} \quad (2 \le a \le k),
\qquad
S_1 := \bigl\{(\pi_j(1), j) : j \in [r]\bigr\} \cup \{t \in \mathbb{N} : t > kr\}
```

(omitting $`\{t > kr\}`$ when working inside $`\ell_1^{kr,0}`$). Because every $`q_{i,j}`$ is supported on the first $`kr`$ coordinates, for every $`a \in [k]`$ and every $`j \in [r]`$ we have $`\phi_{S_a}(q_{\pi_j(a), j}) = 1 - \frac{r}{kr} = \frac{k - 1}{k}`$, and hence $`\phi_{S_a}(p_a) = \frac{k - 1}{k}`$. Therefore

```math
\frac{1}{2}\|p_a - o\|_1 \ge \phi_{S_a}(p_a - o) = \frac{k - 1}{k} - \phi_{S_a}(o).
```

Summing over $`a = 1, \dots, k`$ and using absolute convergence of $`\sum_{t=1}^\infty o_t = 0`$ gives $`\sum_{a=1}^k \phi_{S_a}(o) = \sum_{t=1}^\infty o_t = 0`$, whence

```math
\frac{1}{2}\sum_{a=1}^k \|p_a - o\|_1 \ge k \cdot \frac{k - 1}{k} = k - 1 \implies \max_{a \in [k]} \|p_a - o\|_1 \ge 2\cdot\frac{k - 1}{k} = \frac{k - 1}{k} D,
```

with the right-hand side also equal to $`\frac{k - 1}{k} D'`$ whenever $`r \ge 2`$. Combined with Corollary 2.2, this proves (1) and the $`\ell_1^0`$ case of (2). Finally, the dyadic-interval map $`T : \ell_1 \to L_1([0,1])`$ and conditional expectation $`P : L_1([0,1]) \to T(\ell_1)`$ from Remark 4.2 preserve total mass ($`\int_0^1 T(x) = \sum_{n=1}^\infty x_n`$ and $`\int_0^1 P(f) = \int_0^1 f`$), so $`T`$ embeds $`\ell_1^0`$ isometrically and $`1`$-complementedly into $`L_1^0([0,1])`$. Proposition 5.4 and Corollary 2.2 yield $`R_c(L_1^0([0,1]), k, r) = \frac{k - 1}{k}`$ for all $`k \ge 2, r \ge 1`$ and $`R_c'(L_1^0([0,1]), k, r) = \frac{k - 1}{k}`$ for all $`k \ge 2, r \ge 2`$. $`\square`$

**Theorem 5.6 (Non-uniqueness and general permanence of universal maximizers).** *Define the separable Banach space*

```math
\mathcal{U} := \left(\bigoplus_{n=2}^\infty H_n \;\oplus\; \bigoplus_{\substack{k \ge 2 \\ r \ge 2}} V_{k,r}\right)_{\ell_1}.
```

*Then $`\mathcal{U}`$ also attains $`R_c(\mathcal{U}, k, r) = \frac{k - 1}{k}`$ ($`\forall\, k \ge 2, r \ge 1`$) and $`R_c'(\mathcal{U}, k, r) = \frac{k - 1}{k}`$ ($`\forall\, k \ge 2, r \ge 2`$). More generally, fix $`k\ge 2`$ and $`r\ge 1`$, with $`r\ge 2`$ for the inter-color assertion. Any Banach space $`X`$ containing $`(1+\varepsilon)`$-isomorphic, $`(1+\varepsilon)`$-complemented copies of $`\ell_1^{kr,0}`$ or $`X_{k,r}`$ (respectively $`\ell_1^{kr,0}`$ or $`V_{k,r}`$) for every $`\varepsilon > 0`$ — for instance $`(Z \oplus \ell_1^0)_{\ell_1}`$ or $`(Z \oplus \mathcal{U})_{\ell_1}`$ for an arbitrary Banach space $`Z`$ — satisfies $`R_c(X, k, r) = \frac{k - 1}{k}`$ (respectively $`R_c'(X, k, r) = \frac{k - 1}{k}`$).*

*Proof.* As a countable $`\ell_1`$-direct sum of finite-dimensional normed spaces, $`\mathcal{U}`$ is separable. The coordinate projections $`\mathcal{U} \to X_1`$ and $`\mathcal{U} \to V_{k,r}`$ have norm $`1`$, so Proposition 5.4, Theorems 5.2–5.3, and Corollary 2.2 give both equalities for $`\mathcal{U}`$. (Moreover, $`H_k`$ embeds isometrically and $`1`$-complementedly into $`H_{jk}`$ by cloning each coordinate $`j`$ times and projecting by block averages, so $`\mathcal{U}`$ directly contains a $`1`$-complemented isometric copy of $`X_{k,r}`$.) The general permanence statement follows from Proposition 5.4 by letting $`\varepsilon \to 0`$. $`\square`$

**Maximizing spaces.** The ceiling $`\frac{k-1}{k}`$ holds for every nonzero real Banach space, for $`R_c`$ when $`r\ge 1`$ and for $`R_c'`$ when $`r\ge 2`$. The hyperplanes $`\ell_1^0`$ and $`L_1^0([0,1])`$, the space $`\mathcal{U}`$, and $`(Z \oplus \ell_1^0)_{\ell_1}`$ for any Banach space $`Z`$ attain it simultaneously for every admissible pair. For $`R_c`$, Theorem 5.2 also gives the single space $`X_1`$ for all pairs.

For fixed $`k\ge 2`$ and $`r\ge 1`$, the space $`X_{k,r}`$ has dimension $`r(k-1)`$ and attains the ceiling for $`R_c`$. The space $`\ell_1^{kr,0}`$ of dimension $`kr-1`$ attains it for $`R_c`$ and, when $`r\ge 2`$, for $`R_c'`$ as well. For $`r\ge 2`$, the space $`V_{k,r}`$ of dimension $`kr-1`$ attains it for $`R_c'`$. These finite-dimensional examples depend on the chosen pair. For odd $`k\ge 3`$, $`R_c(\ell_1,k,r)\le (k-2)/(k-1)`$ while $`R_c(\ell_1^0,k,r)=(k-1)/k`$. By Proposition 5.4 this rules out a norm-one projection of $`\ell_1`$ onto $`\ell_1^0`$.

| Banach space $`X`$ | $`R_c(X, k, r)`$ ($`k \ge 2, r \ge 1`$) | $`R_c'(X, k, r)`$ ($`k \ge 2, r \ge 2`$) | Attains global max $`\frac{k-1}{k}`$? |
| :--- | :--- | :--- | :--- |
| $`\ell_\infty, c_0, C([0,1])`$ | $`\frac{1}{2}`$ | $`\frac{1}{2}`$ | Only for $`k = 2`$ |
| $`\ell_1, L_1([0,1])`$ | $`\frac{k-1}{k}`$ (even $`k`$); $`\frac{k-2}{k-1}`$ ($`r=1`$, odd $`k`$); $`\to \frac{k-1}{k+1}`$ ($`r \to \infty`$, odd $`k`$) | $`\frac{1}{2}`$ ($`k \in \{2,3\}`$); $`\gt \frac{1}{2}`$ ($`k \ge 4`$) | For $`R_c`$: all even $`k`$, never odd $`k \ge 3`$ |
| Spaces of Rademacher type $`p \in (1, 2]`$ (e.g. $`\ell_q, L_q`$ for $`1 \lt q \lt \infty`$, with $`p = \min(q, 2)`$) | $`O_X(r^{-(p-1)/p}) \to 0`$ as $`r \to \infty`$ (Ivanov 2021) | $`O_X(r^{-(p-1)/p}) \to 0`$ as $`r \to \infty`$ | Never for large $`r`$ |
| $`\ell_1^{kr,0}`$ (dim $`kr-1`$) | $`\frac{k-1}{k}`$ | $`\frac{k-1}{k}`$ | Fixed $`(k,r)`$ for $`R_c`$ and, if $`r\ge 2`$, for $`R_c'`$ |
| $`X_{k,r}`$ (dim $`r(k-1)`$) | $`\frac{k-1}{k}`$ | $`\le \frac{k-1}{k}`$ | Fixed $`(k,r)`$ for $`R_c`$ |
| $`X_1`$ | $`\frac{k-1}{k}`$ | $`\le \frac{k-1}{k}`$ | All $`(k,r)`$ for $`R_c`$ |
| $`V_{k,r}`$ (dim $`kr-1`$, $`r\ge 2`$) | $`\le \frac{k-1}{k}`$ | $`\frac{k-1}{k}`$ | Fixed $`(k, r)`$ with $`r\ge 2`$ for $`R_c'`$ |
| $`\ell_1^0`$, $`L_1^0([0,1])`$, $`\mathcal{U}`$, $`(Z \oplus \ell_1^0)_{\ell_1}`$ | $`\frac{k-1}{k}`$ | $`\frac{k-1}{k}`$ | All valid $`(k, r)`$ for both $`R_c`$ and $`R_c'`$ |
