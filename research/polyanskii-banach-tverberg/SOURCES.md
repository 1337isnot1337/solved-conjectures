# Sources and prior-art check for Polyanskii’s Banach-space no-dimensional Tverberg problems

OpenAI Codex and Cinna Davis

## Primary source and exact statements

Alexander Polyanskii, *No-dimensional Tverberg-type problems*, [`arXiv:2506.13451v1`](https://arxiv.org/abs/2506.13451) (June 2025; [PDF](https://arxiv.org/pdf/2506.13451.pdf)), Section 5, pp. 10–13.

- **Open Problem 20** (p. 10) defines $`R_c(X, k, r)`$ for a Banach space $`X`$ and integers $`k \ge 2`$, $`r \ge 1`$, normalized by $`\max_{j \in [r]} \mathop{\mathrm{diam}}_X Q_j`$.
- **Open Problem 27** (p. 11) asks: *"Is it true that $`R_c(\ell_1, k, r) = R_c(\ell_\infty, k, r) = \frac{1}{2}`$?"*
- **Lemma 28** (pp. 11–12) proves $`R_c(X, k, r) \le \frac{k - 1}{k}`$ for every Banach space $`X`$ and all $`k \ge 2`$, $`r \ge 1`$.
- **Open Problem 29** (p. 12) asks: *"Which Banach space $`X`$ has the largest value of $`R_c(X, k, r)`$?"*
- **Problem 31** and **Section 5.3** (pp. 12–13) define $`R_c'(X, k, r)`$ for $`k \ge 2`$, $`r \ge 2`$, normalized by $`\mathop{\mathrm{diam}}_X(Q_1, \dots, Q_r) := \max\{\|x - y\|_X : x \in Q_i,\, y \in Q_j,\, i \ne j\}`$, and state: *"It is interesting to study Open Problems 23, 27, and 29, with $`R_c(X, k, r)`$ replaced by $`R_c'(X, k, r)`$."*

Our proof resolves Open Problems 27 and 29 together with their Section 5.3 $`R_c'`$ companions in full generality, and establishes the sharpness of the factor $`2`$ in Polyanskii's Lemma 22 (p. 10). Open Problem 23 (whether $`R_c(\ell_2, k, r) \le R_c(X, k, r)`$ for every infinite-dimensional Banach space $`X`$) is not part of this package; note in passing that Theorem 2.3 and $`R_c(\ell_2, k, 1) = \sqrt{(k-1)/(2k)}`$ already show Open Problem 23 fails at $`r = 1`$ for every $`k \ge 3`$, while the multi-color case $`r \ge 2`$ is a separate question.

## Prior and related literature

- **No-dimensional Tverberg theorems in Banach spaces:**
  - G. Ivanov, *No-dimension Tverberg’s theorem and its corollaries in Banach spaces of type $`p`$*, Bull. Lond. Math. Soc. 53 (2021), 841–854 ([`arXiv:2006.15393`](https://arxiv.org/abs/2006.15393)): proved $`R_c(X, k, r) \le C(X) r^{-(p-1)/p}`$ for Banach spaces of Rademacher type $`p > 1`$, and gave the coordinate basis example showing $`R_c(\ell_1, k, r) \ge \frac{1}{2}`$ (Polyanskii's Example 25).
  - P. Barabanshchikova, G. Ivanov, and A. Polyanskii, *Tight colorful no-dimensional Tverberg theorem*, Combinatorica 46(3) (2026) ([`arXiv:2408.05814v3`](https://arxiv.org/abs/2408.05814)): proved $`R_c'(\ell_2, k, r) = \frac{1}{\sqrt{2r}}`$ and $`R_c'(\ell_\infty, k, r) = \frac{1}{2}`$ (Theorem 6.4) via a matching/Helly argument. Our Lemma 2.1 and Theorem 2.3 give a unified three-line proof of both $`R_c(\ell_\infty, k, r) = \frac{1}{2}`$ and $`R_c'(\ell_\infty, k, r) = \frac{1}{2}`$ (and extend both to $`c_0`$ and $`C([0,1])`$).
  - G. Ivanov and V. Kadets, *Optimality of no-dimensional bounds in Banach spaces*, [`arXiv:2607.04093v1`](https://arxiv.org/abs/2607.04093) (July 2026): proved via the Maurey–Pisier theorem that every Banach space of trivial Rademacher type satisfies $`R_c(X, k, r) \ge \frac{1}{2}`$ (Corollary 5.1) and $`R_c'(X, k, r) \ge \frac{1}{2}`$ (Remark 5.2), resolving Conjecture 6.3 of Barabanshchikova–Ivanov–Polyanskii. Their lower-bound mechanism uses pairwise distances between convex hulls (which transfer under isometric embeddings such as $`\ell_1 \hookrightarrow \ell_\infty`$), so it cannot exceed $`\frac{1}{2}`$ and leaves Open Problems 27 and 29 and their $`R_c'`$ companions open.
- **Classical Jung constants ($`r = 1`$):**
  - F. Bohnenblust, *Convex regions and projections in Minkowski spaces*, Ann. of Math. 39 (1938), 301–308: proved $`J_k(X) \le \frac{k-1}{k}`$ for every Banach space $`X`$.
  - K. Leichtweiss, *Zwei Extremalprobleme der Minkowski-Geometrie*, Math. Z. 62 (1955), 37–49: studied equality cases of $`J_k(X) = \frac{k-1}{k}`$ for finite-dimensional spaces ($`r = 1`$), which correspond to our hyperplane spaces $`H_k`$.
  - D. Amir, *On Jung’s constant and related constants in normed linear spaces*, Pacific J. Math. 118 (1985), 1–15; V. L. Dol’nikov, *Jung constant in $`\ell_1^n`$*, Math. Notes 42 (1987), 787–791; S. A. Pichugov, *Jung’s constant of the space $`L_p`$*, Math. Notes 43 (1988) / 47 (1990); A. R. Alimov and I. G. Tsar’kov, *Chebyshev centres, Jung constants, and their applications*, Russian Math. Surveys 74 (2019), 775–849; Xiao Li, *Upper bounds for Jung constants of $`\ell_1^d`$*, [`arXiv:2610.14055v1`](https://arxiv.org/abs/2610.14055) (October 2026): classical Banach-space geometry establishes $`J(\ell_\infty) = \frac{1}{2}`$, $`J(\ell_1) = J(L_1) = 1`$, and upper bounds for finite-dimensional $`J(\ell_1^d)`$. Note that $`J(\ell_1) = 1`$ already rules out $`R_c(\ell_1, k, 1) = \frac{1}{2}`$ for large $`k`$ at $`r = 1`$; our Theorem 3.4 gives the exact finite-$`k`$ value $`J_k(\ell_1) = \frac{2\lfloor k/2\rfloor - 1}{2\lfloor k/2\rfloor}`$ for every $`k \ge 2`$, while Theorems 3.2, 3.5, 4.1, and 5.2–5.5 resolve the multi-color ($`r \ge 2`$), inter-color ($`R_c'`$), and universal maximizing Banach-space problems.

## Prior-art search ledger

Checked on 27 December 2026 UTC for `2506.13451`, `2408.05814`, `no-dimensional Tverberg`, `R_c(\ell_1`, `R_c(\ell_\infty`, `Polyanskii`, `Banach Tverberg`, and `Jung constant` across:

- `1337isnot1337/solved-conjectures` (`origin/main`, `origin/research`, all open/closed issues and PRs): no matching issue, PR, or result.
- arXiv (`2506.13451v1`, `2408.05814v3`, `2607.04093v1`, `2610.14055v1`, and arXiv search for Polyanskii / Tverberg / Banach): full PDFs read and compared above.
- DataCite metadata search, GitHub repository search, `conjectures.io/results`, `prove2me/formalpedia`, `openai/math` (`CONTENTS.md`), `TheJustinSunPrize/awards`, `DannyExperiments/Resolved-Open-Problems`, `10m-u/open-problems-catalog`, `mathdiscoveries.org`, `aixiv.online`, and general web search: no prior resolution of Open Problems 27 or 29 or their Section 5.3 $`R_c'`$ companions located.
- **Limits:** OpenAlex and Semantic Scholar APIs returned rate-limit errors (HTTP 429 / budget limit) on 27 December 2026, so their citation indices were not queried directly. This search cannot rule out unindexed or unpublished work.
