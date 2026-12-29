# Disproof of Conjecture `conj:speed` (Exact $`\sqrt{n}`$-Speed Large Deviation Rate for the Hayashi–Yoshida Estimator under Poisson Sampling)

## 1. Primary Source and Exact Conjecture Statement

We consider **Conjecture 5.4 (`conj:speed`)** from:

> Hacene Djellout and Sen Yang, *Moderate Deviations and the One-Gap Phenomenon for the Hayashi-Yoshida Estimator under Poisson Sampling*, [arXiv:2612.07201v1](https://arxiv.org/pdf/2612.07201v1#page=10) (December 2026). The same statement is [Conjecture 5.5 in v2](https://arxiv.org/pdf/2612.07201v2#page=23).

### Model and Notation (Sections 3 and 5 of arXiv:2612.07201)

Let $`(X_1, X_2)`$ be a two-dimensional centered Gaussian diffusion on $`[0, 1]`$ with constant coefficients $`\sigma_1, \sigma_2 > 0`$ and correlation $`\rho \in (-1, 1)`$ (Assumptions 3.1–3.2):

```math
\mathrm{d}X_{k,t} = \sigma_k\,\mathrm{d}B_{k,t} \quad (k = 1, 2), \qquad \mathrm{d}\langle B_1, B_2\rangle_t = \rho\,\mathrm{d}t, \qquad X_{1,0} = X_{2,0} = 0,
```

with integrated covariation $`\theta_0 = \langle X_1, X_2\rangle_1 = \sigma_1\sigma_2\rho`$.

Independently of $`(X_1, X_2)`$, let $`\Pi_1^{\circ}, \Pi_2^{\circ}`$ be two independent homogeneous Poisson point processes on $`[0, 1]`$ of intensities $`n\lambda_1`$ and $`n\lambda_2`$ ($`\lambda_1, \lambda_2 > 0`$). Let $`\Pi_k := \Pi_k^{\circ} \cup \{0, 1\}`$ denote the augmented observation grids, ordered as $`0 = \tau_0^{(k)} < \tau_1^{(k)} < \dots < \tau_{N_k}^{(k)} = 1`$, with sampling intervals $`I_i = (\tau_{i-1}^{(1)}, \tau_i^{(1)}]`$ ($`1 \le i \le N_1`$) and $`J_j = (\tau_{j-1}^{(2)}, \tau_j^{(2)}]`$ ($`1 \le j \le N_2`$), and $`\mathcal{T}_n := \sigma(\Pi_1, \Pi_2)`$. Writing $`\Delta_i X_1 := X_1(\tau_i^{(1)}) - X_1(\tau_{i-1}^{(1)})`$ and $`\Delta_j X_2 := X_2(\tau_j^{(2)}) - X_2(\tau_{j-1}^{(2)})`$, the Hayashi–Yoshida estimator is

```math
C_n^P := \sum_{i=1}^{N_1} \sum_{j=1}^{N_2} \Delta_i X_1\,\Delta_j X_2\,\mathbf{1}_{\{I_i \cap J_j \neq \varnothing\}}.
```

Set

```math
\lambda_{\min} := \min(\lambda_1, \lambda_2), \qquad \lambda_{\max} := \max(\lambda_1, \lambda_2), \qquad \varkappa_\pm := \sigma_1 \sigma_2 (1 \pm \rho).
```

In Proposition 5.1 (`prop:biggap`), Djellout and Yang proved that a single long gap of length $`\asymp n^{-1/2}`$ in the sparser sampling scheme yields the lower tail-probability bound

```math
\limsup_{n\to\infty} -\frac{1}{\sqrt{n}}\log \mathbb{P}\big(C_n^P - \theta_0 \ge \delta\big) \;\le\; 2\sqrt{\frac{\lambda_{\min}\,\delta}{\varkappa_+}}.
```

They then formulated the following conjecture verbatim:

> **Conjecture 5.4 (`conj:speed`, Exact $`\sqrt{n}`$-speed).** *For $`\delta > 0`$ and constant coefficients with $`|\rho| < 1`$,*
> 

```math
\lim_{n\to\infty} -\frac{1}{\sqrt{n}}\log \mathbb{P}\big(C_n^P - \theta_0 \ge \delta\big) = 2\sqrt{\frac{\lambda_{\min}\,\delta}{\varkappa_+}}.
```

---

## 2. Main Result

We **disprove** Conjecture `conj:speed`. For every choice of $`(\sigma_1, \sigma_2, \lambda_1, \lambda_2, \delta)`$ with positive parameters, there is a nonempty open interval of negative correlations $`\rho \in (-1, \rho_c)`$ on which two overlapping gaps (one in each sampling scheme) strictly outperform the single-gap mechanism on the $`\sqrt{n}`$ exponential scale. Moreover, whereas the conjectured rate diverges to $`+\infty`$ as $`\rho \to -1^+`$, the true $`\sqrt{n}`$-rate stays uniformly bounded as $`\rho \to -1^+`$ (and even remains finite at $`\rho = -1`$).

**Theorem 1 (Disproof of Conjecture `conj:speed`).** *Let $`\sigma_1, \sigma_2 > 0`$, $`\lambda_1, \lambda_2 > 0`$, and $`\delta > 0`$ be fixed.*
1. *(Two-gap overhang beats the one-gap rate across $`\rho < \frac{\lambda_{\min}}{2\lambda_{\max}} - 1`$.)* *For every $`\rho \in \left(-1, \frac{\lambda_{\min}}{2\lambda_{\max}} - 1\right)`$,*
   

```math
\limsup_{n\to\infty} -\frac{1}{\sqrt{n}}\log \mathbb{P}\big(C_n^P - \theta_0 \ge \delta\big) \;\le\; 2\sqrt{\frac{(\lambda_{\min} + \lambda_{\max} t_*)\,\delta}{\sigma_1\sigma_2\,\Phi(t_*)}} \;<\; 2\sqrt{\frac{\lambda_{\min}\,\delta}{\varkappa_+}},
```

   *where*
   

```math
t_* := \frac{\frac{\lambda_{\min}}{2} - \lambda_{\max}(1+\rho)}{\lambda_{\max} - \frac{2\lambda_{\min}\rho}{1+\rho}} > 0, \qquad \Phi(t) := \frac{(1+\rho) + t + \frac{\rho}{1+\rho} t^2}{1 + \frac{t}{2(1+\rho)}} > 0.
```

   *In particular, when $`\lambda_1 = \lambda_2`$, Conjecture `conj:speed` fails for every $`\rho \in (-1, -\frac{1}{2})`$.*
2. *(Finite-overlap two-gap bound remains uniformly bounded as $`\rho \to -1^+`$.)* *For every $`\rho \in [-1, 1)`$,*
   

```math
\limsup_{n\to\infty} -\frac{1}{\sqrt{n}}\log \mathbb{P}\big(C_n^P - \theta_0 \ge \delta\big) \;\le\; 4\sqrt{\frac{3(\lambda_1 + \lambda_2)\,\delta}{\varkappa_-}}.
```

   *In particular, as $`\rho \to -1^+`$ the conjectured rate $`2\sqrt{\lambda_{\min}\delta/\varkappa_+}`$ diverges to $`+\infty`$, whereas $`\limsup_{n\to\infty} -\frac{1}{\sqrt{n}}\log \mathbb{P}(C_n^P - \theta_0 \ge \delta)`$ remains bounded above by $`2\sqrt{\frac{6(\lambda_1+\lambda_2)\delta}{\sigma_1\sigma_2}}`$.*

*Consequently, Conjecture `conj:speed` is **false**.*

### Mathematical Mechanism

Why does the one-gap heuristic fail for strongly negative $`\rho`$? Under a single long gap $`I_*`$ of $`\Pi_1`$ with typical fine mesh of $`\Pi_2`$, the dominant contribution to $`C_n^P`$ is $`\Delta_{I_*} X_1 \cdot \Delta_{I_*} X_2`$. Because $`\rho < 0`$, $`X_1`$ and $`X_2`$ are strongly negatively correlated on the same interval $`I_*`$, suppressing the positive tail of $`\Delta_{I_*} X_1 \Delta_{I_*} X_2`$ by the factor $`\varkappa_+ = \sigma_1\sigma_2(1+\rho) \ll \sigma_1\sigma_2`$.

However, when a gap $`I_*`$ of $`\Pi_1`$ and a gap $`J_*`$ of $`\Pi_2`$ **partially overlap**—splitting $`I_* \cup J_*`$ into three disjoint regions $`A \subset I_* \setminus J_*`$, $`B \subset I_* \cap J_*`$, and $`C \subset J_* \setminus I_*`$—the Hayashi–Yoshida cross-term $`\Delta_{I_*} X_1 \Delta_{J_*} X_2`$ couples increments on the **disjoint** intervals $`A`$ and $`C`$, which are independent of each other despite the correlation $`\rho`$!
- In Part 1 (tiny overlap, small overhang $`C`$ of relative length $`t_*`$): coupling $`\Delta_A X_1`$ with $`\Delta_C X_2`$ increases the top eigenvalue of the conditional Gaussian quadratic form at rate $`+\frac{1}{4}\sigma_1\sigma_2 t`$ per unit of $`t`$, while the extra Poisson cost is $`\lambda_{\max} t`$; this strictly beats the one-gap ratio $`\lambda_{\min}/(1+\rho)`$ whenever $`\lambda_{\max} < \frac{\lambda_{\min}}{2(1+\rho)}`$, i.e. $`\rho < \frac{\lambda_{\min}}{2\lambda_{\max}} - 1`$.
- In Part 2 (macroscopic overlap $`|A| = s, |B| = 2s, |C| = s`$): even on perfectly anti-correlated paths $`X_2/\sigma_2 = -X_1/\sigma_1`$ (writing normalized increments $`V_K = -U_K`$ with $`\sigma_1 = \sigma_2 = 1`$), the Hayashi–Yoshida quadratic form on $`(A, B, C)`$ evaluates to
  

```math
(U_A + U_B)(V_A + V_B + V_C) + U_C(V_B + V_C) = -(U_A + U_B + U_C)^2 + U_A U_C,
```

  which is strictly **positive** ($`+1`$) at $`(U_A, U_B, U_C) = (1, -2, 1)`$! Thus asynchronicity destroys negative-definiteness even at $`\rho = -1`$, producing a positive eigenvalue $`\ge \frac{\varkappa_-}{8} s`$ that never vanishes as $`\rho \to -1^+`$.

---

## 3. Complete Proof

We prove four self-contained lemmas and then deduce both parts of Theorem 1.

### Lemma 1 (Conditional Quadratic Form Representation and Variance Bound)

*Fix any realization of the augmented grids $`\Pi_1, \Pi_2`$, and let $`\mathcal{P}`$ be any finite partition of $`(0, 1]`$ into half-open intervals $`K`$ refining $`\Pi_1 \cup \Pi_2`$. Then conditionally on $`\mathcal{T}_n`$:*
1. *There exists a real symmetric matrix $`G_n(\mathcal{T}_n) \in \mathbb{R}^{2|\mathcal{P}| \times 2|\mathcal{P}|}`$ such that*
   

```math
C_n^P = \boldsymbol{\zeta}^{\mathsf{T}} G_n(\mathcal{T}_n) \boldsymbol{\zeta}, \qquad \boldsymbol{\zeta} = (\zeta_{K,1}, \zeta_{K,2})_{K \in \mathcal{P}} \sim N(0, I_{2|\mathcal{P}|}),
```

   *where $`\Delta_K X_1 = \sigma_1\sqrt{|K|}\,\zeta_{K,1}`$ and $`\Delta_K X_2 = \sigma_2\sqrt{|K|}(\rho\,\zeta_{K,1} + \sqrt{1-\rho^2}\,\zeta_{K,2})`$ for each $`K \in \mathcal{P}`$. Moreover, $`\mathop{\mathrm{tr}}(G_n(\mathcal{T}_n)) = \mathbb{E}[C_n^P \mid \mathcal{T}_n] = \theta_0`$ and $`\mathop{\mathrm{Var}}(C_n^P \mid \mathcal{T}_n) = 2\|G_n(\mathcal{T}_n)\|_F^2`$.*
2. *For every $`t \in (0, 1]`$, let $`I(t) = (u(t), v(t)]`$ be the interval of $`\Pi_1`$ containing $`t`$, and set $`E_L(t) := u(t) - \max(\Pi_2 \cap [0, u(t)])`$ and $`E_R(t) := \min(\Pi_2 \cap [v(t), 1]) - v(t)`$. Then*
   

```math
\mathop{\mathrm{Var}}(C_n^P \mid \mathcal{T}_n) \;\le\; 2\sigma_1^2 \sigma_2^2 \int_0^1 \big(|I(t)| + E_L(t) + E_R(t)\big)\,\mathrm{d}t.
```

*Proof.*
(1) Because the intervals $`K \in \mathcal{P}`$ are pairwise disjoint and $`(X_1, X_2)`$ has independent Gaussian increments with $`\mathop{\mathrm{Cov}}(\Delta_K X_1, \Delta_K X_2) = |K|\begin{pmatrix}\sigma_1^2 & \sigma_1\sigma_2\rho \\ \sigma_1\sigma_2\rho & \sigma_2^2\end{pmatrix}`$, the representation $`\Delta_K X_1 = \sigma_1\sqrt{|K|}\,\zeta_{K,1}`$, $`\Delta_K X_2 = \sigma_2\sqrt{|K|}(\rho\,\zeta_{K,1} + \sqrt{1-\rho^2}\,\zeta_{K,2})`$ holds with $`\boldsymbol{\zeta} \sim N(0, I_{2|\mathcal{P}|})`$ conditionally on $`\mathcal{T}_n`$ (including at $`\rho = -1`$, where $`\sqrt{1-\rho^2} = 0`$). Since $`\mathcal{P}`$ refines both $`\Pi_1`$ and $`\Pi_2`$, each $`I_i`$ and $`J_j`$ is a disjoint union of elements of $`\mathcal{P}`$, giving vectors $`u_i, v_j \in \mathbb{R}^{2|\mathcal{P}|}`$ such that $`\Delta_i X_1 = \langle u_i, \boldsymbol{\zeta}\rangle`$ and $`\Delta_j X_2 = \langle v_j, \boldsymbol{\zeta}\rangle`$. Setting $`O := \{(i, j) : I_i \cap J_j \neq \varnothing\}`$ and $`G_n(\mathcal{T}_n) := \frac{1}{2}\sum_{(i,j)\in O}(u_i v_j^{\mathsf{T}} + v_j u_i^{\mathsf{T}})`$, we obtain $`C_n^P = \boldsymbol{\zeta}^{\mathsf{T}} G_n(\mathcal{T}_n)\boldsymbol{\zeta}`$. Since the nonempty intersections $`K_p = I_i \cap J_j`$ partition $`(0, 1]`$,

```math
\mathop{\mathrm{tr}}(G_n(\mathcal{T}_n)) = \mathbb{E}[C_n^P \mid \mathcal{T}_n] = \sum_{(i,j)\in O} \mathop{\mathrm{Cov}}(\Delta_i X_1, \Delta_j X_2) = \sum_{(i,j)\in O} \sigma_1\sigma_2\rho\,|I_i \cap J_j| = \sigma_1\sigma_2\rho = \theta_0.
```

Diagonalizing $`G_n(\mathcal{T}_n) = Q\,\mathop{\mathrm{diag}}(\mu_1, \dots, \mu_{2|\mathcal{P}|})\,Q^{\mathsf{T}}`$ with $`Q`$ orthogonal gives $`C_n^P \overset{d}{=} \sum_k \mu_k \xi_k^2`$ with $`\xi_k`$ i.i.d. $`N(0, 1)`$ conditionally on $`\mathcal{T}_n`$, whence $`\mathop{\mathrm{Var}}(C_n^P \mid \mathcal{T}_n) = \sum_k \mu_k^2 \mathop{\mathrm{Var}}(\xi_k^2) = 2\sum_k \mu_k^2 = 2\|G_n(\mathcal{T}_n)\|_F^2`$.

(2) By Isserlis–Wick's formula conditionally on $`\mathcal{T}_n`$, for any $`(i, j), (i', j') \in O`$,

```math
\mathop{\mathrm{Cov}}(\Delta_i X_1 \Delta_j X_2, \Delta_{i'} X_1 \Delta_{j'} X_2 \mid \mathcal{T}_n) = \sigma_1^2 \sigma_2^2 |I_i||J_j|\mathbf{1}_{\{(i',j')=(i,j)\}} + \sigma_1^2 \sigma_2^2 \rho^2 |I_i \cap J_{j'}|\,|J_j \cap I_{i'}|.
```

Summing over $`(i, j), (i', j') \in O`$ yields (cf. (4.2)–(4.4) of arXiv:2612.07201)

```math
\mathop{\mathrm{Var}}(C_n^P \mid \mathcal{T}_n) = \sigma_1^2\sigma_2^2 \sum_{(i,j)\in O}|I_i||J_j| + \sigma_1^2\sigma_2^2\rho^2 \sum_{p} |K_p|\,|\hat{I}(J_p) \cap \hat{J}(I_p)|,
```

where $`p`$ ranges over all pieces $`K_p = I_p \cap J_p \neq \varnothing`$, $`\hat{I}(J) := \bigcup\{I_i : I_i \cap J \neq \varnothing\}`$, and $`\hat{J}(I) := \bigcup\{J_j : I \cap J_j \neq \varnothing\}`$. For each $`I_i = (u_i, v_i]`$, the intervals $`J_j`$ intersecting $`I_i`$ are disjoint and their union is precisely $`\hat{J}(I_i) = (\max(\Pi_2 \cap [0, u_i]), \min(\Pi_2 \cap [v_i, 1])]`$: indeed, if $`u_i \in \Pi_2`$ then no $`J_j`$ extends left of $`u_i`$ and $`\max(\Pi_2 \cap [0, u_i]) = u_i`$, while if $`u_i \notin \Pi_2`$ the unique $`J_j = (x_j, y_j]`$ containing $`u_i`$ satisfies $`x_j = \max(\Pi_2 \cap [0, u_i]) < u_i < y_j`$ and intersects $`I_i`$; symmetrically at $`v_i`$. Hence

```math
\sum_{j : (i,j)\in O} |J_j| = |\hat{J}(I_i)| = |I_i| + L_2(u_i) + R_2(v_i),
```

where $`L_2(u) := u - \max(\Pi_2 \cap [0, u])`$ and $`R_2(v) := \min(\Pi_2 \cap [v, 1]) - v`$. Therefore

```math
\sum_{(i,j)\in O} |I_i||J_j| = \sum_{i=1}^{N_1} |I_i|\big(|I_i| + L_2(u_i) + R_2(v_i)\big) = \int_0^1 \big(|I(t)| + E_L(t) + E_R(t)\big)\,\mathrm{d}t.
```

For the second sum, $`\hat{I}(J_p) \cap \hat{J}(I_p) \subset \hat{J}(I_p)`$, so for every $`t \in K_p = I_p \cap J_p`$ we have $`|\hat{I}(J_p) \cap \hat{J}(I_p)| \le |\hat{J}(I_p)| = |I(t)| + E_L(t) + E_R(t)`$. Integrating over $`t \in (0, 1]`$ and using $`1 + \rho^2 \le 2`$ gives

```math
\mathop{\mathrm{Var}}(C_n^P \mid \mathcal{T}_n) \le \sigma_1^2 \sigma_2^2 (1 + \rho^2)\int_0^1 \big(|I(t)| + E_L(t) + E_R(t)\big)\,\mathrm{d}t \le 2\sigma_1^2 \sigma_2^2 \int_0^1 \big(|I(t)| + E_L(t) + E_R(t)\big)\,\mathrm{d}t. \qquad\square
```

---

### Lemma 2 (Conditional Variance Bound Given Two Empty Windows)

*Let $`W_1 = (a_1, b_1] \subset (0, 1)`$ and $`W_2 = (a_2, b_2] \subset (0, 1)`$ be deterministic intervals of lengths $`w_1 = b_1 - a_1 > 0`$ and $`w_2 = b_2 - a_2 > 0`$, and let $`\widetilde{E}_n := \{\Pi_1 \cap W_1 = \varnothing\} \cap \{\Pi_2 \cap W_2 = \varnothing\}`$. Then for all $`n \ge 1`$,*

```math
\mathbb{E}\big[\mathop{\mathrm{Var}}(C_n^P \mid \mathcal{T}_n) \mid \widetilde{E}_n\big] \;\le\; 2\sigma_1^2 \sigma_2^2 \left[\frac{2}{n\lambda_1} + \frac{2}{n\lambda_2} + 2w_1^2 + 2w_2^2 + 4w_1 w_2 + \frac{2w_1}{n\lambda_1} + \frac{4w_2}{n\lambda_1} + \frac{4w_2}{n\lambda_2}\right].
```

*In particular, if $`w_1 = O(n^{-1/2})`$ and $`w_2 = O(n^{-1/2})`$, then $`\mathbb{E}[\mathop{\mathrm{Var}}(C_n^P \mid \mathcal{T}_n) \mid \widetilde{E}_n] = O(n^{-1})`$.*

*Proof.* Under $`\mathbb{P}(\cdot \mid \widetilde{E}_n)`$, the two grids $`\Pi_1`$ and $`\Pi_2`$ remain independent, and for each $`k \in \{1, 2\}`$ the random points $`\Pi_k^{\circ}`$ form a homogeneous Poisson process of intensity $`n\lambda_k`$ on $`[0, 1] \setminus W_k`$. For $`k \in \{1, 2\}`$ and $`x \in [0, 1]`$, define $`L_k(x) := x - \max(\Pi_k \cap [0, x])`$ and $`R_k(x) := \min(\Pi_k \cap [x, 1]) - x`$.

*Step 1 (Pointwise bounds for $`R_k(x)`$ and $`L_k(x)`$).* Fix $`k \in \{1, 2\}`$ and $`x \in [0, 1]`$. For any $`r > 0`$, because $`1 \in \Pi_k`$, the event $`\{R_k(x) > r\}`$ implies $`x + r < 1`$ and $`\Pi_k^{\circ} \cap (x, x + r] = \varnothing`$, so

```math
\mathbb{P}\big(R_k(x) > r \mid \widetilde{E}_n\big) \le \exp\big(-n\lambda_k\,|(x, x + r] \setminus W_k|\big).
```

In particular, since $`|(x, x + r] \setminus W_k| \ge \max(0, r - w_k)`$, we always have

```math
\mathbb{P}\big(R_k(x) > r \mid \widetilde{E}_n\big) \le e^{-n\lambda_k \max(0, r - w_k)} \qquad \text{for all } x \in [0, 1],\; r > 0.
```

Computing $`\mathbb{E}[R_k(x) \mid \widetilde{E}_n] = \int_0^\infty \mathbb{P}(R_k(x) > r \mid \widetilde{E}_n)\,\mathrm{d}r`$ in the three cases of $`x`$ relative to $`W_k = (a_k, b_k]`$:
- If $`x \ge b_k`$: $`(x, x+r] \cap W_k = \varnothing`$, so $`\mathbb{E}[R_k(x) \mid \widetilde{E}_n] \le \int_0^\infty e^{-n\lambda_k r}\,\mathrm{d}r = \frac{1}{n\lambda_k}`$.
- If $`x \in (a_k, b_k)`$: $`|(x, x+r] \setminus W_k| = \max(0, r - (b_k - x))`$, so $`\mathbb{E}[R_k(x) \mid \widetilde{E}_n] \le (b_k - x) + \frac{1}{n\lambda_k} \le w_k + \frac{1}{n\lambda_k}`$.
- If $`x \le a_k`$: $`|(x, x+r] \setminus W_k|`$ equals $`r`$ on $`[0, a_k - x]`$, equals $`a_k - x`$ on $`(a_k - x, b_k - x]`$, and equals $`r - w_k`$ on $`(b_k - x, \infty)`$. Integrating gives
  

```math
\mathbb{E}[R_k(x) \mid \widetilde{E}_n] \le \frac{1 - e^{-n\lambda_k(a_k - x)}}{n\lambda_k} + w_k e^{-n\lambda_k(a_k - x)} + \frac{e^{-n\lambda_k(a_k - x)}}{n\lambda_k} = \frac{1}{n\lambda_k} + w_k e^{-n\lambda_k(a_k - x)}.
```

Defining $`\phi_{k,+}(x) := e^{-n\lambda_k(a_k - x)}`$ for $`x \le a_k`$, $`\phi_{k,+}(x) := 1`$ for $`x \in (a_k, b_k)`$, and $`\phi_{k,+}(x) := 0`$ for $`x \ge b_k`$, we have shown

```math
\mathbb{E}[R_k(x) \mid \widetilde{E}_n] \le \frac{1}{n\lambda_k} + w_k \phi_{k,+}(x) \qquad \forall x \in [0, 1].
```

By exact time reversal ($`t \mapsto 1 - t`$),

```math
\mathbb{P}\big(L_k(x) > r \mid \widetilde{E}_n\big) \le e^{-n\lambda_k \max(0, r - w_k)}, \qquad \mathbb{E}[L_k(x) \mid \widetilde{E}_n] \le \frac{1}{n\lambda_k} + w_k \phi_{k,-}(x),
```

where $`\phi_{k,-}(x) := 0`$ for $`x \le a_k`$, $`\phi_{k,-}(x) := 1`$ for $`x \in (a_k, b_k)`$, and $`\phi_{k,-}(x) := e^{-n\lambda_k(x - b_k)}`$ for $`x \ge b_k`$.

*Step 2 (Integrating $`|I(t)|`$).* For every $`t \in (0, 1) \setminus \Pi_1`$ (hence almost every $`t \in (0, 1]`$), $`|I(t)| = L_1(t) + R_1(t)`$. By Tonelli's theorem and Step 1,

```math
\int_0^1 \mathbb{E}[R_1(t) \mid \widetilde{E}_n]\,\mathrm{d}t \le \frac{1}{n\lambda_1} + w_1\left(\int_0^{a_1} e^{-n\lambda_1(a_1 - t)}\,\mathrm{d}t + \int_{a_1}^{b_1} 1\,\mathrm{d}t\right) \le \frac{1}{n\lambda_1} + \frac{w_1}{n\lambda_1} + w_1^2.
```

The identical bound holds for $`L_1(t)`$, so

```math
\mathbb{E}\left[\int_0^1 |I(t)|\,\mathrm{d}t \,\middle|\, \widetilde{E}_n\right] \le \frac{2}{n\lambda_1} + \frac{2w_1}{n\lambda_1} + 2w_1^2.
```

*Step 3 (Integrating $`E_R(t)`$ and $`E_L(t)`$).* For almost every $`t \in (0, 1]`$, $`v(t) = t + R_1(t)`$ and $`E_R(t) = R_2(v(t))`$. Conditioning first on $`\Pi_1`$ (which is independent of $`\Pi_2`$ under $`\mathbb{P}(\cdot \mid \widetilde{E}_n)`$) and applying Step 1 to $`R_2`$ yields

```math
\mathbb{E}[E_R(t) \mid \Pi_1, \widetilde{E}_n] = \mathbb{E}[R_2(v(t)) \mid \Pi_1, \widetilde{E}_n] \le \frac{1}{n\lambda_2} + w_2 \phi_{2,+}(v(t)).
```

Now take $`\mathbb{E}[\,\cdot \mid \widetilde{E}_n]`$ over $`\Pi_1`$:
- If $`t \ge b_2`$, then $`v(t) \ge t \ge b_2`$, so $`\phi_{2,+}(v(t)) = 0`$.
- If $`t \in (a_2, b_2)`$, then $`\phi_{2,+}(v(t)) \le 1`$.
- If $`t \le a_2`$, split on whether $`R_1(t) \le \frac{a_2 - t}{2}`$ or $`R_1(t) > \frac{a_2 - t}{2}`$. On $`\{R_1(t) \le \frac{a_2 - t}{2}\}`$, we have $`v(t) \le a_2`$ and $`a_2 - v(t) = a_2 - t - R_1(t) \ge \frac{a_2 - t}{2}`$, so $`\phi_{2,+}(v(t)) \le e^{-n\lambda_2(a_2 - t)/2}`$. On $`\{R_1(t) > \frac{a_2 - t}{2}\}`$, we have $`\phi_{2,+}(v(t)) \le 1`$, and by Step 1 its conditional probability is at most $`e^{-n\lambda_1\max(0, (a_2 - t)/2 - w_1)}`$. Thus
  

```math
\mathbb{E}[\phi_{2,+}(v(t)) \mid \widetilde{E}_n] \le e^{-n\lambda_2(a_2 - t)/2} + e^{-n\lambda_1\max(0, (a_2 - t)/2 - w_1)} \qquad (t \le a_2).
```

Integrating over $`t \in [0, 1]`$ (substituting $`z = a_2 - t`$ on $`[0, a_2]`$):

```math
\begin{aligned}
\int_0^1 \mathbb{E}[\phi_{2,+}(v(t)) \mid \widetilde{E}_n]\,\mathrm{d}t
&\le \int_0^{a_2} e^{-n\lambda_2 z / 2}\,\mathrm{d}z + \int_0^{a_2} e^{-n\lambda_1 \max(0, z/2 - w_1)}\,\mathrm{d}z + \int_{a_2}^{b_2} 1\,\mathrm{d}t
\\ &\le \frac{2}{n\lambda_2} + \left(\int_0^{2w_1} 1\,\mathrm{d}z + \int_{2w_1}^\infty e^{-n\lambda_1(z - 2w_1)/2}\,\mathrm{d}z\right) + w_2
\\ &= 2w_1 + w_2 + \frac{2}{n\lambda_1} + \frac{2}{n\lambda_2}.
\end{aligned}
```

Hence

```math
\mathbb{E}\left[\int_0^1 E_R(t)\,\mathrm{d}t \,\middle|\, \widetilde{E}_n\right] \le \frac{1}{n\lambda_2} + w_2\left(2w_1 + w_2 + \frac{2}{n\lambda_1} + \frac{2}{n\lambda_2}\right).
```

By exact time reversal ($`E_L(t) = L_2(u(t))`$ with $`u(t) = t - L_1(t)`$), the identical upper bound holds for $`\mathbb{E}[\int_0^1 E_L(t)\,\mathrm{d}t \mid \widetilde{E}_n]`$. Combining Steps 2–3 with Lemma 1(2) yields the stated bound. $`\square`$

---

### Lemma 3 (Exact Two-Gap Quadratic Form Identity and Eigenvalue Lower Bounds)

*Let $`0 < p_0 < p_1 < p_2 < p_3 < p_4 < p_5 < 1`$, and suppose the augmented grids $`\Pi_1, \Pi_2`$ satisfy the four conditions*

```math
\Pi_1 \cap (p_0, p_3] = \varnothing, \qquad \Pi_1 \cap (p_3, p_4] \neq \varnothing, \qquad \Pi_2 \cap (p_2, p_5] = \varnothing, \qquad \Pi_2 \cap (p_1, p_2] \neq \varnothing.
```

*Set $`A := (p_0, p_1]`$, $`B := (p_2, p_3]`$, and $`C := (p_4, p_5]`$, and let $`G_n(\mathcal{T}_n)`$ be the matrix of Lemma 1 on the partition $`\mathcal{P}`$ generated by $`\Pi_1 \cup \Pi_2 \cup \{p_0, p_1, p_2, p_3, p_4, p_5\}`$. Then:*
1. *For $`K \in \{A, B, C\}`$ and $`r \in \{1, 2\}`$, define the unit vector $`e_{K,r} \in \mathbb{R}^{2|\mathcal{P}|}`$ with coordinate $`\sqrt{|P|/|K|}`$ at the $`(P, r)`$-entry for every piece $`P \in \mathcal{P}`$ with $`P \subset K`$, and $`0`$ elsewhere. The six vectors $`\{e_{K,r}\}_{K\in\{A,B,C\}, r\in\{1,2\}}`$ are orthonormal, and for every $`w = \sum_{K\in\{A,B,C\}} (\alpha_{K,1} e_{K,1} + \alpha_{K,2} e_{K,2})`$,*
   

```math
w^{\mathsf{T}} G_n(\mathcal{T}_n) w = (U_A + U_B)(V_A + V_B + V_C) + U_C(V_B + V_C),
```

   *where $`U_K := \sigma_1\sqrt{|K|}\,\alpha_{K,1}`$ and $`V_K := \sigma_2\sqrt{|K|}(\rho\,\alpha_{K,1} + \sqrt{1-\rho^2}\,\alpha_{K,2})`$.*
2. *(Asymmetric overhang bound, $`\rho \in (-1, 1)`$.) If $`|A| = s > 0`$ and $`|C| = t s > 0`$ (for any $`|B| > 0`$), then*
   

```math
\mu_{\max}(G_n(\mathcal{T}_n)) \;\ge\; \frac{\sigma_1 \sigma_2 s}{2}\,\Phi(t), \qquad \Phi(t) := \frac{(1+\rho) + t + \frac{\rho}{1+\rho} t^2}{1 + \frac{t}{2(1+\rho)}}.
```

3. *(Finite-overlap bound, $`\rho \in [-1, 1)`$.) If $`|A| = s`$, $`|B| = 2s`$, and $`|C| = s`$ ($`s > 0`$), then*
   

```math
\mu_{\max}(G_n(\mathcal{T}_n)) \;\ge\; \frac{1-\rho}{8}\,\sigma_1 \sigma_2 s = \frac{\varkappa_-}{8}\,s.
```

*Proof.*
(1) Let $`I_* = (\tau_1^-, \tau_1^+]`$ be the interval of $`\Pi_1`$ containing $`(p_0, p_3]`$, and let $`J_* = (\tau_2^-, \tau_2^+]`$ be the interval of $`\Pi_2`$ containing $`(p_2, p_5]`$.
- Because $`\Pi_1 \cap (p_0, p_3] = \varnothing`$ (so in particular $`p_3 \notin \Pi_1`$) and $`\Pi_1 \cap (p_3, p_4] \neq \varnothing`$, we have $`\tau_1^- \le p_0`$ and $`p_3 < \tau_1^+ \le p_4`$.
- Because $`\Pi_2 \cap (p_2, p_5] = \varnothing`$ and $`\Pi_2 \cap (p_1, p_2] \neq \varnothing`$, the largest point of $`\Pi_2`$ in $`[0, p_2]`$ lies in $`(p_1, p_2]`$, so $`p_1 < \tau_2^- \le p_2`$ and $`\tau_2^+ \ge p_5`$.

Thus the endpoints satisfy the deterministic chain of inequalities

```math
\tau_1^- \le p_0 < p_1 < \tau_2^- \le p_2 < p_3 < \tau_1^+ \le p_4 < p_5 \le \tau_2^+.
```

In particular:
- $`A \cup B \subset (\tau_1^-, \tau_1^+] = I_*`$, while $`C = (p_4, p_5] \subset (\tau_1^+, 1]`$ is disjoint from $`I_*`$;
- $`B \cup C \subset (\tau_2^-, \tau_2^+] = J_*`$, while $`A = (p_0, p_1] \subset (0, \tau_2^-]`$ is disjoint from $`J_*`$;
- $`I_* \cap J_* \supset B = (p_2, p_3] \neq \varnothing`$, so $`(I_*, J_*) \in O`$.

Since $`A, B, C`$ are pairwise disjoint unions of pieces $`P \in \mathcal{P}`$, the six vectors $`e_{K,r}`$ are manifestly orthonormal ($`\sum_{P \subset K} |P|/|K| = 1`$). Now fix $`w = \sum_{K\in\{A,B,C\}}(\alpha_{K,1} e_{K,1} + \alpha_{K,2} e_{K,2})`$. For each piece $`P \in \mathcal{P}`$, the linear functionals $`\Delta_P X_1(w) := \sigma_1\sqrt{|P|}\,w_{P,1}`$ and $`\Delta_P X_2(w) := \sigma_2\sqrt{|P|}(\rho\,w_{P,1} + \sqrt{1-\rho^2}\,w_{P,2})`$ satisfy:
- if $`P \subset K \in \{A, B, C\}`$, then $`\Delta_P X_1(w) = \frac{|P|}{|K|} U_K`$ and $`\Delta_P X_2(w) = \frac{|P|}{|K|} V_K`$;
- if $`P \not\subset A \cup B \cup C`$, then $`\Delta_P X_1(w) = \Delta_P X_2(w) = 0`$.

Summing over pieces $`P \subset I_i`$ and $`P \subset J_j`$ yields:
- $`\Delta_{I_*} X_1(w) = U_A + U_B`$, and for $`i \neq *`$, $`\Delta_i X_1(w) = \frac{|I_i \cap C|}{|C|} U_C`$ (which vanishes unless $`I_i \cap C \neq \varnothing`$);
- $`\Delta_{J_*} X_2(w) = V_B + V_C`$, and for $`j \neq *`$, $`\Delta_j X_2(w) = \frac{|J_j \cap A|}{|A|} V_A`$ (which vanishes unless $`J_j \cap A \neq \varnothing`$).

We now evaluate $`w^{\mathsf{T}} G_n(\mathcal{T}_n) w = \sum_{(i,j)\in O} \Delta_i X_1(w)\,\Delta_j X_2(w)`$ by splitting into four disjoint cases:
- *Case $`i = *, j = *`$:* Since $`(*, *) \in O`$, this contributes $`(U_A + U_B)(V_B + V_C)`$.
- *Case $`i = *, j \neq *`$:* Every $`J_j \neq J_*`$ with $`J_j \cap A \neq \varnothing`$ satisfies $`J_j \cap I_* \supset J_j \cap A \neq \varnothing`$, hence $`(*, j) \in O`$. Since $`\{J_j : j \neq *\}`$ partitions $`(0, 1] \setminus J_* \supset A`$, we have $`\sum_{j \neq *} |J_j \cap A| = |A|`$, contributing $`(U_A + U_B) V_A`$.
- *Case $`i \neq *, j = *`$:* Symmetrically, every $`I_i \neq I_*`$ with $`I_i \cap C \neq \varnothing`$ satisfies $`(i, *) \in O`$, and $`\sum_{i \neq *} |I_i \cap C| = |C|`$, contributing $`U_C(V_B + V_C)`$.
- *Case $`i \neq *, j \neq *`$:* Suppose $`\Delta_i X_1(w) \neq 0`$ and $`\Delta_j X_2(w) \neq 0`$. Then $`I_i \cap C \neq \varnothing`$ and $`J_j \cap A \neq \varnothing`$. Because $`C \subset (\tau_1^+, 1]`$ and $`\tau_1^+ \in \Pi_1`$, we must have $`I_i \subset (\tau_1^+, 1]`$. Because $`A \subset (0, \tau_2^-]`$ and $`\tau_2^- \in \Pi_2`$, we must have $`J_j \subset (0, \tau_2^-]`$. Since $`\tau_2^- < \tau_1^+`$, the sets $`(0, \tau_2^-]`$ and $`(\tau_1^+, 1]`$ are disjoint, so $`I_i \cap J_j = \varnothing`$ and $`(i, j) \notin O`$. Hence this case contributes $`0`$.

Summing the four cases gives $`w^{\mathsf{T}} G_n(\mathcal{T}_n) w = (U_A + U_B)(V_A + V_B + V_C) + U_C(V_B + V_C)`$, proving (1).

(2) In (1), set $`\alpha_{B,1} = \alpha_{B,2} = 0`$ (so $`U_B = V_B = 0`$), and choose

```math
\alpha_{A,1} = \sqrt{\frac{1+\rho}{2}}, \quad \alpha_{A,2} = \sqrt{\frac{1-\rho}{2}}, \quad \alpha_{C,1} = \gamma\rho, \quad \alpha_{C,2} = \gamma\sqrt{1-\rho^2}, \qquad \gamma := \sqrt{\frac{t}{2(1+\rho)}}.
```

Direct evaluation gives:
- $`\rho\,\alpha_{A,1} + \sqrt{1-\rho^2}\,\alpha_{A,2} = \rho\sqrt{\frac{1+\rho}{2}} + (1-\rho)\sqrt{\frac{1+\rho}{2}} = \sqrt{\frac{1+\rho}{2}}`$, so $`U_A = \sigma_1\sqrt{\frac{1+\rho}{2}s}`$ and $`V_A = \sigma_2\sqrt{\frac{1+\rho}{2}s}`$;
- $`\rho\,\alpha_{C,1} + \sqrt{1-\rho^2}\,\alpha_{C,2} = \gamma(\rho^2 + 1 - \rho^2) = \gamma`$, so $`U_C = \sigma_1\rho\gamma\sqrt{ts}`$ and $`V_C = \sigma_2\gamma\sqrt{ts}`$;
- $`\|w\|_2^2 = (\alpha_{A,1}^2 + \alpha_{A,2}^2) + (\alpha_{C,1}^2 + \alpha_{C,2}^2) = 1 + \gamma^2 = 1 + \frac{t}{2(1+\rho)}`$.

Therefore, by (1) and the Rayleigh–Ritz variational principle,

```math
\begin{aligned}
\mu_{\max}(G_n(\mathcal{T}_n))
&\ge \frac{w^{\mathsf{T}} G_n(\mathcal{T}_n) w}{\|w\|_2^2}
= \frac{U_A V_A + U_A V_C + U_C V_C}{1 + \frac{t}{2(1+\rho)}}
\\ &= \frac{\sigma_1 \sigma_2 s}{1 + \frac{t}{2(1+\rho)}}\left[\frac{1+\rho}{2} + \sqrt{\frac{1+\rho}{2} t}\,\gamma + \rho t \gamma^2\right]
= \frac{\sigma_1 \sigma_2 s}{2}\,\frac{(1+\rho) + t + \frac{\rho}{1+\rho} t^2}{1 + \frac{t}{2(1+\rho)}} = \frac{\sigma_1 \sigma_2 s}{2}\,\Phi(t).
\end{aligned}
```

(3) In (1), with $`|A| = s`$, $`|B| = 2s`$, $`|C| = s`$ and $`(c_A, c_B, c_C) := (1, -2, 1)`$, choose

```math
\alpha_{K,1} = \frac{c_K}{\sqrt{|K|}}, \qquad \alpha_{K,2} = -\sqrt{\frac{1+\rho}{1-\rho}}\,\frac{c_K}{\sqrt{|K|}} \qquad (K \in \{A, B, C\}).
```

(Note that this formula is also well-defined at $`\rho = -1`$, where $`\alpha_{K,2} = 0`$.) Then for each $`K \in \{A, B, C\}`$:
- $`U_K = \sigma_1 c_K`$;
- $`\rho\,\alpha_{K,1} + \sqrt{1-\rho^2}\,\alpha_{K,2} = \frac{c_K}{\sqrt{|K|}}\big(\rho - (1+\rho)\big) = -\frac{c_K}{\sqrt{|K|}}`$, so $`V_K = -\sigma_2 c_K`$;
- $`\alpha_{K,1}^2 + \alpha_{K,2}^2 = \frac{c_K^2}{|K|}\left(1 + \frac{1+\rho}{1-\rho}\right) = \frac{2}{1-\rho}\,\frac{c_K^2}{|K|}`$.

Hence

```math
\|w\|_2^2 = \frac{2}{(1-\rho) s}\left(\frac{1^2}{1} + \frac{(-2)^2}{2} + \frac{1^2}{1}\right) = \frac{8}{(1-\rho) s},
```

and by (1),

```math
w^{\mathsf{T}} G_n(\mathcal{T}_n) w = \sigma_1 \sigma_2 \big[(1 - 2)(-1 + 2 - 1) + 1 \cdot (2 - 1)\big] = \sigma_1 \sigma_2.
```

By the Rayleigh–Ritz principle, $`\mu_{\max}(G_n(\mathcal{T}_n)) \ge \frac{w^{\mathsf{T}} G_n(\mathcal{T}_n) w}{\|w\|_2^2} = \frac{1-\rho}{8}\sigma_1\sigma_2 s = \frac{\varkappa_-}{8} s`$. $`\square`$

---

### Lemma 4 (From Two-Gap Eigenvalue Bounds to $`\sqrt{n}`$-Scale Tail Probability Bounds)

*Fix $`\delta > 0`$ and constants $`\alpha_1, \alpha_2, \kappa > 0`$ and $`c_1, c_2, c_3 > 0`$. Suppose that for every $`s > 0`$ and $`\eta > 0`$ sufficiently small, there exist breakpoints $`0 < p_0 < p_1 < p_2 < p_3 < p_4 < p_5 < 1`$ with $`p_5 - p_0 \le c_3 s + (c_1 + c_2)\eta`$, $`|(p_0, p_3]| = \alpha_1 s + c_1 \eta`$, $`|(p_2, p_5]| = \alpha_2 s + c_2 \eta`$, and $`|(p_3, p_4]| = |(p_1, p_2]| = \eta`$, such that on the event*

```math
\widetilde{E}_n \cap A_n := \{\Pi_1 \cap (p_0, p_3] = \varnothing,\; \Pi_2 \cap (p_2, p_5] = \varnothing\} \cap \{\Pi_1 \cap (p_3, p_4] \neq \varnothing,\; \Pi_2 \cap (p_1, p_2] \neq \varnothing\}
```

*the top eigenvalue satisfies $`\mu_{\max}(G_n(\mathcal{T}_n)) \ge \frac{1}{2}\sigma_1\sigma_2\kappa s`$. Then, with $`\Lambda := \lambda_1\alpha_1 + \lambda_2\alpha_2`$,*

```math
\limsup_{n\to\infty} -\frac{1}{\sqrt{n}}\log \mathbb{P}\big(C_n^P - \theta_0 \ge \delta\big) \;\le\; 2\sqrt{\frac{\Lambda\,\delta}{\sigma_1 \sigma_2 \kappa}}.
```

*Proof.* Fix $`\varepsilon \in (0, 1)`$, and set

```math
s_n := \sqrt{\frac{(1+\varepsilon)\delta}{n\,\Lambda\,\sigma_1\sigma_2\kappa}} \asymp n^{-1/2}, \qquad \eta_n := n^{-3/4}.
```

For all sufficiently large $`n`$, both $`s_n`$ and $`\eta_n`$ are sufficiently small that the hypothesis supplies breakpoints $`0 < p_0 < p_1 < p_2 < p_3 < p_4 < p_5 < 1`$ with $`W_1 := (p_0, p_3]`$, $`W_2 := (p_2, p_5]`$, $`U_1 := (p_3, p_4]`$, $`U_2 := (p_1, p_2]`$.

1. *Grid event probabilities.* Because $`W_1 \cap U_1 = \varnothing`$, $`W_2 \cap U_2 = \varnothing`$, and $`\Pi_1^{\circ}, \Pi_2^{\circ}`$ are independent homogeneous Poisson processes of intensities $`n\lambda_1, n\lambda_2`$, the events $`\widetilde{E}_n`$ and $`A_n`$ are independent, with
   

```math
\mathbb{P}(\widetilde{E}_n) = \exp\big(-n\lambda_1(\alpha_1 s_n + c_1 \eta_n) - n\lambda_2(\alpha_2 s_n + c_2 \eta_n)\big) = \exp\big(-n\Lambda s_n - (\lambda_1 c_1 + \lambda_2 c_2)n^{1/4}\big),
```

   and
   

```math
\mathbb{P}(A_n^c \mid \widetilde{E}_n) = \mathbb{P}(A_n^c) \le e^{-n\lambda_1 \eta_n} + e^{-n\lambda_2 \eta_n} = e^{-\lambda_1 n^{1/4}} + e^{-\lambda_2 n^{1/4}} \longrightarrow 0.
```

2. *Good grid event.* Since $`|W_1| = O(n^{-1/2})`$ and $`|W_2| = O(n^{-1/2})`$, Lemma 2 gives $`\mathbb{E}[\mathop{\mathrm{Var}}(C_n^P \mid \mathcal{T}_n) \mid \widetilde{E}_n] \le C_0 n^{-1}`$ for a constant $`C_0`$ independent of $`n`$. By Markov's inequality,
   

```math
\mathbb{P}\!\left(\mathop{\mathrm{Var}}(C_n^P \mid \mathcal{T}_n) > \frac{\varepsilon^2\delta^2}{2} \,\middle|\, \widetilde{E}_n\right) \le \frac{2 C_0}{\varepsilon^2 \delta^2 n} \longrightarrow 0.
```

   Define $`\mathcal{G}_n := \widetilde{E}_n \cap A_n \cap \{\mathop{\mathrm{Var}}(C_n^P \mid \mathcal{T}_n) \le \frac{\varepsilon^2\delta^2}{2}\} \in \mathcal{T}_n`$. By a union bound, for all sufficiently large $`n`$ we have $`\mathbb{P}(\mathcal{G}_n \mid \widetilde{E}_n) \ge \frac{1}{2}`$, hence $`\mathbb{P}(\mathcal{G}_n) \ge \frac{1}{2}\mathbb{P}(\widetilde{E}_n)`$.

3. *Conditional Gaussian tail bound on $`\mathcal{G}_n`$.* Fix any grid realization in $`\mathcal{G}_n`$. By Lemma 1(1), letting $`\mu_1 \ge \mu_2 \ge \dots \ge \mu_{2|\mathcal{P}|}`$ be the eigenvalues of $`G_n(\mathcal{T}_n)`$, we have conditionally on $`\mathcal{T}_n`$:
   

```math
C_n^P - \theta_0 \overset{d}{=} \mu_1(\xi_1^2 - 1) + R, \qquad R := \sum_{k \ge 2} \mu_k(\xi_k^2 - 1),
```

   where $`\xi_k`$ are i.i.d. $`N(0, 1)`$, so $`R`$ is independent of $`\xi_1`$, $`\mathbb{E}[R \mid \mathcal{T}_n] = 0`$, and $`\mathop{\mathrm{Var}}(R \mid \mathcal{T}_n) = 2\sum_{k \ge 2} \mu_k^2 \le \mathop{\mathrm{Var}}(C_n^P \mid \mathcal{T}_n) \le \frac{\varepsilon^2\delta^2}{2}`$. By Chebyshev's inequality,
   

```math
\mathbb{P}(R \ge -\varepsilon\delta \mid \mathcal{T}_n) = 1 - \mathbb{P}(R < -\varepsilon\delta \mid \mathcal{T}_n) \ge 1 - \frac{\mathop{\mathrm{Var}}(R \mid \mathcal{T}_n)}{\varepsilon^2\delta^2} \ge \frac{1}{2}.
```

   By hypothesis, on $`\mathcal{G}_n \subset \widetilde{E}_n \cap A_n`$ we have $`\mu_1 = \mu_{\max}(G_n(\mathcal{T}_n)) \ge \mu_n := \frac{1}{2}\sigma_1\sigma_2\kappa s_n > 0`$. Using conditional independence of $`\xi_1`$ and $`R`$,
   

```math
\mathbb{P}(C_n^P - \theta_0 \ge \delta \mid \mathcal{T}_n) \ge \mathbb{P}\big(\mu_1(\xi_1^2 - 1) \ge (1+\varepsilon)\delta \mid \mathcal{T}_n\big)\,\mathbb{P}(R \ge -\varepsilon\delta \mid \mathcal{T}_n) \ge \frac{1}{2}\mathbb{P}\big(\xi_1^2 \ge u_n\big),
```

   where $`u_n := 1 + \frac{(1+\varepsilon)\delta}{\mu_n} = 1 + \frac{2(1+\varepsilon)\delta}{\sigma_1\sigma_2\kappa s_n} \ge 1`$.

   We recall the elementary Gaussian tail lower bound: for all $`z > 0`$, $`g(z) := \int_z^\infty e^{-x^2/2}\,\mathrm{d}x - \frac{z}{z^2+1} e^{-z^2/2}`$ satisfies $`g(\infty) = 0`$ and $`g'(z) = \frac{-2}{(z^2+1)^2} e^{-z^2/2} < 0`$, so $`g(z) > 0`$. Setting $`z = \sqrt{u_n} \ge 1`$ gives $`\frac{z}{z^2+1} \ge \frac{1}{2z}`$, hence
   

```math
\mathbb{P}(\xi_1^2 \ge u_n) = \sqrt{\frac{2}{\pi}}\int_{\sqrt{u_n}}^\infty e^{-x^2/2}\,\mathrm{d}x \ge \frac{1}{\sqrt{2\pi u_n}} e^{-u_n/2} = \frac{e^{-1/2}}{\sqrt{2\pi u_n}}\exp\!\left(-\frac{(1+\varepsilon)\delta}{\sigma_1\sigma_2\kappa s_n}\right).
```

4. *Conclusion.* Integrating over $`\mathcal{G}_n`$ gives, for all sufficiently large $`n`$,
   

```math
\begin{aligned}
\mathbb{P}(C_n^P - \theta_0 \ge \delta)
&\ge \mathbb{E}\big[\mathbf{1}_{\mathcal{G}_n}\,\mathbb{P}(C_n^P - \theta_0 \ge \delta \mid \mathcal{T}_n)\big]
\\ &\ge \frac{e^{-1/2}}{4\sqrt{2\pi u_n}}\exp\!\left(-n\Lambda s_n - \frac{(1+\varepsilon)\delta}{\sigma_1\sigma_2\kappa s_n} - (\lambda_1 c_1 + \lambda_2 c_2)n^{1/4}\right).
\end{aligned}
```

   Substituting $`s_n = \sqrt{\frac{(1+\varepsilon)\delta}{n\Lambda\sigma_1\sigma_2\kappa}}`$ yields $`n\Lambda s_n + \frac{(1+\varepsilon)\delta}{\sigma_1\sigma_2\kappa s_n} = 2\sqrt{1+\varepsilon}\sqrt{\frac{\Lambda\delta}{\sigma_1\sigma_2\kappa}}\,\sqrt{n}`$. Since $`u_n = O(\sqrt{n})`$, we have $`\frac{\log u_n}{\sqrt{n}} \to 0`$ and $`\frac{n^{1/4}}{\sqrt{n}} \to 0`$, whence
   

```math
\limsup_{n\to\infty} -\frac{1}{\sqrt{n}}\log \mathbb{P}(C_n^P - \theta_0 \ge \delta) \le 2\sqrt{1+\varepsilon}\sqrt{\frac{\Lambda\,\delta}{\sigma_1\sigma_2\kappa}}.
```

   Letting $`\varepsilon \downarrow 0`$ completes the proof. $`\square`$

---

### Proof of Theorem 1

**Proof of Part 1.** Because $`C_n^P`$ is invariant under exchanging $`(X_1, \Pi_1, \lambda_1, \sigma_1) \leftrightarrow (X_2, \Pi_2, \lambda_2, \sigma_2)`$, we may assume without loss of generality that $`\lambda_1 = \lambda_{\min} \le \lambda_2 = \lambda_{\max}`$. Fix $`\rho \in (-1, \frac{\lambda_1}{2\lambda_2} - 1)`$. Since $`\frac{\lambda_1}{2\lambda_2} \le \frac{1}{2}`$, we have $`\rho < -\frac{1}{2}`$, so $`0 < 1+\rho < \frac{1}{2}`$ and $`|\rho| = -\rho > \frac{1}{2}`$. Define

```math
\Delta := \frac{\lambda_1}{2} - \lambda_2(1+\rho) > 0, \qquad B := \frac{\lambda_2}{2} - \frac{\lambda_1\rho}{1+\rho} = \frac{\lambda_2}{2} + \frac{\lambda_1|\rho|}{1+\rho} > \frac{\lambda_1|\rho|}{1+\rho} > 0, \qquad t_* := \frac{\Delta}{2B} > 0.
```

Note that $`t_*`$ equals the expression in Theorem 1(1). We first verify $`\Phi(t_*) > 0`$: since $`\Delta < \frac{\lambda_1}{2}`$, $`B > \frac{\lambda_1|\rho|}{1+\rho}`$, and $`|\rho| > \frac{1}{2}`$,

```math
0 < t_* = \frac{\Delta}{2B} < \frac{\lambda_1/2}{2\lambda_1|\rho|/(1+\rho)} = \frac{1+\rho}{4|\rho|} < \frac{1+\rho}{2}.
```

Because $`\rho > -1`$ and $`t_*^2/(1+\rho) > 0`$, it follows that

```math
(1+\rho) + t_* + \frac{\rho}{1+\rho} t_*^2 > (1+\rho) + t_* - \frac{t_*^2}{1+\rho} = (1+\rho) + t_*\!\left(1 - \frac{t_*}{1+\rho}\right) > 1+\rho > 0,
```

and the denominator $`1 + \frac{t_*}{2(1+\rho)} > 1 > 0`$; thus $`\Phi(t_*) > 0`$.

Now apply Lemma 4 with the breakpoints

```math
p_0 = \frac{1}{2}, \quad p_1 = p_0 + s, \quad p_2 = p_1 + \eta, \quad p_3 = p_2 + \eta, \quad p_4 = p_3 + \eta, \quad p_5 = p_4 + t_* s.
```

Here $`|A| = s`$, $`|B| = \eta`$, $`|C| = t_* s`$, $`|(p_0, p_3]| = s + 2\eta`$ ($`\alpha_1 = 1, c_1 = 2`$), $`|(p_2, p_5]| = t_* s + 2\eta`$ ($`\alpha_2 = t_*, c_2 = 2`$), and $`|(p_3, p_4]| = |(p_1, p_2]| = \eta`$. By Lemma 3(2), on $`\widetilde{E}_n \cap A_n`$ we have $`\mu_{\max}(G_n(\mathcal{T}_n)) \ge \frac{1}{2}\sigma_1\sigma_2 \Phi(t_*) s`$, so Lemma 4 (with $`\Lambda = \lambda_1 + \lambda_2 t_*`$ and $`\kappa = \Phi(t_*)`$) gives

```math
\limsup_{n\to\infty} -\frac{1}{\sqrt{n}}\log \mathbb{P}\big(C_n^P - \theta_0 \ge \delta\big) \;\le\; 2\sqrt{\frac{(\lambda_1 + \lambda_2 t_*)\,\delta}{\sigma_1\sigma_2\,\Phi(t_*)}}.
```

Finally, we compare $`\frac{\lambda_1 + \lambda_2 t_*}{\Phi(t_*)}`$ with $`\frac{\lambda_1}{1+\rho}`$. Since $`\Phi(t_*) > 0`$, $`1+\rho > 0`$, and $`1 + \frac{t_*}{2(1+\rho)} > 0`$, the strict inequality $`\frac{\lambda_1 + \lambda_2 t_*}{\Phi(t_*)} < \frac{\lambda_1}{1+\rho}`$ is equivalent to

```math
(\lambda_1 + \lambda_2 t_*)\!\left((1+\rho) + \frac{t_*}{2}\right) - \lambda_1\!\left((1+\rho) + t_* + \frac{\rho}{1+\rho} t_*^2\right) < 0.
```

Expanding both products explicitly, the constant terms $`\lambda_1(1+\rho)`$ cancel, and the left-hand side equals

```math
\begin{aligned}
\left[\left(\frac{\lambda_1}{2} + \lambda_2(1+\rho) - \lambda_1\right) t_* + \left(\frac{\lambda_2}{2} - \frac{\lambda_1\rho}{1+\rho}\right) t_*^2\right]
&= t_*\big(-\Delta + B t_*\big) = \frac{\Delta}{2B}\!\left(-\Delta + \frac{\Delta}{2}\right) = -\frac{\Delta^2}{4B} < 0.
\end{aligned}
```

Hence $`\frac{\lambda_1 + \lambda_2 t_*}{\sigma_1\sigma_2 \Phi(t_*)} < \frac{\lambda_1}{\sigma_1\sigma_2(1+\rho)} = \frac{\lambda_{\min}}{\varkappa_+}`$, proving Part 1.

**Proof of Part 2.** Fix any $`\rho \in [-1, 1)`$ and set

```math
p_0 = \frac{1}{2}, \quad p_1 = p_0 + s, \quad p_2 = p_1 + \eta, \quad p_3 = p_2 + 2s, \quad p_4 = p_3 + \eta, \quad p_5 = p_4 + s.
```

Here $`|A| = s`$, $`|B| = 2s`$, $`|C| = s`$, $`|(p_0, p_3]| = 3s + \eta`$ ($`\alpha_1 = 3, c_1 = 1`$), $`|(p_2, p_5]| = 3s + \eta`$ ($`\alpha_2 = 3, c_2 = 1`$), and $`|(p_3, p_4]| = |(p_1, p_2]| = \eta`$. By Lemma 3(3), on $`\widetilde{E}_n \cap A_n`$ we have $`\mu_{\max}(G_n(\mathcal{T}_n)) \ge \frac{1-\rho}{8}\sigma_1\sigma_2 s = \frac{1}{2}\sigma_1\sigma_2\kappa s`$ with $`\kappa := \frac{1-\rho}{4} > 0`$. Applying Lemma 4 with $`\Lambda = 3(\lambda_1 + \lambda_2)`$ and $`\kappa = \frac{1-\rho}{4}`$ gives

```math
\limsup_{n\to\infty} -\frac{1}{\sqrt{n}}\log \mathbb{P}\big(C_n^P - \theta_0 \ge \delta\big) \;\le\; 2\sqrt{\frac{3(\lambda_1 + \lambda_2)\,\delta}{\sigma_1\sigma_2 (1-\rho)/4}} = 4\sqrt{\frac{3(\lambda_1 + \lambda_2)\,\delta}{\varkappa_-}}.
```

Since $`\varkappa_- = \sigma_1\sigma_2(1-\rho) \to 2\sigma_1\sigma_2`$ as $`\rho \to -1^+`$, the right-hand side converges to $`2\sqrt{\frac{6(\lambda_1+\lambda_2)\delta}{\sigma_1\sigma_2}} < \infty`$ (and holds directly at $`\rho = -1`$), whereas the conjectured rate $`2\sqrt{\frac{\lambda_{\min}\delta}{\sigma_1\sigma_2(1+\rho)}} \to +\infty`$ as $`\rho \to -1^+`$. This completes the proof of Theorem 1 and disproves Conjecture `conj:speed`. $`\square`$

---

## 4. Remarks and Edge-Case Checks

1. **Lower-tail symmetry ($`\rho > 0`$):** Replacing $`X_2`$ by $`-X_2`$ maps $`(C_n^P, \theta_0, \rho) \mapsto (-C_n^P, -\theta_0, -\rho)`$. Therefore, for every $`\rho \in \left(1 - \frac{\lambda_{\min}}{2\lambda_{\max}}, 1\right)`$ (e.g., $`\rho > \frac{1}{2}`$ when $`\lambda_1 = \lambda_2`$), the lower tail $`\mathbb{P}(C_n^P - \theta_0 \le -\delta)`$ strictly beats the one-gap lower-tail rate $`2\sqrt{\lambda_{\min}\delta/\varkappa_-}`$, and remains bounded in rate as $`\rho \to 1^-`$.
2. **Degeneracy at $`|\rho| = 1`$:** In arXiv:2612.07201, Corollary 5.2 (`cor:degenerate`) requires $`|\rho| < 1`$ because the one-gap eigenvalue bound $`\frac{\varkappa_+}{2}|W|`$ vanishes at $`\rho = -1`$ (and $`\frac{\varkappa_-}{2}|W|`$ vanishes at $`\rho = 1`$). Lemma 3(3) shows that even at $`\rho = -1`$, two overlapping gaps produce a strictly positive eigenvalue $`\mu_{\max} \ge \frac{1}{4}\sigma_1\sigma_2 s`$, so $`\mathbb{E}[e^{\theta n C_n^P}] = +\infty`$ for every $`\theta > 0`$ and $`n`$ sufficiently large (and symmetrically for $`\theta < 0`$ at $`\rho = +1`$).
3. **Edge cases in grid realizations:** Because all intervals $`I_i, J_j`$ and $`W_1, W_2, U_1, U_2, A, B, C`$ are half-open of the form $`(u, v]`$, the endpoint inequalities $`\tau_1^- \le p_0 < p_1 < \tau_2^- \le p_2 < p_3 < \tau_1^+ \le p_4 < p_5 < \tau_2^+`$ hold **deterministically** on $`\widetilde{E}_n \cap A_n`$, even if an observation point coincides with $`p_0, p_4, p_5 \in \Pi_1`$ or $`p_0, p_1, p_2 \in \Pi_2`$ (while $`p_5 \in \Pi_2`$ is excluded by $`W_2 = (p_2, p_5]`$, and these coincidences also occur with probability zero under homogeneous Poisson processes). Likewise, Lemma 1(2) and Lemma 2 handle the boundary points $`\{0, 1\} \subset \Pi_k`$ and degenerate containment $`I_i \subset J_j`$ exactly.
4. **Sharpness of these estimates.** Using the full 4-dimensional subspace $`(A, C)`$ (whose characteristic polynomial factors explicitly via $`y = 2\mu - \frac{(1-\rho^2)ac}{2\mu}`$) or three-gap configurations $`(J_L, I_*, J_R)`$ improves the numerical constant strictly below the explicit bounds of Theorem 1 inside $`(-1, \rho_c)`$, while numerical evidence across multi-gap configurations suggests that $`\rho_c = \frac{\lambda_{\min}}{2\lambda_{\max}} - 1`$ may be the exact critical threshold below which the one-gap mechanism breaks down. This argument leaves the exact rate undetermined. A subsequent [preprint by Zixuan He, Theorem 2](https://worldresearchstate.com/research/papers/WRS-P007292/v/1/paper.pdf#page=5), claims the full rate for $`\lvert\rho\rvert\lt1`$.
