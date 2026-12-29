# Independent Review and Prior-Art Audit: Djellout–Yang’s Exact $`\sqrt{n}`$-Speed LDP Conjecture (`arXiv:2612.07201`, Conjecture 5.4)

**Verdict:** Passed independent internal mathematical review and prior-resolution audit (8 December 2026).

**Scope.** Hacene Djellout and Sen Yang’s Conjecture 5.4 (`conj:speed`) in *Moderate Deviations and the One-Gap Phenomenon for the Hayashi-Yoshida Estimator under Poisson Sampling* ([arXiv:2612.07201v1](https://arxiv.org/pdf/2612.07201v1#page=10)) predicts that for constant-coefficient correlated Brownian motions with $`\sigma_1, \sigma_2 \gt 0`$, $`\lvert\rho\rvert \lt 1`$, and independent homogeneous Poisson grids of intensities $`n\lambda_1, n\lambda_2`$ on $`[0,1]`$, the upper tail satisfies $`\lim_{n\to\infty}-\frac{1}{\sqrt{n}}\log\mathbb{P}(C_n^P-\theta_0\ge\delta)=2\sqrt{\lambda_{\min}\delta/\varkappa_+}`$ for every $`\delta \gt 0`$. The [written disproof](PROOF.md) refutes this conjecture unconditionally across the entire negative-correlation regime $`\rho \in (-1, \frac{\lambda_{\min}}{2\lambda_{\max}}-1)`$ and proves that the true $`\sqrt{n}`$-rate remains uniformly bounded as $`\rho \to -1^+`$ (and finite at $`\rho = -1`$), whereas the conjectured rate diverges to $`+\infty`$.

## Primary-source match

Checked verbatim against `HY_B_poisson.tex` of [arXiv:2612.07201v1](https://arxiv.org/abs/2612.07201) (4 December 2026, sole version as of 8 December 2026):

- **Numbering and text:** Confirmed Section 5 sequence Proposition 5.1 (`prop:biggap`), Corollary 5.2 (`cor:degenerate`), Example 5.3 (`ex:crossover`), and **Conjecture 5.4** (`conj:speed`), and Section 4 equations (4.1)–(4.4).
- **Conventions:** Time horizon $`[0,1]`$, half-open sampling intervals $`I_i=(\tau_{i-1}^{(1)},\tau_i^{(1)}]`$ and $`J_j=(\tau_{j-1}^{(2)},\tau_j^{(2)}]`$, overlap indicator $`\mathbf{1}_{\{I_i\cap J_j\ne\varnothing\}}`$, constant volatilities $`\sigma_1,\sigma_2\gt0`$, full correlation range $`\lvert\rho\rvert\lt1`$, and parameters $`\theta_0=\sigma_1\sigma_2\rho`$, $`\lambda_{\min}=\min(\lambda_1,\lambda_2)`$, $`\varkappa_\pm=\sigma_1\sigma_2(1\pm\rho)`$ all match verbatim.

## Line-by-line mathematical audit

An independent AI reviewer audited all four lemmas and both parts of Theorem 1 in [PROOF.md](PROOF.md):

1. **Lemma 1 (Quadratic form and conditional variance bound):** Verified symmetric representation $`C_n^P = \boldsymbol{\zeta}^{\mathsf T} G_n(\mathcal{T}_n)\boldsymbol{\zeta}`$ (including $`\rho = -1`$), $`\mathop{\mathrm{tr}}(G_n)=\theta_0`$, $`\mathop{\mathrm{Var}}(C_n^P\mid\mathcal{T}_n)=2\|G_n\|_F^2`$, Isserlis–Wick re-indexing, boundary identity $`\hat{J}(I_i) = (\max(\Pi_2\cap[0,u_i]), \min(\Pi_2\cap[v_i,1])]`$ across all degenerate/shared-endpoint cases, and the integral variance bound.
2. **Lemma 2 (Conditional variance given two empty windows):** Verified preservation of independence and restricted Poisson laws given $`\widetilde{E}_n`$, piecewise bounds for $`R_k(x)`$ and $`L_k(x)`$, Tonelli splitting on $`R_1(t) \lessgtr (a_2-t)/2`$, and every coefficient of the explicit $`O(n^{-1})`$ bound.
3. **Lemma 3 (Two-gap quadratic form identity and eigenvalue lower bounds):** Verified deterministic endpoint chain $`\tau_1^- \le p_0 \lt p_1 \lt \tau_2^- \le p_2 \lt p_3 \lt \tau_1^+ \le p_4 \lt p_5 \lt \tau_2^+`$, confirmed zero boundary leakage from straddling intervals across $`p_0, p_1, p_4, p_5`$ via buffer zones $`(p_1, p_2]`$ and $`(p_3, p_4]`$, and verified both Rayleigh-quotient bounds (including $`\rho = -1`$).
4. **Lemma 4 & Theorem 1 (Poisson cost, Gaussian tail, and optimization):** Verified that $`\mathbb{P}(\widetilde{E}_n) = \exp(-n\lambda_1\lvert W_1\rvert - n\lambda_2\lvert W_2\rvert)`$ properly double-counts the overlap $`B = W_1 \cap W_2`$ with weight $`\lambda_1 + \lambda_2`$, verified independence of $`\widetilde{E}_n`$ and $`A_n`$, Markov and Chebyshev bounds on the zero-mean remainder $`R`$, the Gaussian tail derivative $`g'(z) = \frac{-2}{(z^2+1)^2}e^{-z^2/2} \lt 0`$, and every algebraic inequality in Theorem 1(1)–(2).

## Computational verification and independent cross-checks

- **Repository verifier ([verify.py](verify.py)):** Inspected for non-circularity and executed (`python3 results/djellout-yang-hayashi-yoshida-ldp/verify.py`): exit code 0 in 29s. Verifies 9 exact rational Mechanism 1 cases + Mechanism 2 exact checks, raw unrefined matrix eigenvalues and Rayleigh quotients across 55 grids (including boundary coincidences and $`\rho = -1`$), Monte Carlo verification of Lemma 2, Gaussian tail bounds on $`[1, 500]`$, and direct raw-process unbiased Radon–Nikodym importance sampling at $`n = 1000`$ and $`n = 3000`$ ($`\rho = -0.98`$).
- **Independent reviewer cross-check script:** Written from scratch to test brute-force $`\Sigma H`$ construction on degenerate/nested/boundary grids, extreme rational sweeps ($`\lambda_1/\lambda_2 \in \{1/100, 100/1\}`$, $`\rho = -1/2 - 10^{-6}`$, $`\rho = -1 + 10^{-6}`$), four adversarial Lemma 2 Monte Carlo configurations, and independent unbiased raw-process importance sampling for Mechanism 1 at $`n = 4000, \rho = -0.85`$ (giving $`-\frac{1}{\sqrt{n}}\log\widehat{P}_{\mathrm{lb}} = 4.9631 \lt 5.0897 \lt 5.1640`$). All checks passed.

## Prior-resolution audit

Checked on 8 December 2026 across:
- This repository (`origin/main` and `origin/research`): 0 matches.
- arXiv API, DataCite, Zenodo, and Semantic Scholar: only `arXiv:2612.07201v1` and the authors’ same-day companion paper `arXiv:2612.07185` (even-odd designs).
- HexagonMath, Palomar Registry, `openai/math`, global GitHub code search (`2612.07201`, `Djellout`, `Hayashi-Yoshida`), Omega Institute, `open-math-agents`, `formal-conjectures`, `PrincipiaMathOrg/math-solutions`, `TheJustinSunPrize/awards`, `kolinhuang0427/open-math-results`, `FlareZ123/sniper`, `6/clank-lab`, and `Toolbloxindex/solved-problems`: 0 prior resolutions.

## Coordination

Tracking issue: [#1288](https://github.com/1337isnot1337/solved-conjectures/issues/1288).
