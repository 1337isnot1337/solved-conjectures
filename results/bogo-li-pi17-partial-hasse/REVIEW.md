# Independent Review and Prior-Art Audit: Bogo–Li’s Self-Reciprocity Conjecture for Partial Hasse Polynomials of $`\Pi_{17}`$ (`arXiv:2601.16944`)

**Verdict:** Passed independent internal mathematical review and prior-resolution audit (8 December 2026).

**Scope.** Gabriele Bogo and Yingkun Li (*Atkin polynomials for families of abelian varieties with real multiplication*, [arXiv:2601.16944](https://arxiv.org/abs/2601.16944), Introduction and Section 5.3) conjectured that for $`j \in \{1, 2\}`$ and every prime $`p \neq 2, 17`$, the partial Hasse polynomials of the double cover $`\Pi_{17}`$ of the Teichmüller curve $`W_{17}`$ satisfy $`\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J) = \mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J^{-1}) \cdot J^{n_{\mathfrak{p}, j}}`$. The [written proof](PROOF.md) establishes this completely for all $`p \neq 2, 17`$, all prime ideals $`\mathfrak{p} \mid p`$, and both $`j \in \{1, 2\}`$ (Theorem 1), and proves a genuinely new refinement (Theorem 2): at $`p = 31327 = \mathfrak{p}_1 \mathfrak{p}_2`$, $`h_{\mathfrak{p}_1, 2}(J)`$ has exact double roots at both apparent-singularity zeros $`J = 5839, 1631`$ of $`L_2`$ ($`\deg(\mathrm{ph}_{\mathfrak{p}_1, 2}^{\Pi_{17}}) = 15661`$), while modulo $`\mathfrak{p}_2`$ all roots are simple ($`\deg(\mathrm{ph}_{\mathfrak{p}_2, 2}^{\Pi_{17}}) = 15663`$), showing that the reduced degree $`n_{\mathfrak{p}, 2}`$ genuinely depends on $`\mathfrak{p} \mid p`$.

## Primary-source match

Checked verbatim against `Atkin5b.tex` of [arXiv:2601.16944](https://arxiv.org/abs/2601.16944):

- Verified verbatim match of the conjecture statement, monic squarefree definition of $`\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J)`$, explicit genus-two curve `eq:W17`, parameter $`J = t^{-1}`$, and Section 3.4 (Proof of Theorem 1) / Section 5.3 statements.

## Line-by-line mathematical audit

An independent AI reviewer audited every lemma, proposition, and theorem in [PROOF.md](PROOF.md) across two review passes (requiring and verifying fixes for the characteristic-$`p`$ squarefree radical formulation in Theorem 1(2) where $`\deg h_{\mathfrak{p}, j} \ge p`$, the Section 3.4 citation, and explicit prior-work disclosure):

1. **Lemmas 1–2 (Discriminant, nodal cusp fibers, and Cartier–Manin scaling symmetry):** Verified exact factorization $`\mathop{\mathrm{Disc}}_X(f(X,t)) = u\cdot t^5(t-1)^4(t-t_1)^3(t-t_1^{-1})^3`$ with $`\mathop{\mathrm{Nm}}(u) = -2^{37}\cdot 17^{20}`$, pairwise distinctness of all five cusps mod $`\mathfrak{p} \nmid 34`$, nodality of all four finite cusp fibers, scaling identity $`f(tX,t)=t^5 f(X,t^{-1})`$, and nonvanishing cusp determinant $`\det M(t_c) \neq 0 \pmod{\mathfrak{p}}`$ for all $`p \neq 2, 17`$.
2. **Lemmas 3–4 & Proposition 5 (Exact Gauss–Manin eigenbundles):** Verified exact Picard–Fuchs identities $`L_1(\eta_0) = d(Q_1/Y^3)`$ and $`L_2(\eta_1) = d(Q_2/Y^3)`$ in $`\mathcal{O}_{17}[2^{-1}][t, X]`$, irreducibility and non-isomorphism of $`\mathcal{V}_0, \mathcal{V}_1`$ over $`\overline{K}(t)`$, Schur’s lemma identification of $`(\eta_0, \eta_1)`$ as the exact $`\mathcal{O}_{17}`$-eigendifferentials over $`\mathcal{Y}_{\mathcal{O}_{17}[34^{-1}]}`$ and every reduction $`\mathcal{Y}_{\bar{\mathfrak{p}}}`$, and exact diagonal (split) / anti-diagonal (inert) Cartier–Manin structure.
3. **Theorem 1 & Theorem 2:** Verified exact radical self-reciprocity $`\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}} = \mathop{\mathrm{rad}}(h_{\mathfrak{p}, j})`$ with sign $`+1`$ (since $`0, 1 \notin S_{\mathfrak{p}, j}`$), transfer to $`\mathrm{no}, \mathrm{sp}, \mathrm{ss}`$, Lemma 6 mod-$`\mathfrak{p}`$ Picard–Fuchs ODEs for $`p \ge 5`$, and exact multiplicity-2 certification at $`p = 31327`$ (where $`\deg h_{\mathfrak{p}, 2} = 15663 \lt 31327 = p`$, ruling out multiplicity-$`p`$ roots).

## Computational verification and independent cross-checks

- **Repository verifier ([verify.py](verify.py)):** Inspected for non-circularity and executed (`python3 results/bogo-li-pi17-partial-hasse/verify.py`): exit code 0 in 42.4s. Checks exact discriminant/cusps over $`\mathbb{Q}(\sqrt{17})`$, both Picard–Fuchs identities symbolically in $`\mathcal{O}_{17}[2^{-1}][t, X]`$, raw Cartier–Manin matrices for all 15 primes $`p \in [3, 59] \setminus \{17\}`$, and direct binary-power certification at $`p = 31327`$.
- **Independent reviewer cross-check script:** Written from scratch in pure Python; independently reproduced every discriminant factor, norm, Picard–Fuchs operator, $`p \in \{3, 5, 7, 13\}`$ Cartier–Manin matrix, and exact double-root certification at $`p = 31327`$ ($`t = 5839, 1631`$ at $`\mathfrak{p}_1`$, nonvanishing over $`\mathbb{F}_{31327^2}`$ at $`\mathfrak{p}_2`$). All checks passed.

## Prior-resolution audit

Checked on 8 December 2026 across all required venues:
- This repository (`origin/main` and `origin/research`), DataCite/Zenodo, HexagonMath, Palomar Registry, `openai/math`, global GitHub code search, Omega Institute, `formal-conjectures`, `PrincipiaMathOrg/math-solutions`, `TheJustinSunPrize/awards`, `kolinhuang0427/open-math-results`, `FlareZ123/sniper`, `6/clank-lab`, and `Toolbloxindex/solved-problems`: 0 prior complete proofs.
- **`lefttosolve2/open-math-agents` (PRs #96290 / #96322, 30 November 2026; review issues #182443 and #200365):** Directly inspected both Lean files. PR #96322 leaves every arithmetic hypothesis (`p.Prime`, `p ≠ 2`, `p ≠ 17`, `[CharP K p]`, `α ^ 2 = α + 4`) unused, formalizing only the elementary $`s \leftrightarrow t`$ monomial symmetry of the homogenized quintic while omitting discriminant/cusp non-vanishing and the entire Gauss–Manin/RM/Cartier–Manin bridge (already flagged as mis-stated in issue #200365). Moreover, its informal docstring bridge identifying the monic Cartier–Manin entry with the squarefree partial Hasse polynomial $`\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}`$ via the Section 5.3 degree formula $`d_{p, j}`$ is refuted at $`p = 31327, \mathfrak{p}_1, j = 2`$ by Theorem 2 here. The present work is therefore the first complete mathematical proof of the conjecture and discloses PR #96322 explicitly.

## Coordination

Tracking issue: [#1294](https://github.com/1337isnot1337/solved-conjectures/issues/1294).
