# Independent Review and Prior-Art Audit: Micheli–Papikian’s Drinfeld Isogeny Stabilization Conjecture (`arXiv:2604.17080`, Conjecture 3.10)

**Verdict:** Passed independent internal mathematical review and prior-resolution audit (8 December 2026).

**Scope.** Conjecture 3.10 (`conj:emax-bound`) of Giacomo Micheli and Mihran Papikian in *Stabilization of isogeny spaces between supersingular Drinfeld modules* ([arXiv:2604.17080v2](https://arxiv.org/abs/2604.17080)) asserts that for every rank $`r \ge 2`$, every prime $`\mathfrak{p} \triangleleft \mathbb{F}_q[T]`$ of degree $`d \ge 1`$, and every supersingular isogeny lattice $`\Lambda = \mathop{\mathrm{Hom}}(\phi, \psi)`$ (or maximal $`A`$-order in the division algebra $`D`$), the largest successive-minimum $`\tau`$-degree satisfies $`e_{\max}(\Lambda) \le (r-1)d`$. The [written proof](PROOF.md) proves this in full generality across all $`r \ge 2`$, all $`q`$ (including wild characteristic $`\mathop{\mathrm{char}}(\mathbb{F}_q) \mid r`$), and all primes $`\mathfrak{p}`$, establishing exact ultrametric duality for both left ideals of maximal $`A`$-orders (Theorem A) and Drinfeld module bimodules (Theorem B), together with sharp stabilization (Corollary 1) and the Riemann–Roch functional equation for Mornev’s vector bundles (Corollary 2).

## Primary-source match

Checked verbatim against `SDM_June25.tex` of [arXiv:2604.17080v2](https://arxiv.org/abs/2604.17080):

- Confirmed exact statement and numbering of Conjecture 3.10 (`conj:emax-bound`), Theorem 3.17 (`thm:main-stabilization`), Theorem 1.2 / Theorem 5.5 ($`r=2`$), Proposition 4.9 / Corollary 4.10 (Mornev’s vector bundles), and worked Example 6.7.
- Confirmed exact conventions for $`\tau`$-degree, valuation $`w = -r^{-1}\deg_\tau`$, normalized successive minima $`e_1 \le \cdots \le e_{r^2}`$, and all-characteristic scope.

## Line-by-line mathematical audit

An independent AI reviewer checked every lemma, theorem, sign, valuation, and edge case in [PROOF.md](PROOF.md) across two review passes (catching and verifying the fix of one blocking local-index argument in Lemma 3 Cases 1–2, replacing a prime-cardinality argument over $`\mathbb{F}_q[T]`$ with the exact $`\mathfrak{p}`$-annihilator argument from $`\mathfrak{p}\Lambda' \subseteq N \subseteq \Lambda'`, plus seven minor editorial refinements):

1. **Lemma 1 (Local reduced trace and duals of ideal powers):** Verified cyclic presentation $`\mathcal{D} = \bigoplus_{j=0}^{r-1} L\pi^j`$, nondegeneracy of reduced trace and exact formula $`(\mathfrak{P}_{\mathcal{D}}^m)^\# = \mathfrak{P}_{\mathcal{D}}^{-(r-1)-m}`$ in every characteristic (including wild characteristic $`p \mid r`$, where separability of the finite residue-field extension $`\mathbb{F}_{Q^r}/\mathbb{F}_Q`$ avoids any wild-ramification defect).
2. **Lemma 2 (Ultrametric norm-orthogonality and duality):** Verified exact duality of successive minima under nondegenerate pairings over $`F_\infty = \mathbb{F}_q((1/T))`$, sign conventions, and ceiling inequalities.
3. **Theorem A (Left ideals of maximal $`A`$-orders):** Verified local computations at unramified $`\mathfrak{q} \neq \mathfrak{p}`$ and at $`\mathfrak{p}`$ (with Hasse reciprocity + Albert–Brauer–Hasse–Noether giving exact denominator $`r`$ at $`\mathfrak{p}`$), global norm identity $`\mathop{\mathrm{Nr}}(I^\#) = \mathfrak{p}^{-(r-1)}\mathop{\mathrm{Nr}}(I)^{-1}`$, duality $`e_k(I) + e_{r^2+1-k}(I^\#) = (r-1)d`$, and equality criterion $`e_{\max}(\Lambda) = (r-1)d \iff \mathfrak{P}_\Lambda`$ principal.
4. **Lemma 3 & Theorem B (Drinfeld module bimodules):** Verified normalization $`\phi_{\mathfrak{p}} = \psi_{\mathfrak{p}} = \tau^{rd}`$, exact index $`[\Lambda' : N] = q^{rd}`$, Tate-module self-duality at $`\mathfrak{q} \neq \mathfrak{p}`$ with $`(\Lambda'/N)\otimes_A \widehat{A}_{\mathfrak{q}} = 0`$ (via $`\mathfrak{p}\Lambda' \subseteq N`$), local equality at $`\mathfrak{q} = \mathfrak{p}`$ using separable isogenies $`f_0, g_0`$ and $`\Lambda'/N \xrightarrow{\sim} \widehat{\Lambda}'_{\mathfrak{p}}/\widehat{N}_{\mathfrak{p}}`$, global duality $`e_k(\mathop{\mathrm{Hom}}(\phi,\psi)) + e_{r^2+1-k}(\mathop{\mathrm{Hom}}(\psi,\phi^{(q^{-d})})) = (r-1)d`$, and Corollaries 1–2.

## Computational verification and independent cross-checks

- **Repository verifier ([verify.py](verify.py)):** Inspected for non-circularity and executed (`python3 results/micheli-papikian-drinfeld-isogeny-stabilization/verify.py`): exit code 0 in 8.6s. Verifies 223 Drinfeld module isogeny lattices (including all 10 supersingular classes and all 100 $`\mathop{\mathrm{Hom}}`$ pairs of Micheli–Papikian Example 6.7, wild-characteristic non-prime $`q=4, r=2, d=3`$, and higher ranks $`r=3, 4`$) and 12 cyclic division algebra lattices over $`\mathbb{F}_q(T)`$.
- **Independent reviewer cross-check script:** Written from scratch to test Lemma 1 directly in wild characteristic ($`Q \in \{2,3,4\}`$, $`r \in \{2,3,4\}`$), exhaustive non-$`\mathbb{F}_{\mathfrak{p}}`$-rational supersingular modules including $`q=2, r=4, d=2`$ over $`\mathbb{F}_{2^8}^3`$ (exhibiting non-palindromic SMBs satisfying exact twisted duality) and $`q=4, r=2, d=3`$, and direct unimodularity $`\det(B(u_i, \mathfrak{p}^{-1}\tau^d w_j)) \in \mathbb{F}_p^\times`$ of the Lemma 3 pairing via exact reduced trace. All checks passed.

## Prior-resolution audit

Checked on 8 December 2026 across:
- This repository (`origin/main` and `origin/research`): 0 matches.
- arXiv, DataCite/Zenodo, and citing literature: checked Veselinov ([arXiv:2608.29812](https://arxiv.org/abs/2608.29812), studies a different rank-2 completeness number conjecture) and Giannoni–Micheli–Papikian ([arXiv:2609.01484](https://arxiv.org/abs/2609.01484), September 2026, still cites Conjecture 3.10 as open for $`r \ge 3`$).
- `lefttosolve2/open-math-agents`: confirmed that its entries for `2604.17080` only formalized the source paper’s already-proved Lemma 3.8, Corollary 3.9, and Proposition 3.19, not Conjecture 3.10.
- HexagonMath, Palomar Registry, `openai/math`, global GitHub code search (`2604.17080`, `Micheli Papikian`), Omega Institute, `formal-conjectures`, `PrincipiaMathOrg/math-solutions`, `TheJustinSunPrize/awards`, `kolinhuang0427/open-math-results`, `FlareZ123/sniper`, `6/clank-lab`, and `Toolbloxindex/solved-problems`: 0 prior resolutions of Conjecture 3.10.

## Coordination

Tracking issue: [#1292](https://github.com/1337isnot1337/solved-conjectures/issues/1292).
