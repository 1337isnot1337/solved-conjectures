# Independent Review and Prior-Art Audit: Parashar’s Regular Constituent Conjecture (`arXiv:2611.35876`, Conjecture 1.3)

**Verdict:** Passed independent internal mathematical review and prior-resolution audit (8 December 2026).

**Scope.** Ankita Parashar’s Conjecture 1.3 in *Structure of principal series representations of* $`\mathrm{GL}_3(\mathcal{O}_2)`$ ([arXiv:2611.35876](https://arxiv.org/abs/2611.35876)) asserts that for every $`n\ge2`$, every $`\ell\ge2`$, and every character $`\chi`$ of the diagonal torus $`T(\mathcal{O}_\ell)`$, the principal series representation $`I(\chi)=\mathop{\mathrm{Ind}}_B^{\mathrm{GL}_n(\mathcal{O}_\ell)}(\chi)`$ contains a unique irreducible regular constituent, occurring with multiplicity one. The [written proof](PROOF.md) establishes this for every finite commutative local principal ideal ring $`\mathcal{O}_\ell`$ of length $`\ell\ge2`$ (equal, unramified mixed, and arbitrarily ramified mixed characteristic, including $`p=2`$ and $`q=2`$), and gives the closed-form dimension of the unique regular constituent.

## Primary-source match

Checked verbatim against the arXiv LaTeX source `Submission-arXiv.tex` of [arXiv:2611.35876](https://arxiv.org/abs/2611.35876):

- **Conjecture 1.3** (Section 1, following Theorem 1.1 and Corollary 1.2): exact match in statement, quantifiers ($`n\ge2`$, $`\ell\ge2`$, arbitrary character $`\chi`$ of $`T`$), Borel convention $`B=TU`$, inflation $`B\twoheadrightarrow B/U\cong T`$, and principal series definition $`I(\chi)=\mathop{\mathrm{Ind}}_B^{\mathrm{GL}_n(\mathcal{O}_\ell)}(\chi)`$.
- **Definition 2.1** (regular representations via regular orbits of $`M_n(\mathbb{F}_q)`$ under conjugation, parameterized via the trace pairing on the abelian congruence kernel $`N=K_\ell^{\ell-1}`$): exact match in pairing and conjugation conventions, independent of the choice of non-trivial additive character $`\bar\psi`$.
- **Consistency with known cases:** matches Casselman (1973, Theorem 1.1 of Parashar) for $`n=2`$ and all $`\ell\ge2`$, and Parashar’s Theorem B and Corollary 6.9 (`\label{cor:regdim}`) for $`n=3, \ell=2`$.

## Line-by-line mathematical audit

An independent AI reviewer checked every lemma, proposition, index, sign, edge case, and quantifier in [PROOF.md](PROOF.md):

1. **Preliminaries and Pontryagin duality (Lemmas 1–2):** Verified ring structure, surjectivity of congruence reductions on $`\mathrm{GL}_n`$ and $`B`$, parameter bounds $`m=\lfloor\ell/2\rfloor\ge1`$, $`r=\lceil\ell/2\rceil\ge m`$, $`2r\ge\ell`$, injectivity of $`\gamma\mapsto\psi_\gamma`$ even over non-prime residue fields $`\mathbb{F}_{p^f}`$, left-action convention $`\psi_\gamma^g=\psi_{\pi_m(g)\gamma\pi_m(g)^{-1}}`$, and exact splitting $`V=V_{\mathrm{reg}}\oplus V_{\mathrm{non\text{-}reg}}`$.
2. **Matrix and Lie-algebra rigidity (Lemmas 3–4):** Checked entry-by-entry induction for $`\beta x=xM`$ and $`[X,\beta]\in\mathfrak{b}`$ over arbitrary commutative rings with unity (including rings with zero divisors and repeated diagonal entries $`c_i`$, with zero divisions). Checked cyclic-vector determinant $`\det(P)=(-1)^{\binom{n}{2}}`$, centralizer equality $`C_{M_n(\mathcal{O}_m)}(\beta)=\mathcal{O}_m[\beta]`$, and nilpotent-kernel lifting $`\pi_m(A^\times)=\mathcal{O}_m[\beta]^\times`$.
3. **Exact regular dimension (Propositions 5–6):** Checked $`B(\mathbb{F}_q)`$-transitivity on $`\mathcal{U}_{\mathrm{reg}}(\bar c_1,\ldots,\bar c_n)`$, stabilizer $`\mathbb{F}_q[\bar\beta]^\times`$, Mackey restriction of $`I(\chi)`$ to $`N=K_\ell^{\ell-1}`$, and exact count $`\dim I(\chi)_{\mathrm{reg}}=q^{(\ell-2)\binom{n}{2}}\lvert\mathrm{GL}_n(\mathbb{F}_q)\rvert/\lvert\mathbb{F}_q[\bar\beta]^\times\rvert`$.
4. **Clifford construction and irreducibility (Lemma 7, Propositions 8–9):** Checked subgroup structure $`H=(I_G(\psi_\beta)\cap B)K^+`$, intersection compatibility on $`B\cap K^+`$, and multiplicativity of $`\mu_\chi`$ in both even and odd $`\ell`$. Checked the characteristic-free commutator identity $`p^{-1}k^{-1}pk=I_n+\varpi^{2m}(YX-XY)`$ (valid for all $`m\ge1`$ including $`p=2`$ since $`3m\ge2m+1=\ell`$), stabilizer equality $`\mathop{\mathrm{Stab}}_K(\mu_\chi|_P)=P`$, irreducibility of $`\eta_\chi`$ and $`\rho_\chi=\mathop{\mathrm{Ind}}_H^G(\mu_\chi)`$, embedding $`\rho_\chi\hookrightarrow I(\chi)_{\mathrm{reg}}`$, exact index matching $`[G:H]=\dim I(\chi)_{\mathrm{reg}}`$, and CRT dimension formula.

## Computational verification and independent cross-checks

- **Repository verifier ([verify.py](verify.py)):** Inspected end-to-end for non-circularity (regularity and the central idempotent $`e_{\mathrm{reg}}`$ are built directly from Definition 2.1 in exact integer and $`\mathbb{Z}[\zeta_N]`$ arithmetic, never assuming any proof step). Executed independently from the repository root (`python3 results/parashar-gln-regular-principal-series/verify.py`): exit code 0, all 19 group families across $`n\in\{2,3,4\}`$, $`\ell\in\{2,3,4,5\}`$, $`q\in\{2,3,4\}`$ (equal, unramified mixed, and ramified mixed characteristic) passed with 0 errors.
- **Independent reviewer cross-check script:** Written from scratch by the reviewer to test Lemma 3 exhaustively over $`M_2(\mathbb{Z}/4\mathbb{Z})`$ (1,024 solutions), Proposition 5 exhaustively over all diagonal tuples of $`\mathrm{GL}_3(\mathbb{F}_2)`$ and $`\mathrm{GL}_3(\mathbb{F}_3)`$, full $`H\times H`$ homomorphism checks on $`\mathrm{GL}_2(\mathbb{Z}/9\mathbb{Z})`$, and exhaustive odd-level $`\ell=3`$ stabilizer verification $`\mathop{\mathrm{Stab}}_K(\mu_\chi|_P)=P`$ (512 cosets each) on $`\mathrm{GL}_3(\mathbb{Z}/8\mathbb{Z})`$, $`\mathrm{GL}_3(\mathbb{Z}_2[\sqrt{2}]/(\varpi^3))`$, $`\mathrm{GL}_3(\mathbb{F}_2[t]/(t^3))`$, and $`\mathrm{GL}_2(\mathbb{Z}/27\mathbb{Z})`$. All checks passed.

## Prior-resolution audit

Checked on 8 December 2026 across:
- This repository (`origin/main` and `origin/research`): 0 matches.
- DataCite (Zenodo, figshare, ResearchGate, arXiv): 0 resolution hits for `2611.35876` or Parashar’s regular constituent conjecture.
- HexagonMath, Palomar Registry, and `openai/math`: 0 matches.
- GitHub global code search (`2611.35876`, `Parashar principal series regular`) and open-math trackers (Omega Institute, `open-math-agents`, `formal-conjectures`, `PrincipiaMathOrg/math-solutions`, `TheJustinSunPrize/awards`, `kolinhuang0427/open-math-results`, `FlareZ123/sniper`, `6/clank-lab`, `Toolbloxindex/solved-problems`): 0 prior resolutions.
- Literature search: checked Dagar ([arXiv:2610.15762](https://arxiv.org/abs/2610.15762), Oct 2026), which studies irreducibility criteria and multiplicity-freeness for $`\mathrm{GL}_3(\mathcal{O}_\ell)`$ under maximal relative conductor conditions and does not address Conjecture 1.3; and earlier work of Casselman (1973), Hill (1995), Campbell–Nevins (2009/2010), Onn–Singla (2014), Stasinski–Stevens (2017), Krakovski–Onn–Singla (2018), and Gupta–Singla (2025).

No prior resolution of Conjecture 1.3 was found.

## Coordination

Tracking issue: [#1287](https://github.com/1337isnot1337/solved-conjectures/issues/1287).
