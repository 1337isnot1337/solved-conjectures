# Independent Review and Prior-Art Audit: Ferroni–Higashitani’s Edge-Polytope Ehrhart Positivity Conjecture (`arXiv:2307.10852`, Conjecture 4.9(i))

**Verdict:** Passed independent internal mathematical review and prior-resolution audit (8 December 2026).

**Scope.** Conjecture 4.9(i) of Luis Ferroni and Akihiro Higashitani in *Examples and counterexamples in Ehrhart theory* ([arXiv:2307.10852v4](https://arxiv.org/abs/2307.10852), August 2024; *EMS Surveys in Mathematical Sciences*, 2024, [DOI 10.4171/EMSS/86](https://doi.org/10.4171/EMSS/86); identical in v3, September 2023) asks whether the edge polytope $`P_G = \mathop{\mathrm{conv}}\{e_u + e_v : \{u, v\} \in E(G)\}`$ of every graph $`G`$ is Ehrhart positive. The [written disproof](PROOF.md) refutes Conjecture 4.9(i) via two explicit infinite families of finite simple graphs—disconnected $`4K_a`$ ($`a \ge 14`$) and **connected simple** $`G_{\mathrm{conn}}(4, a)`$ ($`a \ge 15`$)—all having strictly negative linear Ehrhart coefficient $`[t^1]E_{P_G}(t) = -\frac{1}{16}a^2 + O(a^{3/2}) \to -\infty`$. The review on 8 December covered part (i). [Nistal’s 12 December paper](https://aixiv.online/pdf/2612.04104v2#page=1) reports a counterexample to part (ii) for symmetric edge polytopes and cites the present disproof of part (i).

## Primary-source match and lattice conventions

Checked verbatim against `main.tex` of `arXiv:2307.10852v4` (and confirmed identical to `v3` and the published EMS Surveys version):

- **Statement & definitions:** Verbatim match of Conjecture 4.9(i), the edge polytope definition $`P_G = \mathop{\mathrm{conv}}\{e_i + e_j : \{i,j\} \in E(G)\}`$, the ambient-lattice Ehrhart polynomial $`E_P(m) = \#(mP \cap \mathbb{Z}^n)`$, the $`h^*`$-polynomial, and Ehrhart positivity.
- **Spanningness and lattice invariance:** The initial review flagged that lattice conventions ($`\mathbb{Z}^n`$ vs. the vertex-generated sublattice $`\mathbb{Z}A_G`$) must be proved explicitly. The revised proof establishes in Proposition 2 (independently checked via exact integer Hermite Normal Form) that for every connected hub-clique graph $`G_{\mathrm{conn}}(a_1,\ldots,a_k)`$ ($`a_r \ge 3`$), $`P_G`$ is **spanning** ($`\mathop{\mathrm{aff}}_{\mathbb{Z}}(V(P_G)) = \mathop{\mathrm{aff}}(P_G)\cap\mathbb{Z}^n`$ and $`\mathbb{Z}A_G = \{x\in\mathbb{Z}^n : \sum x_v \equiv 0 \pmod{2}\}`$), so $`tP_G\cap\mathbb{Z}^n = tP_G\cap\mathbb{Z}A_G`$ for all $`t \ge 0`$. By contrast, disconnected $`4K_a`$ is not spanning (index $`8`$ in $`L_{\mathrm{even}}`$) and refutes the ambient-lattice definition while reducing over $`\mathbb{Z}A_{4K_a}`$ to the IDP join $`(\Delta_{2,a})^{*4}`$.

## Line-by-line mathematical audit

An independent AI reviewer checked every lemma, proposition, inequality, derivative, and exact rational bound in [PROOF.md](PROOF.md) across two review passes (requiring and verifying fixes for the spanningness proof, arXiv v4/DOI citation, the $`k=1`$ degree bound in Proposition 2, and the zero-constant Beta-integral statement Lemma 3(4)):

1. **Lemma 1 & Proposition 1 ($`4K_a`$):** Verified the H-representation of $`tP_{K_a}`$, the generating function $`F_b(z) = P_b(z)/(1-z^2)^b`$, dimension $`4a-1`$, even-power extraction $`h^*_{P_{4K_a}}(z^2) = (P_a(z)^4 + P_a(-z)^4)/2`$, and the 5-term binomial coefficient formula.
2. **Lemma 2 & Proposition 2 ($`G_{\mathrm{conn}}(4,a)`$):** Verified hub-weight interval bounds $`[L(x^{(r)}), U(x^{(r)})]`$, exact difference count $`\lvert\mathcal{A}_t\rvert - \lvert\mathcal{B}_t\rvert`$, single-clique generating functions $`f_A(z) = Q_a(z)/(1-z^2)^a`$ and $`f_B(z) = R_a(z)/(1-z^2)^a`$, dimension $`4a`$, spanningness, $`\deg_z S(z) \le d+1`$ ($`=d`$ at $`k=1`$), and the explicit $`h^*`$-formula.
3. **Lemma 3 & Sections 5–6 (Beta-integral bounds and monotonicity):** Verified the exact Beta-integral representation (including Lemma 3(4) for zero-constant summands), every Gaussian/trigonometric/harmonic bound, every derivative certifying strict monotonicity of $`\Phi_1(a)`$ and $`\Phi_2(a)`$ on $`[4,\infty)`$, and the pure-rational evaluations $`\Phi_1(160) \lt -\frac{27705297437}{12781104336000} \lt 0`$ and $`\Phi_2(180) \lt -\frac{22418418329596192105649}{43594847233294285661040000} \lt 0`$.

## Computational verification and independent cross-checks

- **Repository verifier ([verify.py](verify.py)):** Inspected end-to-end for non-circularity (SciPy HiGHS is used only as an untrusted oracle to produce candidate bases/rays verified in exact `Fraction` arithmetic; Part 2 counts lattice points from raw combinatorial definitions without Propositions 1–2 and checks interpolation through $`t=d+4`$; Part 3 checks all $`14\le a\le 160`$ and $`15\le a\le 180`$ plus rationalized tail bounds in exact arithmetic). Executed independently: exit code 0 in 14.1s.
- **Independent reviewer cross-check script:** Independently checked exact integer HNF spanningness (`[EvenSum : Z*A_G] = 1` for $`G_{\mathrm{conn}}`$, index $`8`$ for $`4K_a`$), recomputed every exact rational fraction and decimal in [PROOF.md](PROOF.md) from raw polynomial powers $`P_a^4, Q_a^4, R_a^4`$ across the entire finite ranges $`14\le a\le 160`$ and $`15\le a\le 180`$ (confirming positivity at $`4K_{13}`$ and $`G_{\mathrm{conn}}(4,14)`$), and verified brute-force primal/Farkas lattice counts on $`G_{\mathrm{conn}}(1,3)`$, $`G_{\mathrm{conn}}(2,3)`$, and $`G_{\mathrm{conn}}(3,3)`$. All checks passed.

## Prior-resolution audit

Checked on 8 December 2026 across:
- This repository (`origin/main` and `origin/research`): `results/ferroni-higashitani-early-interior-ehrhart/` addresses Question 5.12(a), and `origin/research:research/edge-ehrhart/` contains partial positive results for Conjecture 4.9(**ii**) (symmetric edge polytopes), not Conjecture 4.9(i).
- arXiv, DataCite/Zenodo, Semantic Scholar, and recent 2024–2026 Ehrhart papers citing `2307.10852` (including Ferroni `arXiv:2607.02424` on symmetric edge polytope $`\gamma`$-positivity, Ferroni `arXiv:2609.10513` on IDP log-concavity, and Liu–Tang–Tao `arXiv:2606.18794` on joins): 0 prior resolutions of Conjecture 4.9(i).
- HexagonMath, Palomar Registry, `openai/math`, global GitHub code search (`2307.10852`, `edge polytope Ehrhart positive`), Omega Institute, `open-math-agents`, `formal-conjectures`, `PrincipiaMathOrg/math-solutions`, `TheJustinSunPrize/awards`, `kolinhuang0427/open-math-results`, `FlareZ123/sniper`, `6/clank-lab`, and `Toolbloxindex/solved-problems`: 0 prior resolutions.

## Coordination

Tracking issue: [#1291](https://github.com/1337isnot1337/solved-conjectures/issues/1291).
