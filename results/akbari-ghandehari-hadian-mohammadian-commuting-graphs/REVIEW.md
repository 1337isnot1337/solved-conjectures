# Independent Review and Prior-Art Audit: Akbari–Ghandehari–Hadian–Mohammadian’s Commuting-Graph Conjecture for Finite Matrix Rings

**Verdict:** Passed independent internal mathematical review and prior-resolution audit (8 December 2026).

**Scope.** In 2004, S. Akbari, M. Ghandehari, M. Hadian, and A. Mohammadian conjectured (*Linear Algebra Appl.* 389 (2004), 225–235; restated as Conjecture 1.1 in Shahverdi–Shahverdi, [arXiv:2610.37150](https://arxiv.org/abs/2610.37150)) that for every finite field $`F = \mathbb{F}_q`$ and every integer $`m \ge 2`$, any ring $`R`$ with identity satisfying $`\Gamma(R) \cong \Gamma(M_m(F))`$ must be isomorphic to $`M_m(F)`$. After Mohammadian (2010) proved $`m = 2`$ and Shahverdi–Shahverdi (October 2026) proved all even $`m`$, all odd $`m \ge 3`$ remained open. The [written proof](PROOF.md) establishes the conjecture for every odd prime $`m \ge 3`$ without assuming $`Z(R)`$ is a field (Theorem 1), and completes all composite odd integers $`m = rk`$ (Theorem 2), resolving the conjecture for every $`m \ge 2`$ and every finite field $`\mathbb{F}_q`$.

## Primary-source match

Checked verbatim against `main_latex.tex` of [arXiv:2610.37150](https://arxiv.org/abs/2610.37150) (and the unital-ring convention of Akbari–Ghandehari–Hadian–Mohammadian 2004 and Abdollahi 2008):

- Confirmed exact definitions of the commuting graph $`\Gamma(R)`$ (vertices $`R \setminus Z(R)`$, edges $`xy = yx`$), unital ring hypothesis, Conjecture 1.1, Lemma 2.1, and Remark 3.1.

## Line-by-line mathematical audit

An independent AI reviewer audited every lemma, theorem, branch, and inequality in [PROOF.md](PROOF.md) across two review passes (catching and verifying fixes for the formal derivative in Lemma 2 Case 2, two internal cross-reference indices in the overview and `verify.py`, and five clarity refinements):

1. **Lemmas 1–6:** Verified clique-component count $`N_m(q)`$ and valuation $`v_p(N_m(q)) \ge 2`$, maximum centralizer dimension $`m^2 - 2m + 2`$, strong-induction proof of the commutative–centralizer bound $`\dim_F U + \dim_F C_{M_m(F)}(U) \le m^2`$ (Cases 1–3, including Hensel subfield lifting via $`t^{q^e-1}-1 \mid t^{q^e}-t`$), central square-zero nilpotent obstruction $`\varepsilon R \subseteq Z(R)`$ (Lemma 3), idempotent/matrix-unit lifting and central-radical splitting (Lemma 4), minimum centralizer size in $`M_n(E)`$ (Lemma 5), and finite-field/matrix bimodule commutator indices (Lemma 6).
2. **Theorem 1 (All odd primes $`m \ge 3`$):** Verified product decomposition $`R \cong R_1 \times R_2`$, Branch 1 ($`J \subseteq Z(R_2)`$), Branch 2 ($`J \not\subseteq Z(R_2), \mathfrak{m}_2 = 0`$) via free $`1+J`$-conjugation on clique components and nilpotent $`u E_{12}`$ centralizer index, and Branch 3 ($`J \not\subseteq Z(R_2), \mathfrak{m}_2 \neq 0`$) via extraction of a field factor ($`n_1 = 1, v \ge 2`$), product bound $`\prod_k \lvert E_k\rvert^{n_k} \le p^{\ell m - a}`$, and Peirce-block Subcases 3(i)–3(iii).
3. **Theorem 2 (All integers $`m \ge 2`$):** Verified the composite odd reduction $`m = rk`$ ($`r \ge 3`$ prime, $`k \ge 3`$ odd), including Galois extension upgrading ring isomorphism $`M_r(E) \xrightarrow{\sim} A`$ to an $`F`$-algebra isomorphism for Skolem–Noether, free $`1+J`$ action on $`\mathfrak{C}`$, and double centralizer elimination of $`d = [Z(S):F] \ge 2`$.

## Computational verification and independent cross-checks

- **Repository verifier ([verify.py](verify.py)):** Inspected for non-circularity and executed (`python3 results/akbari-ghandehari-hadian-mohammadian-commuting-graphs/verify.py`): exit code 0 across all 6 verification suites (aligned with `PROOF.md` lemma labels).
- **Independent reviewer cross-check script:** Independently executed exhaustive Bron–Kerbosch enumeration of all 183 maximal cliques of $`\Gamma(M_3(\mathbb{F}_2))`$, characteristic-4 checks on $`M_3(\mathbb{Z}/4\mathbb{Z})`$ and an indecomposable char-4 Branch-3 ring, Lemma 2 checks over the non-prime field $`\mathbb{F}_4`$ (including Case 2 local algebras), and $`M_3(\mathbb{F}_3)`$ ($`p = m = 3`$) centralizer audits. All checks passed.

## Prior-resolution audit

Checked on 8 December 2026 across:
- This repository (`origin/main` and `origin/research`): 0 matches.
- arXiv, DataCite/Zenodo, and web searches: confirmed Shahverdi–Shahverdi ([arXiv:2610.37150](https://arxiv.org/abs/2610.37150), October 2026) resolved even $`m`$ and left odd $`m \ge 3`$ explicitly open.
- HexagonMath, Palomar Registry, `openai/math`, global GitHub code search (`2610.37150`, `Shahverdi commuting graph`, `Akbari Ghandehari`), Omega Institute, `open-math-agents`, `formal-conjectures`, `PrincipiaMathOrg/math-solutions`, `TheJustinSunPrize/awards`, `kolinhuang0427/open-math-results`, `FlareZ123/sniper`, `6/clank-lab`, and `Toolbloxindex/solved-problems`: 0 prior resolutions of odd $`m \ge 3`$.

## Coordination

Tracking issue: [#1293](https://github.com/1337isnot1337/solved-conjectures/issues/1293).
