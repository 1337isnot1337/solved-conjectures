# Erdős Problem #686 — Prior-Art Verification Log

**Status:** `PRIOR_ART_FOUND`
**Checked:** 2026-12-25
**Target URL:** https://www.erdosproblems.com/686
**Formal Conjectures file:** https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/686.lean

## Summary of Complete Prior Resolution

A complete, rigorous, and Lean 4–formally verified negative resolution of **Erdős Problem #686** (both the main question and its square variant `erdos_686.variants.square`) was published on Zenodo on **22 December 2026**:

- **Author:** ZeHua Lu (ORCID `0009-0000-2307-5599`, Independent Researcher)
- **Title:** *Prime divisors of quotients of consecutive products and a problem of Erdős*
- **Publication Date:** 2026-12-22
- **Version DOI:** `10.5281/zenodo.25519038`
- **Concept DOI:** `10.5281/zenodo.25519037`
- **Record URL:** https://zenodo.org/records/25519038
- **PDF URL:** https://zenodo.org/api/records/25519038/files/Erdos686.pdf/content
- **Archive URL (TeX + Lean 4 + verification records):** https://zenodo.org/api/records/25519038/files/Erdos686-paper-and-Lean-revised.zip/content

### Main Results Proved in Lu (2026)

1. **Theorem 1 (Omitted prime powers — disproves Erdős #686 and its square variant):**
   There exists an absolute positive integer $M$ such that for every prime $p$ and every integer $`r \ge 1`$, the integer $`p^{2Mr}`$ cannot be written as $`Q_k(m,n) = \prod_{i=1}^k (m+i) / \prod_{i=1}^k (n+i)`$ for any $`k \ge 2`$, $`n \ge 0`$, $`m \ge n+k`$.
   *(Note: $`M`$ is ineffective; individual values such as $`N=4`$ and $`N=25`$ remain open as sub-variants, e.g., `erdos_686.variants.four`.)*

2. **Theorem 2 (Sharp asymptotics & endpoint rigidity):**
   Let $`W(k) = \min_{N \in \mathcal{Q}_k} \omega(N)`$ and $`L(k) = \min_{N \in \mathcal{Q}_k} \log N`$. As $`k \to \infty`$,

```math
W(k) \sim (\log 4)\frac{k}{\log k}, \qquad L(k) \sim k \log 4,
```

   with any near-minimizing sequence satisfying $`(n+k)/k \to 1`$ and $`(m+k)/k \to 2`$.

3. **Corollary 3:** For each integer $`R \ge 0`$ there exists $`K_R`$ such that $`\omega(N) > R`$ for every $`k \ge K_R`$ and every $`N \in \mathcal{Q}_k`$.

4. **Theorem 4 (Common divisors of falling factorials):**
   Adapts the OpenAI / Singmaster Lean project arithmetic tensor geometry method to prove $`\log H \le C(K\log(2K) + \log(F/H) + \log(G/H))`$ for any common divisor $H$ of $`F_k(a)`$ and $`F_K(b)`$ over disjoint intervals $`I(a,k), I(b,K)`$ with $`C \le k \le K`$.

5. **Proof architecture & credibility audit (from the downloaded PDF; Lean archive not rerun locally):**
   - **Lemma 5 + Lemma 6:** Theorem 4 applied with $`H = F_k(a)`$ yields polynomial height $`b \le (2k)^{2C+2}`$ whenever $`2(C+1)\omega(N) \le k`$.
   - **Proposition 13 (Appendix A, formalized in Lean) / Lemma 7a (Section 2, prose):** Adapts Matomäki–Radziwiłł–Shao–Tao–Teräväinen (`arXiv:2106.03335`) covariance estimates on a prime window avoiding the at most $R$ dyadic scales of primes dividing $N$, forcing $`b - a \lt \exp((\log b)^{3/4}) \le k`$, contradicting $`b \ge a + k`$. This yields Corollary 3 ($`W(k) \to \infty`$), bounding the length $`k \lt K_1`$ of any prime-power representation.
   - **Lemma 8 (verified line-by-line):** A 10-line centered-product proof showing that if $`p^t`$ is represented at length $`k \ge 2`$, then $`k \nmid t`$. Taking $`M = K_1!`$ rules out $`p^{2Mr}`$ for all $`2 \le k \lt K_1`$ by Lemma 8 and all $`k \ge K_1`$ by Corollary 3.
   - **Supplementary question (Section 3.1):** Citing Henriksson (2026, `10.5281/zenodo.24745553`), records that for fixed $n,k$ with $`A = F_k(n+k)`$ and $`J = \{0 \le r \lt A : A \mid F_k(r+k)\}`$, the count of represented integers $`\le X`$ is $`\lvert J\rvert A^{1/k-1} X^{1/k} + O_{n,k}(1)`$.
   - **Reported Lean 4 formalization:** 754 modules (Lean 4.34.1, mathlib `d13f23b7`), reported replayed in both Lean kernel and Lean4Lean (`09854610`) with only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), proving `BlockATG.not_erdos_686`, `BlockATG.not_erdos_686_square`, `BlockATG.forbidden_progression`, `BlockATG.many_prime_factors`, `BlockATG.common_divisor`, `BlockATG.distance_for_equal_lengths`, and `BlockATG.large_lengths` against the pinned `FormalConjectures/ErdosProblems/686.lean` statements.

## Additional Literature / Forum Check Log

- **erdosproblems.com/686 & forum thread:** https://www.erdosproblems.com/686 and https://www.erdosproblems.com/forum/thread/686 (37 archived comments, 0 archived proof claims; page last edited 2026-04-11; non-square $N$ solved via $k=2$ Pell equations and formalized in `google-deepmind/formal-conjectures#2398`, $k=2$ squares characterized, $`N \in \{4,25,49,64,81\}`$ excluded for $`k \le 4`$ and selected even $`k`$).
- **Other 2026 Zenodo preprints found via DataCite (partial results):**
  - `10.5281/zenodo.25161432` (B. L. Koch, 2026-12-13, *Primes of valuation one in products over disjoint intervals*)
  - `10.5281/zenodo.24884817` (Nguyen Trong Nhan, 2026-12-06, *Exact Nonexistence and Structural Finiteness Results for N = 4 in Erdős Problem #686*)
  - `10.5281/zenodo.24803097` (Y. Yu, 2026-12-03, *Fixed Integer Ratios Require Superpolynomial Gaps Between Blocks*)
  - `10.5281/zenodo.24745553` (A. Henriksson, 2026-12-02, *An omitted power sequence from radicals of interval products*)
  - `10.5281/zenodo.23149799` (2026, *Partial Results on the Square Cases...*)
- **`solved-conjectures` repo (`origin/main`, `origin/research`):** No existing file for Erdős #686.
- **GitHub (`teorth/erdosproblems`, `google-deepmind/formal-conjectures`):** Checked issues/PRs; no PR yet closing main `erdos_686`, though Lu's Zenodo record directly negates `erdos_686` and `erdos_686.variants.square`.
- **HexagonMath (`https://hexagonmath.org/erdos`):** No entry for 686.
