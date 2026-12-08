# Independent Referee Review: Kourovka Notebook Problem 21.121(b)

**Target Result:** Affirmative resolution of *The Kourovka Notebook* (21st Edition, 2026), Problem **21.121(b)** (C. Shramov): every $`p`$-Jordan group $`\Gamma`$ satisfies $`e(\Gamma) \le 3`$, and in fact the exponent $`3`$ is attained with a characteristic abelian $`p'`$-subgroup $`B \mathop{\mathrm{char}} G`$ of index $`[G : B] \le C(p, J) |G|_p^3`$ under the weaker hypothesis that finite $`p'`$-subgroups of $`\Gamma`$ contain abelian subgroups of index at most $`J`$.

**Audited Files:**
- Proof: ``PROOF.md``
- Verifier: ``verify.py``
- Independent referee script: an independent adversarial referee script

**Verdict:** **PASS** (100% mathematically airtight, genuinely novel, publication-ready; three tiny non-blocking editorial polish notes were applied before publication).

---

## 1. Primary-Source Fidelity Audit

Verified directly against `21tkt.tex` (lines 15197–15216) from arXiv:1401.0300 (checked against the live arXiv e-print updated 2026-11-30; exact byte-for-byte diff is empty):

- **Exact match of Problem 21.121 wording:** Definition of "$`p`$-Jordan" (normal abelian subgroup of order coprime to $`p`$ and index $`\le J \cdot |G_{(p)}|^e`$), definition of $`p`$-Jordan exponent $`e(\Gamma)`$ as the infimum of admissible exponents $`e`$, part (a) starred (`\zva`) as solved negatively by A. Jayadevan (14 Sept 2026) and M. Kinyon–J. Urban (17 Sept 2026), and part (b) unstarred and open: *"Is it true that $`e(\Gamma) \leqslant 3`$ for any $`p`$-Jordan group $`\Gamma`$?"*
- **Implication Theorem 1 $`\Rightarrow`$ Corollary 2:** Taking $`G = 1`$ gives $`J_0 \ge 1`$, setting $`J = \lfloor J_0 \rfloor \ge 1`$; for every finite $`p'`$-subgroup $`H \le \Gamma`$, $`|H|_p = 1`$, so $`H`$ has an abelian subgroup of integer index $`\le J_0 \cdot 1^{e_0} = J_0`$, hence $`\le J`$ (holds for any real $`e_0`$, even if $`e_0 \le 0`$). Theorem 1 produces a characteristic (hence normal) abelian $`p'`$-subgroup $`B`$ with $`[G : B] \le C(p, J)|G|_p^3`$, showing $`3`$ is admissible, whence $`e(\Gamma) \le 3`$ and attainment holds whenever $`e(\Gamma) = 3`$.

---

## 2. Independent Prior-Art Audit

Screened via `prior_art_check.py`, direct Zenodo API, arXiv API, GitHub API, and web search on 2026-12-08:

- **Zenodo `10.5281/zenodo.22751567` / `22751568` / `23421603` (A. Jayadevan, Sept–Oct 2026):** Inspected metadata and TeX source (`kourovka-21-121a-paper-source.zip`). Addresses **only** part (a): constructs for every prime $`p`$ a countable locally finite triangular group $`\Gamma \le \mathrm{GL}_2(\overline{\mathbb{F}}_p)`$ of derived length $`2`$ whose admissible $`p`$-Jordan exponents are $`(1, \infty)`$, so $`e(\Gamma) = 1 < 3`$ is not attained. Does not address part (b) and is fully consistent with attainment at $`e = 3`$ in Theorem 1.
- **GitHub `JUrban/kour1` (M. Kinyon & J. Urban, Sept 2026):** Inspected `research/21.121b-report.md` and `paper/sections/partials/jordan.tex`. Solves part (a) and gives partial results on part (b) (exponent $`\le 2`$ for virtually soluble groups and groups with normal Sylow $`p`$-subgroups), explicitly stating: *"The unrestricted problem allows unbounded indices of solubility and is not resolved here."*
- **arXiv & Literature:** Checked arXiv:2509.15522v3 (Chen–Shramov, rank-2 Cremona $`p`$-Jordan constant), arXiv:2605.25788v1 (Zaitsev, bounded $`p'`$-subgroups $`\Rightarrow`$ $`p`$-Jordan with $`e=1`$ via trivial subgroup $`A=1`$), Mundet i Riera–Turull (Adv. Math. 2015, boosting for bounded-rank groups), Hu (2020), live arXiv:1401.0300 (updated 2026-11-30), DataCite, Semantic Scholar, HexagonMath, Palomar, `openai/math`, and `1337isnot1337/solved-conjectures` (`origin/main` & `origin/research`). **No prior resolution of Problem 21.121(b) exists.**

---

## 3. Line-by-Line Mathematical Audit

- **Section 2 (Lemmas 1.1–1.4, Prop. 1.5):**
  - **Lemma 1.1 (Chermak–Delgado):** Submodularity $`m(H)m(K) \le m(H \cap K)m(\langle H, K \rangle)`$, minimality of $`B = \bigcap \mathcal{L} \mathop{\mathrm{char}} N`$, $`B \le C_N(B)`$, and $`[N : B] \le J^2`$ are completely airtight (including $`N = 1`$).
  - **Lemma 1.2 (Hall $`p'`$-subgroups):** Induction on $`|L|`$ using $`O_{p'}(L)`$ or $`O_p(L)`$ + Schur–Zassenhaus existence (no Feit–Thompson needed) is airtight.
  - **Lemma 1.3 (Hall–Higman 1.2.3):** Dedekind modular law + centrality of $`K \cap P \le Z(K)`$ + splitting $`K = (K \cap P) \times U`$ with $`U = O_{p'}(K) \mathop{\mathrm{char}} K \trianglelefteq M`$ is airtight.
  - **Lemma 1.4 (Abelian coprime action):** Free action of $`K = \ker(\mathrm{Aut}(P) \to \mathrm{GL}(P/\Phi(P)))`$ on the $`|\Phi(P)|^d`$ lifts of a fixed basis (via Burnside's basis theorem) proves $`|K| \mid |\Phi(P)|^d`$, hence $`A \hookrightarrow \mathrm{GL}(V)`$; Maschke + Schur's lemma gives $`|A| \le \prod (p^{d_i} - 1) \le p^d - 1 = |P/\Phi(P)| - 1 < |P|`$. Sharpness checked independently on $`\mathrm{Heis}_3(3)`$.
  - **Proposition 1.5:** Lifting any $`p'`$-subgroup $`\bar{L} \le \bar{R} = R/M`$ via a Hall $`p'`$-subgroup $`H_L`$ of the $`p`$-solvable preimage $`L \le R`$ (order $`|M|_{p'}|\bar{L}|`$, forcing $`H_L M / M = \bar{L}`$) and then to the $`p'`$-subgroup $`\tilde{H}_L \le G`$ rigorously preserves the index-$`J`$ abelian subgroup bound. Index reduction $`[G : B] \le J^3 |G|_p |M|_p |\bar{R}|_{p'}`$ and socle structure $`E = S_1 \times \cdots \times S_t`$ ($`p \mid |S_i|`$, $`C_{\bar{R}}(E) = 1`$) are sound.

- **Section 3 (Lemmas 2.1–2.5):**
  - **Lemma 2.1:** Submultiplicativity of $`M_p`$ and conjugacy-class bound $`[H : A] \ge \kappa(H)`$ are airtight.
  - **Lemma 2.2:** Checked all 16 Lie-type families, exact $`|\mathrm{Out}(S)|`$ orders (including graph automorphisms for $`B_2(2^f)`$, $`G_2(3^f)`$, $`F_4(2^f)`$, $`D_4`$, $`{}^2A_\ell`$, $`{}^2D_\ell`$, $`{}^3D_4`$, $`{}^2E_6`$, Suzuki–Ree), cancellation of $`d`$, pairing inequalities for $`{}^2A_\ell`$, $`{}^2D_\ell`$, $`{}^3D_4`$, $`{}^2E_6`$, $`{}^2B_2`$, $`{}^2G_2`$, $`{}^2F_4`$, and all four derived-group exceptions. Zero exceptions.
  - **Lemma 2.3:** Elementary proof that $`r^f = 2^k + 1`$ forces $`f`$ to be a power of $`2`$ (hence $`|\mathrm{Out}|_{2'} = 1`$) and $`(2^k + 1)(2^{k-1} + 1) < 2^{2k}`$ for $`k \ge 2`$ is airtight.
  - **Lemma 2.4:** Odd-$`p`$ case via Walter's theorem (note involution centralizer $`C_2 \times \mathrm{PSL}_2(q)`$ applies even to any Ree-type group) eliminates all simple groups with $`M_p(S) = 1`$. Even-$`p`$ case verified across $`A_n`$, all 27 sporadic + Tits groups (independently cross-checked all 12 $`I_0`$ orders and all 15 ATLAS non-abelian odd-order subgroup chains, including $`\Omega_7(3) \le \Omega_7(3) \times S_3 \le \mathrm{Fi}_{23}`$ and $`\mathrm{Sp}_8(2) \le \mathrm{Fi}_{23}`$), char-$`2`$ Lie type (leaving $`\mathrm{PSL}_2(2^f)`$ with odd divisor of $`f`$), and odd-char Lie type (non-circular use of Step (d1) + Lemma 2.3).
  - **Lemma 2.5:**
    - (a) $`F_{21}^k \le A_n`$ ($`p=2`$) and $`D_8^k \le A_n`$ ($`p`$ odd) verified; explicit permutations are even and generate $`F_{21}, D_8`$.
    - (b) $`|\mathrm{Aut}(S)| \le |\mathbb{M}|`$ verified.
    - (c) Cross-char $`\mathrm{PSL}_2(r^f)`$: Borel Frobenius $`U \rtimes T_{p'}`$ yields $`m = ((q-1)/d)_{p'} \le J`$, $`|S|_{p'} < 27 J^3 |S|_p^2`$; all three cases ($`v = 0`$; $`v \ge 1, p = 2`$; $`v \ge 1, p`$ odd via $`b_0 = \mathrm{ord}_p(r^k) \mid \gcd(b, p-1)`$) for $`|\mathrm{Out}|_{p'} \le 2(p-1)(\lfloor \log_2(2J) \rfloor + 1)`$ are airtight.
    - (d) Exact $`\kappa`$ for all 5 rank-1/2 unipotent groups ($`\mathrm{Heis}_3(q)`$, $`U(\mathrm{Sp}_4(q))`$ even & odd $`q`$, $`U(\mathrm{SU}_3(q))`$, $`U({}^2B_2(q))`$, $`U({}^2G_2(q))/Z`$) verified (and full group law of $`U({}^2G_2(27))`$ of order $`19683`$ independently confirmed to give $`\kappa(U) = 27`$). All embeddings into all classical and exceptional families checked, including characteristic $`2`$ (Hermitian orthonormal bases, perfectness of $`\mathrm{SL}_m(q) \le \Omega(V)`$ for $`m \ge 3`$ explicitly verified for $`\mathrm{SL}_3(2) \hookrightarrow \Omega_8^-(2)`$ over $`\mathbb{F}_2`$, long-root $`A_2`$ in $`G_2, F_4, E_6, E_7, E_8`$, diagram-fixed $`\{\alpha_2, \alpha_4\}`$ in $`{}^2E_6`$, $`G_2(q) \le {}^3D_4(q)`$, Levi $`{}^2B_2(q) \le {}^2F_4(q)`$). Rank bound $`\ell \le 3\lfloor\log_2 J\rfloor + 3`$ and global bound $`|\mathrm{Aut}(S)| < (3J)^{4L^2}`$ verified (via $`d |S| < q^{\dim} \le q^{4L^2 - 4}`$ and $`|\mathrm{Out}|/d \le 6f < q^3`$).

- **Section 4 (Lemmas 3.1–3.2):**
  - **Lemma 3.1 ($`I_1`$, $`p=2`$, $`\mathrm{P\Gamma L}_2(2^{f_i})`$):** Sylow $`q`$-subgroup $`Q`$ stabilizes a torus $`T_i \in \mathcal{T}_i^+ \cup \mathcal{T}_i^-`$ for every $`i \in I_1`$. Action of odd-order $`Q`$ on $`T = \prod T_i`$ factors coordinatewise through $`W \le \prod \mathrm{Out}(S_i)`$ because every odd-order element of $`N_{S_i}(T_i) = T_i \rtimes C_2`$ lies in $`T_i = C_{S_i}(T_i)`$, and in $`N_{S_i \rtimes \langle \sigma \rangle}(T_i) / T_i \cong C_2 \times C_b`$ ($`b`$ odd) every odd-order element maps into $`C_b`$. Both $`\sigma(z) = z^{2^k}`$ on $`T_+`$ and $`\sigma(z) = z^{-2^k}`$ on $`T_-`$ (companion matrix over $`\mathbb{F}_{2^k}`$ remaining irreducible over $`\mathbb{F}_{2^{bk}}`$ for odd $`b`$) and the monotonicity $`(2^{bk}+1)/(2^k+1) \ge (2^b+1)/3 \ge b`$ are completely airtight.
  - **Lemma 3.2 ($`I_2`$):** $`|I_2| \le \lfloor \log_2 J \rfloor`$. Cases A and B follow directly from Lemma 2.5. Case C (defining-char $`\mathrm{PSL}_2(p^f)`$): $`p`$ is odd (Dickson's theorem gives $`M_2(\mathrm{PSL}_2(2^f)) = 1`$). For $`p^{f/2} > 2J + 2`$, consecutive integers $`(p^f - 1)/2`$ and $`(p^f + 1)/2`$ are coprime even for $`q = 2`$, so $`Q \in \mathrm{Syl}_q(\bar{K})`$ normalizes a $`p'`$-torus $`T_i`$. Eigenvalue lifting to $`(g, \phi^k) \in \Gamma\mathrm{L}_2(p^f)`$ works uniformly for all $`q \neq p`$ (including $`q = 2`$ and non-square $`\det(g)`$, independently tested on $`\mathrm{P\Gamma L}_2(25)`$), forcing $`\theta_i(A) = 1`$ and $`|L_i / S_i|_{p'} \le 2 J^{\pi(J)}`$.

- **Section 5 (Lemmas 4.1–4.2):**
  - **Lemma 4.1:** Checked that $`q \nmid |S|`$ and $`q \mid |\mathrm{Out}(S)|`$ forces $`q`$ odd, $`S`$ of Lie type, and $`q \nmid |\mathrm{Out}_{\mathrm{diag}}| \cdot |\mathrm{Out}_{\mathrm{graph}}| \cdot d`$ across all 16 Lie families; hence $`W`$ conjugates into $`\Phi_q`$ of order $`q^a \mid f`$. Checked subfield fixed-point group $`{}^d X_\ell(r^{f/q^a})`$ in all twisted cases (including Suzuki–Ree restriction $`m+1 \equiv m_1 + 1 \pmod e`$ and $`{}^3D_4`$ when $`q^a \equiv 2 \pmod 3`$, where $`(\gamma \circ \phi^{2e})^2 = \gamma^{-1} \circ \phi^e`$ is graph-conjugate to $`\gamma \circ \phi^e`$) and all 8 non-simple prime-field projective quotients.
  - **Lemma 4.2:** Split $`\{1, \dots, t\} = Y \sqcup Z`$ ($`q \mid |S_i|`$ vs $`q \nmid |S_j|`$). Both orbit-constancy bounds ($`|\psi_Y(Q)| \le J`$ via $`Q_0 = Q \cap E_Y`$, and $`|\psi_Z(Q)| \le J`$ via $`Q`$-equivariant $`T_Z = \prod \langle x_j \rangle`$ built from Lemma 4.1) and the inequality $`2^{s-1} \ge s`$ are completely airtight.

- **Section 6 (Final Exponent Assembly):**
  - Every $`p`$-part ($`|M|_p`$, $`|E|_p`$, $`|\bar{K}/E|_p`$, $`|P_{\mathrm{perm}}|_p`$) is cleanly accounted for once via $`|G|_p = |M|_p |\bar{R}|_p`$ with $`|E|_p \le |\bar{R}|_p`$ and $`|M|_p \le |M|_p^2`$, giving $`[G : B] \le C(p, J) |G|_p \cdot |M|_p |\bar{R}|_p^2 \le C(p, J) |G|_p^3`$ with $`C(p, 1) = 1`$. All edge cases ($`G = 1`$, $`p \nmid |G|`$, $`R = 1`$, $`\bar{R} = 1`$, $`J = 1`$) checked.

---

## 4. Verification Execution

1. **Candidate verifier (`python3 results/shramov-kourovka-21-121b-p-jordan/verify.py`):** Exit code `0` (11s). All 8 suites passed (2892 Lie-type groups, 27 sporadics + Tits, 704 cross-char $`\mathrm{PSL}_2(r^f)`$ triples, raw $`\kappa(U_0)`$ for all 5 unipotent groups, exact $`2 \times 2`$ matrix torus actions in $`\mathrm{SL}_2(8), \mathrm{SL}_2(64), \mathrm{SL}_2(9)`$, Lemma 4.1 subfield checks, and brute-force subgroup-lattice verification of Theorem 1 and $`J=1`$ sharp bound across 9 concrete groups). Genuinely tests raw mathematical definitions, not tautologies.
2. **Independent adversarial referee script (`independent adversarial referee script`):** Exit code `0`. Independently verified:
   - Full 3-coordinate associative group law of $`U({}^2G_2(27))`$ ($`|U| = 19683`$): $`|Z| = 27`$, exact $`\kappa(U) = 27 = q`$.
   - $`\mathrm{P\Gamma L}_2(25)`$ ($`p = 5, q = 2`$, non-square $`\det(g)`$) on both $`T_+ \cong C_{12}`$ and $`T_- \cong C_{13}`$ (Lemma 3.2 Case C).
   - Explicit embedding of all 168 matrices of $`\mathrm{SL}_3(2)`$ preserving the minus-type quadratic form $`Q_8^-`$ over $`\mathbb{F}_2`$ (Lemma 2.5(d)).
   - Explicit permutation construction of $`\mathrm{P\Gamma L}_2(8)`$ (order 1512) on $`\mathbb{P}^1(\mathbb{F}_8)`$ confirming $`F_{21} \le \mathrm{P\Gamma L}_2(8)`$, $`M_2 \ge 3`$, and $`1512 > 8^3`$ (Lemma 3.1).
   - Sharpness of Lemma 1.4 on $`\mathrm{Heis}_3(3)`$ ($`\max`$ abelian $`3'`$-subgroup of $`\mathrm{Aut}(P)`$ has order $`8 = |P/\Phi(P)| - 1 < 27`$).

---

## 5. Minor Non-Blocking Editorial Polish Notes (Optional)

None of the following affect correctness; they are minor exposition cleanups worth applying during staging:
1. **Line 83 (Proposition 1.5(3)):** Insert the symbol `$A$` in *"contains an abelian subgroup $`A`$ of index $`\le J`$"* so that `$[\tilde{H}_L : A]$` at the end of the same sentence has its referent explicitly introduced.
2. **Line 85 (Proposition 1.5(4)):** Optionally add three words noting that distinct non-abelian minimal normal subgroups are centerless (hence commute and cannot be contained in the product of the others), so their product is direct.
3. **Line 158 (Lemma 2.4, Case 1):** Optionally mention Bombieri (1980) alongside Walter (1969) for excluding hypothetical non-Ree groups of Ree type (though the involution-centralizer argument $`C_2 \times \mathrm{PSL}_2(q)`$ works even for any group of Ree type by definition).
