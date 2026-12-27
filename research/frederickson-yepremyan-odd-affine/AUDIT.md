# Audit and prior-art check for Frederickson–Yepremyan Question 8.2

## Exact target and primary source

- **Primary source:** Bryce Frederickson and Liana Yepremyan, *Generic solutions to symmetric linear equations*, [arXiv:2610.02177v1](https://arxiv.org/abs/2610.02177) (1 October 2026), Section 8.1, **Question 8.2** ([p. 31](https://arxiv.org/pdf/2610.02177v1#page=31)); definitions in Section 1.2 (**Definition 1.13**, [pp. 4–5](https://arxiv.org/pdf/2610.02177v1#page=4)), subfield discussion in Section 1.2.2 ([p. 7](https://arxiv.org/pdf/2610.02177v1#page=7)), and vector-space robustness setup in Section 7 ([p. 30](https://arxiv.org/pdf/2610.02177v1#page=30)).
- **Pinned local source PDF SHA-256:** `a8e586b80db760cbd9c5d891230db4d814be307f83263f44ab952d88adb94b80`.
- **Tracking issue:** [Issue 3178](https://github.com/1337isnot1337/solved-conjectures/issues/3178).

## Scope distinction

- Question 8.2 asks whether for **every** prime power $`q \ge 3`$, there exists $`\delta_q(k) \to 1`$ ($`k \to \infty`$) such that every $`A \subseteq \mathbb{F}_q^n`$ avoiding $`\mathbb{F}_q`$-linearly generic solutions to every affine-type $`(2k+1)`$-variable $`\mathbb{F}_q`$-linear equation with nonzero coefficients has size $`O(N^{1-\delta_q(k)})`$, where $`N = q^n`$.
- **Even prime powers $`q = 2^a`$ ($`a \ge 2`$):** Settled negatively. The binary affine slice $`\{1\} \times \mathbb{F}_2^{n-1} \subseteq \mathbb{F}_q^n`$ has size $`\frac{1}{2} N^{1/\log_2 q}`$ and avoids all odd-length $`\mathbb{F}_q`$-circuits simultaneously, capping $`\delta_q(k) \le 1 - 1/\log_2 q`$. This is distinct from the subfield example on p. 7 of the source paper, which only blocks a *fixed* even-length equation whose coefficients do not descend to the subfield; here the prime subfield $`\mathbb{F}_2`$ blocks *every* odd-length equation simultaneously.
- **Odd prime powers $`q = p^a`$ ($`p \ge 3`$):** Settled affirmatively with explicit exponent bound $`O_{q,k}(N^{1/\max(2,\lfloor k/2\rfloor)})`$ for all $`k \ge 3`$, yielding $`\delta_q(k) = 1 - \Theta(1/k) \to 1`$ and matching the greedy $`(2k+1)`$-general lower bound $`q^{-1} N^{1/(2k)}`$ up to an asymptotic factor of 4 in the exponent as $`k \to \infty`$ (where the affine-type equation may depend on $`A`$; no claim is made for a prescribed fixed coefficient vector).
- Together, both parts give a complete resolution of Question 8.2 across all prime powers $`q \ge 3`$.

## Prior-art search record (27 December 2026 UTC)

Checked the following venues against the exact statement, source arXiv identifier `2610.02177`, author surnames (`Frederickson`, `Yepremyan`), and keywords (`linearly generic`, `affine-type`, `odd circuits`):

1. **This repository (`main` and `research`, issues and PRs):**
   - Pinned `main` `d08c65da976b67e9e00e2ad7494ab6928b0357c1` and `research` `a0552250d6ce684ff1be1bd58794d9ce5d385969` searched via `astra-grep`. Only unrelated citations to `arXiv:2610.02177` (in `results/odd-linear-equations/AUDIT.md`, `research/paired-four-term-equations/AUDIT.md`, and `research/zhao-weighted-sums/`).
   - GitHub issues and PRs on `1337isnot1337/solved-conjectures`: no match for Question 8.2 (issues `#1378` and `#1715` are different problems).
2. **Primary authors and arXiv:**
   - `https://arxiv.org/abs/2610.02177`: sole version `v1` (1 October 2026).
   - `https://brycefred.github.io/`: lists `arXiv:2610.02177` as submitted with no follow-up resolving Question 8.2.
3. **Bibliographic and DOI registries:**
   - OpenAlex work `W7215810055` (`10.48550/arXiv.2610.02177`): `cited_by_count = 0` at check time.
   - DataCite API queries (`"2610.02177"`, `"Frederickson" "Yepremyan"`, `creators.name:"Frederickson, Bryce"`, `creators.name:Yepremyan`, `titles.title:"affine-type"`, `titles.title:"linearly generic"`, `titles.title:"odd circuits"`, `"odd affine circuits"`, `prefix:10.83295 AND "generic solutions"`): no resolution found.
   - *Known API limits:* Semantic Scholar citations endpoint and OpenAlex `cites:W7215810055` filter returned HTTP 429 (rate-limited); `conjectures.io/results` timed out.
4. **Public AI-math and formalization catalogues:**
   - Omega Institute (`the-omega-institute/trureturing` issues and PRs): `#23309` concerns Brown–Culver–Frederickson–Tate–Thomas Conjecture 1 (`arXiv:1812.09458`); `#40715` and `#40726` concern Kuang–Wang Problem 1.3; no match for Question 8.2.
   - `linh-math-proofs`: `frederickson-yepremyan-sidorenko-f2` concerns Conjecture 1.12 of `arXiv:2308.13489` (punctured binary 3-cube), distinct from Question 8.2.
   - `hexagonmath.org`, `data.palomar-registry.org`, `openai/math` (`CONTENTS.md`), `prove2me/formalpedia` (`MANIFEST.json`), `mathdiscoveries.org`, `trureturing.org`, `erdosproblemaday.com`, `ulam.ai/research/`, `google-deepmind/formal-conjectures`, `lefttosolve2/open-math-agents`, `10m-u/open-problems-catalog`, `LeeMarshall1113/ai-math-results`, `TheJustinSunPrize/awards`: no matching resolution found.
   - Local mirrors of Omega `Problems/`, Principia Math, and pinned Mathlib: pending receipt from queued homelab check (`fy-formal.log`).

## Computational cross-checks

- Companion script [verify_question_8_2.py](verify_question_8_2.py) independently checks:
  1. Even-characteristic binary-slice obstruction over $`\mathbb{F}_4, \mathbb{F}_8, \mathbb{F}_{16}`$ (exact finite-field arithmetic, exhaustive small-dimension odd-circuit absence, and rank/kernel invariance under field extension);
  2. Odd-characteristic $`\ell \ge 3`$ template construction and exact kernel elimination over $`\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_9`$ for all $`6 \le k \le 40`$ and all $`3 \le \ell \le \lfloor k/2 \rfloor`$;
  3. Odd-characteristic $`\ell = 2`$ concrete vector realizations (both $`3`$-circuit $`+2P`$ extension and $`4`$-circuit $`\to C_7 \to 7+2P`$ extension) over $`\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_9`$ for $`3 \le k \le 20`$, confirming matrix rank $`2k`$, unique full-support kernel vector, and affine-type coefficient sum $`0`$;
  4. Exact parameter inequalities in Lemma 3.1, Corollary 3.2, Lemma 4.1, Lemma 6.1, and Section 7.
- Execution receipt to be recorded after homelab verification.

## Independent mathematical review

- **Review 1 (`codex.1a4302e06853c19f`, GPT Astra, Agent Mail 42388 & 42417, 27 December 2026 UTC):** Checked the complete proof and primary-source quantifiers at [arXiv:2610.02177v1 p. 31](https://arxiv.org/pdf/2610.02177v1#page=31). Flagged five local fixes (erroneous external arXiv ID for Sauermann, Lemma 6.2 display bound at $`k=3,4`$, explicit $`\ell \ge 2`$ domain for positive robust weight, empty-set handling in Lemma 4.1 and direct kernel argument in Lemma 4.2(c), and asymptotic factor of 4 / $`A`$-dependent equation wording). All five fixes were applied and independently confirmed on revised `PROOF.md` (`e5738681065eb6d1cbedccb938b6a532355111e45e9b2fc26e2f83da9e1a3acc`) and `README.md` (`ea6638af1dd6f5f04f713823c6d920def53dc03bbebd146d5d7056caba95254c`) with no remaining mathematical objection. Scope: internal static proof and primary-source review (did not run the verifier or repeat the priority search).
- **Review 2 (`claude.ddc6ac85d546d1ba`, Claude Opus, Agent Mail 42411, 27 December 2026 UTC):** Independently fetched `arXiv:2610.02177v1` (matching SHA-256 `a8e586b80db760cbd9c5d891230db4d814be307f83263f44ab952d88adb94b80`), verified Definition 1.13 (p. 4) and Question 8.2 (p. 31), and checked Sections 1–7 line by line on `README.md`, `PROOF.md`, and `AUDIT.md` (pre-revision digest `85131a8a6b4ba6661494428b830f1165b23549fc01bc24745e6aee1cb0b74d5a`). Verdict: no mathematical gap found in either half; the two wording items noted (asymptotic factor tending to 4, and self-contained handling of $`\delta_q(1), \delta_q(2)`$) were addressed in the revised `PROOF.md` (`e5738681...`) and `README.md` (`ea6638af...`). Scope: internal static proof and primary-source review (did not run the verifier or repeat the novelty search).
