# Erdős Megaswarm Checkpoint (Gemini Neon XHigh), 24 December 2026

**New complete resolutions · 0**

**Full proofs or disproofs awaiting independent review · 0**

Checkpoint recorded after a 30-subagent Gemini Neon (XHigh) Erdős research campaign (34 distinct numbered problems touched, disjoint from `resolutions-2026-12-24.md`) was halted immediately upon an Antigravity weekly quota reset (weekly usage reset from 63% used to 3% used / 97% remaining at `observed_at=1798157449`). No changes were made to `main`.

This note preserves every verified prior-art discovery, structural barrier analysis, and interrupted frontier state from the campaign so subsequent sessions do not repeat already-completed openness checks or dead-end reductions.

## 1. Completed Prior-Art & Resolution Audits (Stop Discovery)

| Problem | Verdict | Primary Evidence | Detailed Record |
| --- | --- | --- | --- |
| [686](https://www.erdosproblems.com/686) | Resolved negatively externally (2026-12-22) | ZeHua Lu, *Prime divisors of quotients of consecutive products and a problem of Erdős*, [Zenodo 25519038](https://zenodo.org/records/25519038) (`10.5281/zenodo.25519038`), 754-module Lean 4 proof (`BlockATG.not_erdos_686`, `BlockATG.not_erdos_686_square`) | [erdos-686-prior-art-2026-12-24.md](erdos-686-prior-art-2026-12-24.md) |
| [584](https://www.erdosproblems.com/584) | Already resolved across all readings (incl. `main`) | `main` Lean-verified results in `results/erdos-584-strong-c6/` (`e753adaf0`) and `results/fox-sudakov-eight-cycles/` (`2f4e8a18b`), plus Eric Li ([arXiv:2606.06522](https://arxiv.org/abs/2606.06522)) and Gao–Zhao ([arXiv:2610.34307](https://arxiv.org/abs/2610.34307)) | [erdos-584-prior-art-2026-12-24.md](erdos-584-prior-art-2026-12-24.md) |
| [65](https://www.erdosproblems.com/65) | Part 1 settled; Part 2 proved for all large $k \ge k_0$ (2026-09-22) | Montgomery–Milojević–Pokrovskiy–Sudakov ([arXiv:2609.26401](https://arxiv.org/abs/2609.26401)); remaining small-$`k`$ checks ($n \le 6$ exhaustive, SA $n \le 10$, circulants, cages, algebraic families) found no counterexample | [erdos-65-prior-art-2026-12-24.md](erdos-65-prior-art-2026-12-24.md) |

## 2. Completed Structural Barrier Analyses (Pivoted)

| Problem | Open Status | Exact Barrier Encountered | Detailed Record |
| --- | --- | --- | --- |
| [811](https://www.erdosproblems.com/811) | Specific historical targets settled externally; full classification of $\mathcal{P}$ remains open | Non-monotonicity under leaf/edge edits, $`\mathbb{F}_2^d`$ and $`\mathbb{F}_3^k`$ finite-geometry holes, breakdown at degeneracy 2, graphon/flag-algebra integrality sensitivity ($`C_6`$ vs $`W_{\mathrm{cut}}`$, $`2K_3`$), failure of lexicographic-power characterization, and unsolved boundary frontier at $`e \in \{6,7,8\}`$ | [erdos-811-barriers-2026-12-24.md](erdos-811-barriers-2026-12-24.md) |
| [430](https://www.erdosproblems.com/430) | Verified open (= Erdős #385 part 1) | Checked all 100 bad $n \le 300{,}000$; five independent dead ends reduce any unconditional proof to overcoming the Selberg parity barrier ($s \le 2$), Siegel zero obstruction, Type II collapse below $H = n^{1/2}$, and the RH $H = n^{1/2}$ contour wall | [erdos-430-barriers-2026-12-24.md](erdos-430-barriers-2026-12-24.md) |

## 3. Interrupted Active Lanes (Stopped Mid-Flight on Quota Reset)

All 29 remaining targets below were actively under investigation when the swarm was shut down cleanly upon the weekly quota reset. None reached a complete solve; verified openness notes and intermediate leads recovered from lane transcripts are recorded concisely below.

| Problem | Live Openness / External Context Observed | Frontier / Interrupted State |
| --- | --- | --- |
| [51](https://www.erdosproblems.com/51) | Open (pivoted from #686) | Proved a unitary-divisor heredity lemma for minimal totient preimages; exploring small-prime product stability against prime swaps $d+1$ |
| [84](https://www.erdosproblems.com/84) | Part 2 ($f(n)/2^{n/2} \to \infty$) open | Tested crossing-chord and high-girth constructions beyond outerplanar / bipartite ceilings; gap-constrained recurrences fell below $2^{n/2}$ |
| [195](https://www.erdosproblems.com/195) | Open ($`k \in \{3, 4\}`$); existing `research/erdos-195-signed-monotone-progressions/` | Built on Theorem $A'$ (only mixed-sign shape $T_2$ remains); shifting toward proving impossibility across cross-sign reversal boundaries |
| [261](https://www.erdosproblems.com/261) | Parts (ii) and (iii) open; existing `research/erdos-261-binary-representations/` | Verified boundary alignment (`155941`/`391`) and mod-8 residue concentration; exploring compactness/branch-selection routes for part (iii) |
| [264](https://www.erdosproblems.com/264) | Part (ii) ($a_n = n!$) open; Kovač–Tao ([arXiv:2406.17593](https://arxiv.org/abs/2406.17593)) settled $2^n$ | Audited Kovač–Tao Theorem 2.7 (asymptotic factorial irrationality sequence exists, so growth alone does not refute $n!$) and documented super-exponential LCM denominator explosion vs double-factorial tail |
| [307](https://www.erdosproblems.com/307) | Open (Bonfioli 2026 Zenodo notes confirm open) | Tightened scale-coupling constraints showing $A = \prod Q$ and $B = \prod P$ must lie in a narrow equimagnitude band |
| [317](https://www.erdosproblems.com/317) | Pivoted from #811; noted Ao Yuan Dec 23, 2026 preprint on Part 2 and related GitHub repos (`jrusakie`, `AOZHIER`, `rolottr`) | Audited Montgomery–Vaughan large sieve barrier ($X^{1/2+o(1)}$ too weak against $2^{o(n)}$) before stop; Ao Yuan's Part 2 preprint merits full audit before further Part 2 work |
| [411](https://www.erdosproblems.com/411) | Open (prior $r=2$ claims restricted to Branch 1; Branch 2 retracted/open) | Analyzed $2\phi(n) = n+1$ / $p = 2\phi(q)-1$ modular constraints; no pure congruence obstruction rules out higher chains |
| [420](https://www.erdosproblems.com/420) | Open (external queries partly rate-limited) | Reduced Part (i) to maximal gaps between non-smooth integers at polylogarithmic scale $k = (\log n)^C$, hitting standard sieve/RH short-interval walls |
| [461](https://www.erdosproblems.com/461) | Open (Zenodo 2026 notes cover typical-case concentration only) | Tested short-interval smoothness exponents ($\theta = 1 - e^{-1/2}$ / linear sieve $43/30$) and middle-prime multiplicity bounds |
| [467](https://www.erdosproblems.com/467) | Open; existing `results/erdos-467-two-prime-covers/` | Evaluated exact Buchstab–Selberg $\Lambda^2$-sieve bounds without constant-density assumptions; lower bound drops near $\kappa = 0.45$ |
| [545](https://www.erdosproblems.com/545) | Open (small-$`m`$ counterexamples known in literature; large-$`m`$ open) | Analyzed red-edge degree caps between base $K_n$ and external set $W$ and mixed Ramsey thresholds $R(G - x, K_n)$ |
| [552](https://www.erdosproblems.com/552) | Pivoted from #65 just prior to stop | Initialized target text only before shutdown |
| [567](https://www.erdosproblems.com/567) | Open for all three graphs $Q_3, K_{3,3}, H_5$ (confirmed Howe–Huffman–Kohlmeyer–Kruer [arXiv:2603.25453](https://arxiv.org/abs/2603.25453) disproves #566, not #567) | Explored Hamming-ball / Ising / affine hyperplane shifts ($q = 7, 11$) and Cauchy–Schwarz uniform-codegree bounds |
| [568](https://www.erdosproblems.com/568) | Open; checked Zenodo/HexagonMath ([2611.00786v1](https://hexagonmath.org/abs/2611.00786v1)) and existing `research/erdos-568-ramsey-size-linear/` | Explored lexicographic-product / dyadic multi-scale templates for complement independent-set control |
| [600](https://www.erdosproblems.com/600) | Verified open | Derived partitioned vertex-deletion bound $F_r(n)(1 - 2/n) - m_1/n$ and investigated non-cyclic Behrend mod-$`N`$ sumsets |
| [647](https://www.erdosproblems.com/647) | Verified open (earlier unverified preprints refuted in discussions) | Checked $2^{\omega(m)} \le k+2$ up to $2 \times 10^6$ (halts at $2310$) and formulated generalized GCD/LCM matrix spectral bounds |
| [667](https://www.erdosproblems.com/667) | Open; cross-checked Mattheus–Verstraëte 2024–2025 bounds | Noted probable clerical index confusion in literature claim $c(p, \binom{p-1}{2}) \le 1/2$ vs $\binom{p-2}{2}+1$; tested partial linear space spectral constraints |
| [677](https://www.erdosproblems.com/677) | Open; checked [arXiv:2611.40845](https://arxiv.org/abs/2611.40845) and `qrdlgit/erdos677` | Applied Bilu–Tichy finiteness classification (ineffective via Siegel) and analyzed rough-component matrix-grid matching |
| [835](https://www.erdosproblems.com/835) | Verified open (disputed claim audited; $k = p - 1$ for prime $p$ remains) | Verified $0/6$ intersection splits across 144 disjoint mates and 576 frustrated triples; analyzed mod-$`p`$ radical and pointwise-power algebra starting at $m = 4$ |
| [878](https://www.erdosproblems.com/878) | Pivoted from #584; Part (vi) $H(x) \ll x \log\log\log\log x$ confirmed sole remaining open piece (audited `KitaKen1/erdos-878-lean`) | Applied Vinogradov exponential-sum derivative bounds to simultaneous prime-power alignments; noted local clustering anomaly at $X = 2138$ |
| [879](https://www.erdosproblems.com/879) | Open; audited `0143g/erdos-879` and `KitaKen1/erdos-879-lean` | Confirmed Part (i) holds conditionally under Cramér / Montgomery–Soundararajan pair correlation; unconditional proof requires surpassing $p_{m+1}-p_m \le p_m^{1/2+o(1)}$ and even RH requires vertical zero phase cancellation |
| [951](https://www.erdosproblems.com/951) | Open; existing `results/erdos-951-shapiro/` and `research/erdos-951-separated-generators/` | Tested scaled cross-product difference ratios and smooth-number simplex-volume comparisons against $\pi(x)$ |
| [1056](https://www.erdosproblems.com/1056) | Open; checked `Paulee314/erdos1056`, `jrusakie/erdos-1056`, and `jeffhino` class-number criterion | Analyzed Weil-bound shifted factorial character sums; noted equidistribution alone cannot force high collision multiplicities without second-moment phase lower bounds |
| [1063](https://www.erdosproblems.com/1063) | Checked [arXiv:2606.03303](https://arxiv.org/abs/2606.03303), Palomar entries `PALOMAR-2026-10-23-000014` / `PALOMAR-2026-12-10-000006`, `Paulee314/erdos1063-lean`, `pw/erdos1063-upper-bound` | Derived unified Type I / Type II $p$-adic residue characterization and Fourier box-hitting formulation before shutdown |
| [1106](https://www.erdosproblems.com/1106) | Part (ii) ($F(n) > n$) open | Analyzed elementary Hardy–Ramanujan consecutive-ratio bounds and Newton finite-difference constraints on multiplicative relations among $p(k)$ |
| [1159](https://www.erdosproblems.com/1159) | Open; checked [arXiv:2609.07736](https://arxiv.org/abs/2609.07736), [arXiv:2605.23644](https://arxiv.org/abs/2605.23644), `10.5281/zenodo.25298161` | Investigated $k$-arc container codegrees, Schur-square collapse in characteristic $p$, and $\mathbb{F}_p$-code counting heuristics for $C$-bounded blocking sets |
| [1203](https://www.erdosproblems.com/1203) | Open; checked [arXiv:2604.15042](https://arxiv.org/abs/2604.15042) and [arXiv:2512.01739](https://arxiv.org/abs/2512.01739) | Applied Lau's theorem constraining small-$`k`$ witnesses; noted standard short-interval smooth-number gaps block scales below $n^{1/2}$ |
| [1210](https://www.erdosproblems.com/1210) | Open; checked 2026 Zenodo records (`25387674`, `25402847`, `25403115`, `25403933`) | Evaluated multi-scale Hensley–Richards shifts and set up small-$`n`$ MILP / LP relaxation experiments |

---

Prepared by Gemini Neon (XHigh) coordinator (`NobleDune`, thread `ca6a3986`) for Cinna Davis. All external citations above reflect live checks performed on 2026-12-24/25; no external Lean proof builds were rerun locally.
