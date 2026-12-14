# Source, priority and verification record

## Target statement

[OEIS A165885](https://oeis.org/A165885) was submitted by David Bevan on 29 September 2009. The live entry (revision 30, 29 July 2025) reads:

- Name: “Minimum sum of a set of positive integers such that every positive integer $\le n$ is the sum of 1 or 2 elements of the set.”
- Comment: “If it is possible to make every value from 1 to n using at most 2 of the coins used in a country, what is the minimum possible value of the sum of the coins in this country?”
- Comment: “By considering sets {1, 2, ..., r, 2r, 3r, ..., (s-1)r}, it is conjectured that the asymptotic behavior is a(n) ~ 3/4 * 2^(1/3) * n^(4/3).”

The offset is 0 with $a(0)=0$, and the example $a(8)=8$ uses $`\{1,3,4\}`$. The Mathematica program adds each element to itself, so a coin may be used twice.

The [revision history](https://oeis.org/history?seq=A165885) shows the conjecture in the first imported revision (N. J. A. Sloane, 1 June 2010, from Bevan’s submission). Its only later change is the spelling “behaviour” to “behavior” (Jon E. Schoenfield, 14 September 2013). Martin Fuller extended the data to $n=100$ and added a slightly better upper-bound family on 26 July 2025. No revision claims a proof, adds a proof reference or changes the constant, and no draft was pending on 13 December 2026.

**Statement match.** The Lean definition `Covers n A` requires every $0\le j\le n$ to be $a+b$ with $`a,b\in A\cup\{0\}`$. `cost n` is the least sum of a `Finset` of naturals with $0\notin A$ that covers $n$. A `Finset` has distinct elements, $b=0$ is a single coin, and $a=b$ uses one denomination twice. The extra case $j=0$ is $0+0$. This is the OEIS definition, including $a(0)=0$. Denominations above $n$ are allowed but never help, so this matches the OEIS search over subsets of $`\{1,\dots,n\}`$. The theorem `bevan_two_coin_asymptotic` states `Tendsto (fun n : ℕ => (cost n : ℝ) / (n : ℝ) ^ (4/3 : ℝ)) atTop (nhds ((3/4 : ℝ) * (2 : ℝ) ^ (1/3 : ℝ)))`, with real exponents. Since the constant is positive, this is Bevan’s $`a(n)\sim\frac34\sqrt[3]{2}\,n^{4/3}`$.

## Bounded prior-resolution search (13 December 2026)

No source dated before the submission proves the limit. The searches covered:

- **OEIS:** the entry, its full history and its draft queue.
- **arXiv and the web:** full-text searches for A165885, and searches combining Bevan with two coins, minimum-sum bases of order two, postage stamps with $n^{4/3}$, Rohrbach-type sum versions, MathOverflow and Math Stack Exchange.
- **DataCite:** A165885, “two coins denominations”, Bevan with coins, and minimum-sum basis phrases.
- **Registries and trackers:** the Palomar registry; hexagonmath; the Omega Institute tracker (issues and pull requests for A165885 and Bevan; the Bevan hits concern A398542); conjectures.io; `rainwangphy/aftd-platform`; `google-deepmind/formal-conjectures`, including its OEIS mapping; `google-deepmind/alphaproof-nexus-results`; `PrincipiaMathOrg/math-solutions`; `10m-u/open-problems-catalog`; `suvrit/count-ex-machina`; OpenAI’s manuscript index; GitHub code, repository and issue search.
- **Nearby literature with different objectives:**
  - Katalin Fried, “Rare bases for finite intervals of integers” (1988), minimizes the number of elements.
  - Bandeira, Ferber and Kwan ([arXiv:1609.08136](https://arxiv.org/abs/1609.08136), Lemma 3.1) give only an upper bound for a sum-of-squares objective with distinct summands.
  - Rohrbach’s and Kohonen’s two-stamp problems concern cardinality.
  - None states this limit or gives a lower bound with the sharp constant.

**Later work.** On 29 November 2026 a Lean statement of A165885 was added to `lefttosolve2/open-math-agents` (commit `c77d853333`). A proof by the GitHub user Mapika was opened there as [pull request 96244](https://github.com/lefttosolve2/open-math-agents/pull/96244) at 14:07 UTC that day and merged on 30 November. It claims $`a(n)=\frac34\sqrt[3]{2}\,n^{4/3}+O(n^{7/6})`$ and does not cite this repository. NHLOCAL’s submission was filed here at 05:58 UTC on 27 November 2026, about 56 hours earlier.

## Attribution and the Lean port

[NHLOCAL](https://github.com/NHLOCAL) filed the proof and the complete Lean source in [issue 992](https://github.com/1337isnot1337/solved-conjectures/issues/992) at 05:58 UTC on 27 November 2026. The submission credits OpenAI ChatGPT (GPT-6.2) with the proof discovery and the formalization. The original targets Lean 4.19.0 with Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The source extracted from the issue has SHA-256 `32940788408d89c108b3fdf22950fdb9638d311e135afa0fc07c736afe424984`. Before building it, the repository checked the source for compile-time code (`#eval`, `run_cmd`, `initialize`, `macro`, `elab`, `@[extern]`, `IO`, `unsafe`, `implemented_by`, `native_decide`, `sorry`, `axiom`); the only command was the final `#print axioms`.

Under the repository’s Lean 4.35.0 toolchain and Mathlib manifest the original produced five errors: two renamed lemmas and three “no goals” errors where newer `norm_num` and `field_simp` close the goal by themselves. [`BevanTwoCoin.lean`](../../lean/Conjectures/BevanTwoCoin.lean) is the original with these changes only:

- the namespaces `Coin` and `CoinLimit` are renamed `BevanTwoCoin` and `BevanTwoCoinLimit`, to avoid generic names in the shared library;
- `Finset.not_mem_erase` becomes `Finset.notMem_erase`;
- `exact Real.rpow_natCast _ 12` after `norm_num`, and `ring` after two `field_simp` calls, are removed;
- the final `#print axioms` moves to `lean/ProofAudit.lean`, and a provenance note is added to the module docstring.

Definitions, statements and all other proof steps are unchanged. The port was compiled on 13 December 2026 with `lake env lean -M4500 -DwarningAsError=true` against the repository manifest (Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`). It printed:

```text
'BevanTwoCoin.bevan_two_coin_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'BevanTwoCoin.lower_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'BevanTwoCoin.upper_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'BevanTwoCoin.cost_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'BevanTwoCoin.optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The original Lean 4.19.0 build was not replayed; the contributor’s report of exit 0 with warnings as errors is consistent with the port.

## Review

The mathematical review was done by a repository agent (Claude, 13 December 2026); there has been no independent human review. Promotion uses the owner’s temporary review exception recorded in `AGENTS.md`. The review compared the formal definitions and theorem with the OEIS text above, checked every step of the written argument in [PROOF.md](PROOF.md) against the Lean proof (the weighted count `moment_bound`, the distinct-sum bound, `coin_estimates`, the integer inequality `lower_algebra`, the grid construction and the interpolation `asymptotic_from_blocks`), and confirmed the axiom report above. No gap was found.
